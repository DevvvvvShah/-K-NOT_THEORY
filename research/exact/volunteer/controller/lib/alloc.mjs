// Range-mode allocation arithmetic (Layer 1: pure).
//
// An assignment's `wus` lists its task ranges in the order they are handed out: the first `claim_cursor` tasks
// have been given to its VMs, the rest wait.  Waiting tasks of a run that claims may be moved to another run.  A run
// whose cursor is 0 either has not started or works through its whole slice without claiming, so it keeps its slice.
// A claimer is a VM (vol-run.yml), which shares its tasks between its cores.  In an older vol-run.yml it is one core.

import { parseRanges, rangeLen, subtractRanges, takeRanges } from './intervals.mjs';

export const VMS_PER_RUN = 20;
export const MAX_CLAIM_S = 3600;       // a chunk is one row of the ledger, and what one lane loses if it is stopped
export const MIN_CLAIM_S = 60;         // a claim costs a few seconds, so shorter ones waste time
const FIRST_CLAIM_LIMIT_S = 600;       // speed unknown: come back after ten minutes with what is not done
const RUN_START_S = 180;               // from the dispatch of a run to its first claim
const MAX_STEAL_SEGMENTS = 16;

/** The ranges of an assignment row in hand-out order (not sorted; only neighbours that touch are merged). */
export function orderedRanges(raw) {
  const out = [];
  for (const item of raw || []) {
    const [iv] = parseRanges([item]);
    if (!iv) continue;
    const last = out[out.length - 1];
    if (last && last[1] === iv[0]) last[1] = iv[1];
    else out.push(iv);
  }
  return out;
}

export const tokens = ivs => ivs.map(([lo, hi]) => `${lo}:${hi}`);

/** Tasks number `from` to `to` of ranges in hand-out order. */
export function sliceOrdered(ivs, from, to) {
  const out = [];
  let pos = 0;
  for (const [lo, hi] of ivs) {
    const a = lo + Math.max(0, from - pos), b = lo + Math.min(hi - lo, to - pos);
    if (b > a) out.push([a, b]);
    pos += hi - lo;
  }
  return out;
}

/** An assignments row with its ranges read: {ivs, total, cursor, given, waiting}. */
export function readRow(row) {
  let ivs = [];
  try { ivs = orderedRanges(JSON.parse(row.wus || '[]')); } catch { ivs = []; }
  const total = rangeLen(ivs);
  const cursor = Math.min(total, Math.max(0, Math.floor(Number(row.claim_cursor) || 0)));
  return { ...row, ivs, total, cursor, given: sliceOrdered(ivs, 0, cursor), waiting: total - cursor };
}

/** The ranges that vol-collect may accept from a run: what was handed to its VMs. */
export function collectable(row) {
  const r = readRow(row);
  return tokens(r.cursor > 0 ? parseRanges(r.given) : r.ivs);
}

const claims = r => r.cursor > 0 && r.state !== 'collecting';

/** Tasks that no assignment holds.  What a finished run had not handed out is free at once. */
export function freeRanges(remaining, accepted, live) {
  const held = live.flatMap(r => (r.state === 'collecting' && r.cursor > 0 ? r.given : r.ivs));
  return subtractRanges(remaining || [], [...held, ...accepted]);
}

/** Tasks waiting in runs that claim, except in the run `selfId`. */
export const waitingElsewhere = (live, selfId = null) =>
  live.filter(r => r.id !== selfId && claims(r)).reduce((s, r) => s + r.waiting, 0);

/** The measured speed of these runs in tasks per VM-second, or null. */
export function vmRate(live) {
  let tasks = 0, secs = 0;
  for (const r of live) { tasks += Number(r.tasks_done) || 0; secs += Number(r.cpu_secs) || 0; }
  return tasks > 0 && secs > 0 ? tasks / secs : null;
}

/**
 * How much a claimer gets: {n, limit}.  Guided self-scheduling: half of an even share of everything that waits, so
 * claims shrink towards the end of a campaign and all finish together, but no shorter than `minSecs`, which the daily
 * limits of Cloudflare ask for (lib/quota.mjs).  `rate` is in tasks per second of one claimer.
 * `limit` is the time after which the lane stops and gives back what it has not done, so a wrong guess of the
 * speed or a heavy task costs nothing but another claim.
 */
export function claimSize({ waiting, claimers, rate = null, left = Infinity, minSecs = 0 }) {
  const L = Math.max(1, claimers);
  if (!(rate > 0)) return { n: Math.max(1, Math.ceil(waiting / (8 * L))), limit: Math.max(1, Math.min(FIRST_CLAIM_LIMIT_S, left)) };
  const fairS = waiting / (2 * L) / rate;
  const secs = Math.max(1, Math.min(left, Math.max(minSecs, MIN_CLAIM_S, Math.min(MAX_CLAIM_S, fairS))));
  // the budget is spent: half as much again as the estimate, so that the VM need not come back before its end
  const more = minSecs >= left ? 1.5 : 1;
  return { n: Math.max(1, Math.round(secs * rate * more)), limit: Math.max(1, Math.ceil(Math.min(1.5 * secs, left))) };
}

/**
 * About `want` tasks for a run: free ones if there are any, else the far end of the run with the most waiting tasks
 * (at least half of them stay, unless fewer than `want` would be taken).  {taken, victim: {id, wus, cursor, keep, left}},
 * or null.
 */
export function planBlock({ free, live, selfId = null, want, maxSegments = MAX_STEAL_SEGMENTS }) {
  if (free.length) return { taken: takeRanges(free, want, maxSegments).taken, victim: null };
  let v = null;
  for (const r of live) if (r.id !== selfId && claims(r) && r.waiting > (v?.waiting || 0)) v = r;
  if (!v) return null;
  const keep = v.total - Math.min(v.waiting, want, Math.max(1, Math.floor(v.waiting / 2)));
  return {
    taken: sliceOrdered(v.ivs, keep, v.total),
    victim: { id: v.id, wus: v.wus, keep, left: JSON.stringify(tokens(sliceOrdered(v.ivs, 0, keep))) },
  };
}

/** Would another run help with tasks that wait in the live runs, or are they done before it has started? */
export function worthJoining(live) {
  const active = live.filter(claims);
  const waiting = waitingElsewhere(live);
  if (!waiting) return false;
  const rate = vmRate(active);
  if (!(rate > 0)) return waiting > active.length * VMS_PER_RUN * 8;
  return waiting / (rate * VMS_PER_RUN * active.length) > RUN_START_S * (active.length + 1);
}
