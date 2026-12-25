// The task pool of a range campaign (Layer 3): one consistent read of who holds what, and atomic changes of it.
//
// No lock is held.  Every change of which run holds which task goes through moveStatements(): the first statement of
// the batch replaces a random token (settings `alloc:<campaign>`) that was read together with the rows, and the others
// act only if it did.  Of two passes that planned from the same rows, one therefore changes nothing and plans again.

import { now, randomId } from '../lib/util.mjs';
import { intersectRanges, parseRanges, rangeLen } from '../lib/intervals.mjs';
import { freeRanges, readRow } from '../lib/alloc.mjs';
import { usageOf } from '../lib/quota.mjs';
import { LIVE_SQL, campaignUrls, casSetting, batch, q, setSetting } from '../infra/db.mjs';
import { getJson } from '../infra/github.mjs';

const STATUS_AGE_MS = 60 * 1000;
const STALE_WINDOW_MS = 15 * 60 * 1000;

let statusMemo = new Map();
export function resetPoolCaches() { statusMemo = new Map(); }

/** status.json of a campaign, at most `maxAge` ms old.  Throws if it cannot be read. */
export async function campaignStatus(env, campaign, maxAge = STATUS_AGE_MS) {
  const t = now(env);
  const hit = statusMemo.get(campaign);
  if (hit && hit.db === env.DB && t - hit.t < maxAge) return hit.st;
  const st = await getJson(campaignUrls(env, { campaign }).statusUrl, env);
  statusMemo.set(campaign, { t, db: env.DB, st });
  return st;
}

const parse = (s, dflt) => { try { return JSON.parse(s) ?? dflt; } catch { return dflt; } };

/** Live runs, settings and one lane record of a campaign, read in one transaction. */
export async function snapshot(env, campaign, assignment = '', lane = -1) {
  const keys = ['alloc', 'pool', 'accepted_ranges', 'ledger_seen'].map(k => `${k}:${campaign}`);
  const [rs, ss, ls] = await batch(env, [
    q(env, `SELECT id, repo, state, wus, claim_cursor, tasks_done, cpu_secs, requests, created FROM assignments
            WHERE campaign = ? AND state IN (${LIVE_SQL})`, campaign),
    q(env, 'SELECT k, v FROM settings WHERE k IN (?, ?, ?, ?, ?, ?, ?, ?)', 'usage', 'paused', 'pass_more', 'pass_again', ...keys),
    q(env, 'SELECT status FROM jobs WHERE assignment = ? AND job_id = ?', assignment, lane),
  ]);
  const set = Object.fromEntries(ss.results.map(x => [x.k, x.v]));
  return {
    live: rs.results.map(readRow),
    paused: set.paused === '1',
    usage: usageOf(set.usage, now(env)),
    passNoted: Boolean(set.pass_more || set.pass_again),
    alloc: set[keys[0]] ?? null,
    pool: Number(set[keys[1]]) || 0,       // free tasks at the last look; only sizes depend on it
    accepted: parseRanges(parse(set[keys[2]], [])),
    seen: parse(set[keys[3]], null),
    lane: ls.results[0]?.status ?? null,
  };
}

/** A status.json older than one already used would show accepted tasks as open again. */
const isStale = (env, snap, st) =>
  Boolean(snap.seen) && now(env) - snap.seen.at < STALE_WINDOW_MS && Number(st.covered_tasks) < snap.seen.covered;

/** The free tasks, or null if status.json cannot be read or is out of date. */
export async function freeNow(env, campaign, snap, given = null) {
  if (given) return isStale(env, snap, given) ? null : given.open === false ? [] : freeRanges(given.remaining, snap.accepted, snap.live);
  for (const age of [STATUS_AGE_MS, 5000]) {      // before "nothing is left", look again
    let st;
    try { st = await campaignStatus(env, campaign, age); } catch { return null; }
    if (isStale(env, snap, st)) continue;
    const free = st.open === false ? [] : freeRanges(st.remaining, snap.accepted, snap.live);
    if (free.length || age === 5000) return free;
  }
  return null;
}

/** Forget accepted ranges that status.json now shows as done, and remember how far this status.json was. */
export async function trimAccepted(env, campaign, st) {
  const key = `accepted_ranges:${campaign}`;
  let trimmed = false;
  await casSetting(env, key, prev => {
    const acc = parseRanges(parse(prev, []));
    const open = intersectRanges(acc, st.remaining || []);
    trimmed = rangeLen(open) < rangeLen(acc);
    if (!trimmed) return prev;
    return open.length ? JSON.stringify(open) : null;
  });
  if (trimmed && Number.isInteger(st.covered_tasks)) {
    await setSetting(env, `ledger_seen:${campaign}`, JSON.stringify({ covered: st.covered_tasks, at: now(env) }));
  }
}

/**
 * The first statements of a batch that moves tasks, and the condition [sql, ...args] for the statements after them.
 * `poolLeft` is the number of tasks that stay free (null: unchanged).
 */
export function moveStatements(env, campaign, snap, victim, poolLeft) {
  const key = `alloc:${campaign}`, token = randomId();
  const mine = ['EXISTS (SELECT 1 FROM settings WHERE k = ? AND v = ?)', key, token];
  const stmts = [snap.alloc === null
    ? q(env, 'INSERT OR IGNORE INTO settings (k, v) VALUES (?, ?)', key, token)
    : q(env, 'UPDATE settings SET v = ? WHERE k = ? AND v = ?', token, key, snap.alloc)];
  if (poolLeft !== null) {
    stmts.push(q(env, `INSERT INTO settings (k, v) SELECT ?, ? WHERE ${mine[0]} ON CONFLICT(k) DO UPDATE SET v = excluded.v`,
      `pool:${campaign}`, String(poolLeft), key, token));
  }
  if (!victim) return { stmts, when: mine };
  // tasks below `keep` stay where they are, so claims of the victim that go no further are not disturbed
  stmts.push(q(env, `UPDATE assignments SET wus = ? WHERE id = ? AND wus = ? AND COALESCE(claim_cursor, 0) <= ? AND ${mine[0]}`,
    victim.left, victim.id, victim.wus, victim.keep, key, token));
  return {
    stmts,
    when: [`${mine[0]} AND EXISTS (SELECT 1 FROM assignments WHERE id = ? AND wus = ?)`, key, token, victim.id, victim.left],
  };
}
