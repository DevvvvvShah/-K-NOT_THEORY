// Scheduler, stuck-state recovery, collect queue management, and D1 pruning (Layer 3).

import { iso, now, randomId } from '../lib/util.mjs';
import { MAX_RANGE_INTERVALS, rangeLen } from '../lib/intervals.mjs';
import { VMS_PER_RUN, collectable, freeRanges, planBlock, tokens, worthJoining } from '../lib/alloc.mjs';
import {
  DEFAULT_MAX_PARTS_PER_RUN, DEFAULT_TARGET_RUN_MIN, HARD_MAX_PARTS_PER_RUN,
  estimateAssignmentWus, maxAssignmentWus, orderHint, partsOf,
} from '../lib/sizing.mjs';
import {
  ACTIVE_SQL, CLAIMABLE_SQL, DEFAULT_INTERVAL_MIN, LIVE_SQL, MAX_DEADLINE_HOURS, PRUNE_AFTER_MS, PRUNE_EVERY_MS,
  campaignUrls, exec, finish, getSettings, log, noteAuditMismatches, one, batch, q, rows, setSetting,
} from '../infra/db.mjs';
import {
  cancelRun, dispatchCollect, ensureOwnFork, forkCurrent, getJson, gh, installationToken, ownerPaused, syncFork,
} from '../infra/github.mjs';
import { fetchesLeft } from '../infra/net.mjs';
import { campaignStatus, freeNow, moveStatements, snapshot, trimAccepted } from './pool.mjs';

export const PAUSE_RETRY_MS = 6 * 3600 * 1000;
export const ACTIONS_RETRY_MS = 14 * 60 * 1000;
export const COLLECT_RETRY_MS = 20 * 60 * 1000;
export const MAX_COLLECT_DISPATCHES = 3;
export const MAX_COLLECT_IN_FLIGHT = 2;
export const STUCK_MS = 30 * 60 * 1000;
export const COLLECT_ERROR_RETRY_MS = 5 * 60 * 1000;
export const MAX_COLLECT_AGE_MS = 24 * 3600 * 1000;
// a range run ends by itself: up to 30 min in GitHub's queue, 340 min for a VM, then the result job and its collection
export const RANGE_DEADLINE_HOURS = 8;
const MAX_ENDING_RUNS = 2;      // draining or collecting runs of a fork that do not keep it from a new one
const LANES_PER_VM = 4;
const PLAN_TRIES = 6;
// One invocation has 50 outgoing requests (infra/net.mjs).  Serving a fork takes up to 8: a token, is it paused, two
// comparisons, a sync, the dispatch and its repetition, an alert.  Forks that do not fit are served by the next invocation.
const FORK_FETCHES = 8;
const PASS_LOCK_MS = 60 * 1000;
const RECOVER_PER_PASS = 3;     // recovery comes first in a pass, and must leave requests for the forks (1 for an event)
const POLLS_PER_PASS = 4;
const RECHECK_COMPLETE_MS = 6 * 3600 * 1000;

/** Start vol-collect for an assignment whose `collecting` row still shows `seen` starts.  If GitHub does not take the
 *  request, the row waits in the queue again: the signed result stays there, and it is hours of work. */
async function startCollect(env, a, seen) {
  const mine = await exec(env, 'UPDATE collecting SET since = ?, dispatches = ? WHERE assignment = ? AND dispatches = ?',
    iso(now(env)), seen + 1, a.id, seen);
  if (!mine.meta?.changes) return null;      // another pass has just started it
  const status = await dispatchCollect(env, a, a.run_id);
  if (status !== 204) {
    await exec(env, 'UPDATE collecting SET dispatches = ?, since = ? WHERE assignment = ?', seen, iso(now(env) + (seen ? -COLLECT_RETRY_MS : 0) + COLLECT_ERROR_RETRY_MS), a.id);
    await log(env, 'error', `could not start vol-collect for ${a.repo} (status ${status}); it is tried again`);
  }
  return status;
}

export async function drainCollectQueue(env) {
  const activeRow = await one(env, `SELECT COUNT(*) AS n FROM collecting WHERE dispatches > 0`);
  const inFlight = Number(activeRow?.n) || 0;
  if (inFlight >= MAX_COLLECT_IN_FLIGHT) return 0;
  const queued = await rows(env, `SELECT a.id, a.campaign, a.repo, a.wus, a.claim_cursor, a.state, a.run_id
                                  FROM collecting c JOIN assignments a ON a.id = c.assignment
                                  WHERE c.dispatches = 0 AND a.state = 'collecting' AND c.since <= ?
                                  ORDER BY c.since ASC LIMIT ?`, iso(now(env)), MAX_COLLECT_IN_FLIGHT - inFlight);
  let started = 0;
  for (const a of queued) {
    if (await startCollect(env, a, 0) !== 204) continue;
    started++;
    await log(env, 'run', `${a.repo}: run ${a.run_id} is being collected`);
  }
  return started;
}

/** The collector reported an error of its own: collect once more in a few minutes.  False if that was the last try. */
export async function retryCollect(env, a) {
  const r = await exec(env, 'UPDATE collecting SET since = ? WHERE assignment = ? AND dispatches BETWEEN 1 AND ?',
    iso(now(env) - COLLECT_RETRY_MS + COLLECT_ERROR_RETRY_MS), a.id, MAX_COLLECT_DISPATCHES - 1);
  return Boolean(r.meta?.changes);
}

export async function runCompleted(env, a, run) {
  await exec(env, 'UPDATE assignments SET run_id = ? WHERE id = ?', run.id, a.id);
  if (run.conclusion === 'skipped') {
    await finish(env, a.id, 'failed', { reason: 'run skipped' });
    await log(env, 'run', `${a.repo}: run skipped`);
    return;
  }
  if (run.conclusion === 'cancelled' || run.conclusion === 'failure') {
    // only a clear answer that there is no result ends it here; otherwise vol-collect looks itself
    let hasResult = true;
    try {
      const f = await one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', a.repo);
      if (f) {
        const ar = await gh(env, 'GET', `/repos/${a.repo}/actions/runs/${run.id}/artifacts?name=result&per_page=10`,
          await installationToken(env, f.installation_id));
        if (ar.status === 200 && Array.isArray(ar.data?.artifacts)) {
          const totalCount = Number.isInteger(ar.data.total_count) ? ar.data.total_count : ar.data.artifacts.length;
          hasResult = totalCount > 0 && ar.data.artifacts.some(x => x.name === 'result' && !x.expired);
        } else if (ar.status === 404) hasResult = false;
      } else hasResult = false;
    } catch { /* not known */ }
    if (!hasResult) {
      const reason = run.conclusion === 'cancelled' ? 'run cancelled' : 'run failure (no result artifact)';
      await finish(env, a.id, 'failed', { reason });
      await log(env, 'run', `${a.repo}: ${reason}`);
      return;
    }
  }
  await batch(env, [
    q(env, `UPDATE assignments SET state = 'collecting' WHERE id = ? AND state IN (${CLAIMABLE_SQL})`, a.id),
    q(env, `INSERT OR IGNORE INTO collecting (assignment, since, dispatches) VALUES (?, ?, 0)`, a.id, iso(now(env))),
  ]);
  await log(env, 'run', `${a.repo}: run ${run.id} ended (${run.conclusion})`);
  await drainCollectQueue(env);
}

async function partCosts(env, campaign) {
  const recentIds = (await rows(env, `SELECT id FROM assignments WHERE campaign = ? AND state IN ('done','running','collecting')
                                      ORDER BY created DESC LIMIT 10`, campaign)).map(x => x.id);
  if (!recentIds.length) return [];
  const ph = recentIds.map(() => '?').join(',');
  return (await rows(env, `SELECT R, seconds AS s FROM progress
                           WHERE assignment IN (${ph}) AND state = 'done' AND seconds > 0 ORDER BY R LIMIT 500`, ...recentIds))
    .map(x => [x.R, x.s]);
}

/** Ask GitHub about a run.  True if it is over and was dealt with, false if it still runs, null if there is no answer. */
async function collectIfOver(env, a) {
  try {
    const f = await one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', a.repo);
    if (!f) return false;
    const r = await gh(env, 'GET', `/repos/${a.repo}/actions/runs/${a.run_id}`, await installationToken(env, f.installation_id));
    if (r.status === 404) {
      await finish(env, a.id, 'failed', { reason: 'the run is gone' });
      await log(env, 'run', `${a.repo}: run ${a.run_id} is gone`);
      return true;
    }
    if (r.status !== 200) return null;
    if (r.data?.status !== 'completed') return false;
    await runCompleted(env, a, { id: a.run_id, conclusion: r.data.conclusion });
    return true;
  } catch { return null; }      // tried again at the next pass
}

/** Recover what lost webhooks and failed calls left behind.  `poll`: also ask GitHub about each long run. */
export async function unstick(env, t, poll = true) {
  const stuck = iso(t - STUCK_MS);
  for (const a of await rows(env, `SELECT id, repo, run_id FROM assignments WHERE state = 'dispatched' AND created < ?
      AND NOT EXISTS (SELECT 1 FROM assignments b WHERE b.repo = assignments.repo AND b.id != assignments.id AND b.state = 'draining')
      ORDER BY created LIMIT ?`, stuck, poll ? RECOVER_PER_PASS : 1)) {
    // (while an earlier run of the fork drains, its VMs may still hold the 20 places)
    await finish(env, a.id, 'expired', { reason: 'the run did not start' });
    await exec(env, `UPDATE forks SET state = 'paused', suspended_reason = ?, updated = ? WHERE lower(repo) = lower(?) AND state = 'active'`,
      'the run did not start', iso(t), a.repo);
    await log(env, 'expired', `${a.repo}: assignment ${a.id.slice(0, 8)} did not start within 30 minutes`);
    await cancelRun(env, a);
  }
  // only for a webhook that got lost: a few runs in each pass, in turn
  // (all that are over first: a run ends within 5.7 hours)
  const old = poll ? await rows(env, `SELECT id, campaign, repo, run_id, created FROM assignments
    WHERE state IN ('running', 'draining') AND run_id IS NOT NULL AND created < ? ORDER BY id`, stuck) : [];
  const late = old.filter(a => t - Date.parse(a.created) > 5.8 * 3600 * 1000);
  for (const a of late) { if (fetchesLeft(env) < 32) break; await collectIfOver(env, a); }
  const turn = old.length > POLLS_PER_PASS ? Math.floor(t / (15 * 60 * 1000)) * POLLS_PER_PASS % old.length : 0;
  for (const a of late.length ? [] : [...old.slice(turn), ...old.slice(0, turn)].slice(0, POLLS_PER_PASS)) {
    await collectIfOver(env, a);
  }
  const rowsC = await rows(env, `SELECT a.id, a.campaign, a.repo, a.wus, a.claim_cursor, a.state, a.run_id, a.created, c.since, c.dispatches FROM assignments a
                                 LEFT JOIN collecting c ON c.assignment = a.id WHERE a.state = 'collecting'`);
  for (const a of rowsC) {
    if (!a.since) {
      await exec(env, 'INSERT OR IGNORE INTO collecting (assignment, since, dispatches) VALUES (?, ?, 0)', a.id, iso(t));
      continue;
    }
    if (t - Date.parse(a.created) > MAX_COLLECT_AGE_MS) {
      await finish(env, a.id, 'failed', { reason: 'could not be collected within a day' });
      await log(env, 'error', `${a.repo}: run ${a.run_id} could not be collected within a day`);
      continue;
    }
    if (a.dispatches === 0) continue;
    if (t - Date.parse(a.since) < COLLECT_RETRY_MS) continue;
    if (a.dispatches >= MAX_COLLECT_DISPATCHES) {
      await finish(env, a.id, 'failed', { reason: 'collect did not finish' });
      await log(env, 'error', `${a.repo}: collect did not finish`);
      continue;
    }
    const status = await startCollect(env, a, a.dispatches);
    if (status === 204) await log(env, 'run', `${a.repo}: collect started again (start ${a.dispatches + 1} of ${MAX_COLLECT_DISPATCHES}, status ${status})`);
  }
  try { await drainCollectQueue(env); } catch { /* retried on next pass */ }
}

export async function prune(env) {
  const set = await getSettings(env);
  const t = now(env);
  const last = Date.parse(set.last_prune || '');
  if (Number.isFinite(last) && t - last < PRUNE_EVERY_MS) return { skipped: true };
  const watermark = set.last_pruned_finished || '';
  const cutoff = iso(t - PRUNE_AFTER_MS);
  const oldRows = await rows(env, `SELECT id, finished FROM assignments
    WHERE state NOT IN (${LIVE_SQL}) AND finished IS NOT NULL AND finished > ? AND finished < ?
    ORDER BY finished ASC LIMIT 500`, watermark, cutoff);
  const stmts = [];
  if (oldRows.length) {
    const ph = oldRows.map(() => '?').join(',');
    const ids = oldRows.map(r => r.id);
    stmts.push(q(env, `DELETE FROM progress WHERE assignment IN (${ph})`, ...ids));
    stmts.push(q(env, `DELETE FROM jobs WHERE assignment IN (${ph})`, ...ids));
  }
  stmts.push(q(env, 'DELETE FROM events WHERE rowid <= (SELECT COALESCE(MAX(rowid), 0) - 200 FROM events)'));
  const asgCutoff = iso(t - 7 * 24 * 3600 * 1000);
  stmts.push(q(env, `DELETE FROM assignments
    WHERE state NOT IN (${LIVE_SQL}) AND finished IS NOT NULL AND finished < ?
      AND id NOT IN (SELECT id FROM assignments ORDER BY created DESC LIMIT 100)`, asgCutoff));
  await batch(env, stmts);
  if (oldRows.length) {
    const nextWatermark = oldRows[oldRows.length - 1].finished;
    if (nextWatermark && nextWatermark > watermark) {
      await setSetting(env, 'last_pruned_finished', nextWatermark);
    }
  }
  await setSetting(env, 'last_prune', iso(t));
  return { skipped: false };
}

/** {id, st}: the first campaign of the queue (settings.queue) that has work for another run, or null. */
export async function nextInQueue(env, set) {
  const t = now(env);
  for (const id of String(set.queue || '').split(',').filter(Boolean)) {
    // a complete campaign is looked at again now and then, in case rows were taken out of its ledger
    if (t - Date.parse(set[`complete:${id}`] || '') < RECHECK_COMPLETE_MS) continue;
    let st;
    if (fetchesLeft(env) < 2) return null;
    try { st = await campaignStatus(env, id, 0); }
    catch (e) { await log(env, 'error', `scheduler: queued campaign ${id}: ${e.message}`); continue; }
    if (st.open === false) continue;
    if (st.mode !== 'range') {
      if ((st.need0 || []).length) return { id, st };
      continue;
    }
    if (st.complete) await setSetting(env, `complete:${id}`, iso(t));
    if (!(st.remaining || []).length) continue;
    const snap = await snapshot(env, id);
    if (freeRanges(st.remaining, snap.accepted, snap.live).length || worthJoining(snap.live)) return { id, st };
  }
  return null;
}

/** Close what is overdue and recover what is stuck.  Runs while the scheduler is paused too. */
async function housekeeping(env, t, poll) {
  // a collecting assignment has its own limits (unstick)
  for (const a of await rows(env, `SELECT id, campaign, repo, run_id FROM assignments WHERE state IN (${CLAIMABLE_SQL}) AND deadline < ?
      ORDER BY deadline LIMIT ?`, iso(t), poll ? RECOVER_PER_PASS : 1)) {
    // Its webhook may have been lost, for example because the database refused queries until midnight: then the
    // signed result is there, and is collected late rather than thrown away.
    if (a.run_id && await collectIfOver(env, a) !== false) continue;
    await finish(env, a.id, 'expired', { reason: 'deadline passed' });
    await log(env, 'expired', `${a.repo}: assignment ${a.id.slice(0, 8)} passed its deadline`);
    await cancelRun(env, a);
  }
  await unstick(env, t, poll);
  await exec(env, `UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE state = 'paused' AND COALESCE(suspended_reason, '') NOT IN ('paused by admin', 'by the operator') AND ((COALESCE(suspended_reason, '') LIKE 'Actions are off%' AND updated < ?) OR (suspended_reason = 'the run did not start' AND updated < ?) OR updated < ?)`,
    iso(t), iso(t - ACTIONS_RETRY_MS), iso(t - STUCK_MS), iso(t - PAUSE_RETRY_MS));
}

/**
 * Record a new run of fork `f` with its first tasks, one for each lane: vol-run.yml starts as many VMs as these need.
 * It takes everything else with POST /claim, so a run that has not started yet, or never does, holds next to nothing.
 * With nothing free the tasks come from what waits in the live runs, if a run is worth starting for that.
 * Returns {id, wus, tasks} or null.
 */
async function newRangeRun(env, c, st, f, maxVms, hours, reasons) {
  // GitHub runs 20 jobs of an account at a time.  An earlier run of the fork that is still ending needs one for its
  // result; without it, that run would wait for hours.  The main repository also collects and audits.
  const main = String(f.repo).toLowerCase() === String(env.REPO || '').toLowerCase();
  const vms = Math.max(1, Math.min(maxVms, VMS_PER_RUN - (f.ending ? 1 : 0) - (main ? 2 : 0)));
  for (let i = 0; i < PLAN_TRIES; i++) {
    const snap = await snapshot(env, c.id);
    const free = await freeNow(env, c.id, snap, st);
    if (free === null) { reasons.push(`${f.repo}: status.json is older than one already used`); return null; }
    const nFree = rangeLen(free);
    if (!nFree && !worthJoining(snap.live)) break;
    const plan = planBlock({ free, live: snap.live, want: vms * LANES_PER_VM, maxSegments: MAX_RANGE_INTERVALS });
    if (!plan) break;
    const made = { id: randomId(), wus: tokens(plan.taken), tasks: rangeLen(plan.taken) };
    const move = moveStatements(env, c.id, snap, plan.victim, plan.victim ? 0 : nFree - made.tasks);
    try {
      const res = await batch(env, [
        ...move.stmts,
        q(env, `INSERT INTO assignments (id, campaign, repo, wus, state, created, deadline, attempts, requests)
          SELECT ?, ?, ?, ?, 'dispatched', ?, ?, 1, 0 WHERE ${move.when[0]}`,
          made.id, c.id, f.repo, JSON.stringify(made.wus), iso(now(env)), iso(now(env) + hours * 3600 * 1000), ...move.when.slice(1)),
      ]);
      if (res[res.length - 1].meta.changes) return made;
    } catch (e) {      // the fork got a run from another pass
      reasons.push(`${f.repo}: range insert error (${String(e?.message || e).slice(0, 120)})`);
      return null;
    }
  }
  reasons.push(`${f.repo}: no open tasks left`);
  return null;
}

/**
 * One pass of the scheduler.  Passes for an event or the cron run one at a time: a second one only leaves a note
 * (pass_again).  A pass that has no requests left for more forks notes which it has seen (pass_more).  The next
 * invocation that comes along goes on: a claim, a run that starts, a webhook, or the cron (continuePass).
 */
export async function schedule(env, opts = {}) {
  if (!opts.cron && !opts.event) return pass(env, opts);
  const lock = `${now(env) + PASS_LOCK_MS}:${randomId()}`;
  const got = await exec(env, `INSERT INTO settings (k, v) VALUES ('pass_lock', ?)
    ON CONFLICT(k) DO UPDATE SET v = excluded.v WHERE CAST(settings.v AS INTEGER) < ?`, lock, now(env));
  if (!got.meta?.changes) {
    await exec(env, `INSERT OR IGNORE INTO settings (k, v) VALUES ('pass_again', '1')`);
    return { assigned: 0, skipped: 'another pass is running' };
  }
  try { return await pass(env, opts); }
  finally { await exec(env, `DELETE FROM settings WHERE k = 'pass_lock' AND v = ?`, lock); }
}

/** Go on with a pass that was cut short, if there is one.  `noted`: the caller has seen one of the notes. */
export async function continuePass(env, ctx, noted = false) {
  if (!ctx?.waitUntil) return;
  if (!noted && !await one(env, `SELECT k FROM settings WHERE k IN ('pass_more', 'pass_again') LIMIT 1`)) return;
  ctx.waitUntil(schedule(env, { event: true }));
}

async function pass(env, opts) {
  const set = await getSettings(env);
  const t = now(env);
  if ((opts.cron || opts.event) && set.paused === '1') {
    await housekeeping(env, t, !opts.event);
    return { assigned: 0, skipped: 'paused' };
  }
  const noted = Boolean(set.pass_more || set.pass_again);
  let seen = new Set();       // the forks this round has asked GitHub about
  if ((opts.cron || opts.event) && noted) {
    try { seen = new Set(JSON.parse(set.pass_more || '[]')); } catch { /* start again */ }
    await exec(env, 'DELETE FROM settings WHERE k = ?', set.pass_more ? 'pass_more' : 'pass_again');
  }
  if (opts.cron && !noted) {
    const every = Math.max(5, Number(set.interval_min) || DEFAULT_INTERVAL_MIN);
    const last = Date.parse(String(set.last_pass || '').split(' ')[0]);
    if (Number.isFinite(last) && t - last < every * 60 * 1000 - 30 * 1000) return { assigned: 0, skipped: 'interval' };
  }
  try { await setSetting(env, 'last_pass', `${iso(t)} ${opts.cron ? 'cron' : 'manual'}`); } catch { /* old database */ }
  await housekeeping(env, t, !opts.event);
  // With a queue, each pass serves the first campaign that has work, so no fork waits for the last runs of a
  // shorter length, and tasks of a failed run are picked up again.
  let next = null;
  if (!opts.campaign && !opts.dry && set.queue) {
    next = await nextInQueue(env, set);
    if (next && next.id !== set.campaign) {
      await setSetting(env, 'campaign', next.id);
      await log(env, 'campaign', `queue: now serving ${next.id}`);
      set.campaign = next.id;
    }
  }
  const { campaignUrl, statusUrl } = campaignUrls(env, opts.campaign ? { campaign: opts.campaign } : set);
  let c, st;
  try { [c, st] = await Promise.all([getJson(campaignUrl, env), next ? next.st : getJson(statusUrl, env)]); }
  catch (e) {
    if (fetchesLeft(env) < 1) { await setSetting(env, 'pass_again', '1'); return { assigned: 0, skipped: 'no request left in this pass' }; }
    await log(env, 'error', `scheduler: ${e.message}`);
    return { assigned: 0, error: e.message };
  }
  if (!opts.dry && await noteAuditMismatches(env, c.id, st.audit_mismatches, set)) return { assigned: 0, skipped: 'paused' };
  // in range mode need0 and need1 are always empty: the ledger says when every task is done
  const allSettled = st.mode === 'range'
    ? Boolean(st.complete)
    : Array.isArray(st.need0) && !st.need0.length && !(st.need1 || []).length;
  if (!opts.dry && allSettled && !set[`done_alerted:${c.id}`]) {
    await setSetting(env, `done_alerted:${c.id}`, iso(t));
    await log(env, 'campaign_done', `campaign ${c.id} has every work unit settled (${st.accepted} accepted)`);
  }
  if (!c.runner || !Array.isArray(st.need0)) {
    await log(env, 'error', 'scheduler: the campaign has no runner block');
    return { assigned: 0, error: 'no runner block' };
  }
  if (c.open === false) return { assigned: 0, reasons: [`campaign ${c.id} is closed`] };   // its results would be refused
  const heldRows = await rows(env, 'SELECT wu FROM accepted WHERE campaign = ?', c.id);
  const held = new Set(heldRows.map(x => x.wu));
  if (held.size > 0) {
    await exec(env, 'DELETE FROM accepted WHERE campaign = ? AND wu NOT IN (SELECT value FROM json_each(?))', c.id, JSON.stringify(st.need0));
  }
  const r = { ...c.runner };
  const isRange = c.mode === 'range' && Number(c.total_tasks) >= 1;
  const maxParts = Number(set.max_parts_per_run) >= 1 ? Math.min(Math.floor(Number(set.max_parts_per_run)), HARD_MAX_PARTS_PER_RUN) : DEFAULT_MAX_PARTS_PER_RUN;
  if (Number(set.assignment_wus) >= 1) r.assignment_wus = Math.min(Math.floor(Number(set.assignment_wus)), maxAssignmentWus(c, HARD_MAX_PARTS_PER_RUN));
  if (isRange) r.deadline_hours = Math.max(Number(r.deadline_hours) || 0, RANGE_DEADLINE_HOURS);
  if (Number(set.deadline_hours) > 0) r.deadline_hours = Math.min(Number(set.deadline_hours), MAX_DEADLINE_HOURS);
  await ensureOwnFork(env);

  const forks = await rows(env, `
    SELECT f.installation_id, f.repo, f.state, f.default_branch,
           (SELECT MAX(created) FROM assignments a WHERE a.repo = f.repo) AS last_served,
           (SELECT COUNT(*) FROM assignments a WHERE a.repo = f.repo AND a.state IN (${LIVE_SQL})) AS ending
    FROM forks f
    WHERE f.state IN ('active', 'needs_sync', 'owner_paused')
      AND NOT EXISTS (SELECT 1 FROM assignments a WHERE a.repo = f.repo AND a.state IN (${ACTIVE_SQL}))
    ORDER BY last_served IS NOT NULL, last_served, f.installation_id`);
  let assigned = 0;
  const reasons = [];
  if (!forks.length) reasons.push('no idle active forks');

  const readTaken = async () => new Set((await rows(env, 'SELECT wu FROM live_wus WHERE campaign = ?', c.id)).map(x => x.wu));
  let taken = isRange ? new Set() : await readTaken();
  if (isRange) {
    await trimAccepted(env, c.id, st);
    const snap = await snapshot(env, c.id);
    const free = await freeNow(env, c.id, snap, st);
    if (forks.length && free && !free.length && !worthJoining(snap.live)) {      // do not ask GitHub about every fork
      return { assigned: 0, reasons: forks.map(f => `${f.repo}: no open tasks left`) };
    }
  }

  let costs = null;
  const useStride = !isRange && !opts.only && !opts.dry && !(Array.isArray(opts.wus) && opts.wus.length);
  const targetMin = set.target_run_minutes === undefined || set.target_run_minutes === '' ? DEFAULT_TARGET_RUN_MIN : Number(set.target_run_minutes);
  const totalActiveRow = await one(env, `SELECT COUNT(*) AS n FROM forks WHERE state IN ('active', 'needs_sync', 'owner_paused')`);
  const totalActiveForks = Math.max(1, forks.length, Number(totalActiveRow?.n) || 0);
  if (!opts.dry && !isRange) {
    const open = st.need0.filter(w => !taken.has(w) && !held.has(w)).length;
    r.assignment_wus = (await estimateAssignmentWus(env, c.id, c.wu_size, r.assignment_wus, targetMin, open, totalActiveForks, targetMin === 0 ? HARD_MAX_PARTS_PER_RUN : maxParts)).wus;
  }
  let remForks = useStride ? forks.length : 1;

  for (const f of forks) {
    if (seen.has(f.repo)) continue;
    if (opts.only && f.repo.toLowerCase() !== String(opts.only).toLowerCase()) continue;
    const strideNow = useStride ? Math.max(1, remForks) : 1;
    if (useStride && remForks > 0) remForks--;
    if (f.ending >= MAX_ENDING_RUNS) { reasons.push(`${f.repo}: ${f.ending} runs are still ending`); continue; }

    if (!opts.only && set[`backoff:${f.repo}`]) {
      try {
        const bo = JSON.parse(set[`backoff:${f.repo}`]);
        if (bo.until && Date.parse(bo.until) > now(env)) {
          reasons.push(`${f.repo}: backoff until ${bo.until}`);
          continue;
        }
      } catch { /* ignore malformed backoff */ }
    }

    if (fetchesLeft(env) < FORK_FETCHES) {
      reasons.push(`${f.repo} and the forks after it are served by the next pass`);
      if (!opts.only && !opts.dry) await setSetting(env, 'pass_more', JSON.stringify([...seen]));
      break;
    }
    seen.add(f.repo);
    const off = await ownerPaused(env, f);
    if (off === true) {
      if (f.state !== 'owner_paused') {
        await exec(env, `UPDATE forks SET state = 'owner_paused', suspended_reason = ?, updated = ? WHERE installation_id = ?`,
          'paused by its owner (the vol-run workflow is disabled)', iso(now(env)), f.installation_id);
        await log(env, 'fork', `${f.repo} was paused by its owner`);
      }
      reasons.push(`${f.repo}: owner_paused`);
      continue;
    }
    if (f.state === 'owner_paused') {
      if (off !== false) { reasons.push(`${f.repo}: owner_paused`); continue; }
      await exec(env, `UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE installation_id = ?`, iso(now(env)), f.installation_id);
      await log(env, 'fork', `${f.repo} was resumed by its owner`);
      f.state = 'active';
    }

    let cur = await forkCurrent(env, f, r.min_commit);
    if (cur === false) {
      const sr = await syncFork(env, f);
      if (sr.ok) {
        await exec(env, `UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE installation_id = ?`,
          iso(now(env)), f.installation_id);
        await log(env, 'fork', `${f.repo}: auto-synced with upstream`);
        f.state = 'active';
        cur = true;
      } else {
        const why = sr.status === 403
          ? 'auto-sync denied (grant Contents+Workflows write on App) or press "Sync fork" on GitHub'
          : sr.status === 409
            ? 'auto-sync conflict (fork has own commits): press "Sync fork", then "Discard commits"'
            : 'older than min_commit: press "Sync fork" on GitHub';
        if (f.state !== 'needs_sync') {
          await exec(env, `UPDATE forks SET state = 'needs_sync', suspended_reason = ?, updated = ? WHERE installation_id = ?`,
            why, iso(now(env)), f.installation_id);
          await log(env, 'needs_sync', `${f.repo}: ${why}`);
        } else {
          await exec(env, `UPDATE forks SET suspended_reason = ?, updated = ? WHERE installation_id = ?`,
            why, iso(now(env)), f.installation_id);
        }
        reasons.push(`${f.repo}: needs_sync`);
        continue;
      }
    }
    if (cur === 'own') {
      const why = 'the fork has own commits on its branch: press "Sync fork", then "Discard commits"';
      if (f.state !== 'needs_sync') {
        await exec(env, `UPDATE forks SET state = 'needs_sync', suspended_reason = ?, updated = ? WHERE installation_id = ?`,
          why, iso(now(env)), f.installation_id);
        await log(env, 'needs_sync', `${f.repo}: the fork has commits of its own; its owner must discard them`);
      }
      reasons.push(`${f.repo}: needs_sync`);
      continue;
    }
    if (f.state === 'needs_sync') {
      if (cur !== true) { reasons.push(`${f.repo}: needs_sync`); continue; }
      await exec(env, `UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE installation_id = ?`, iso(now(env)), f.installation_id);
      await log(env, 'fork', `${f.repo} is synced and active again`);
    }

    let made = null;
    if (isRange) {
      made = await newRangeRun(env, c, st, f, Number(r.max_jobs) || VMS_PER_RUN, r.deadline_hours, reasons);
    } else {
      for (let attempt = 0; attempt < 3 && !made; attempt++) {
        if (attempt > 0) taken = await readTaken();
        let wus = st.need0.filter(w => !taken.has(w) && !held.has(w)).sort((x, y) => x - y);
        if (Array.isArray(opts.wus) && opts.wus.length) { const want = new Set(opts.wus); wus = wus.filter(w => want.has(w)); }
        if (useStride && strideNow > 1) wus = wus.filter((_, i) => i % strideNow === 0);
        wus = wus.slice(0, r.assignment_wus);
        if (opts.dry) {
          const w = Number.isInteger(opts.wus?.[0]) ? opts.wus[0] : 0;
          wus = w >= 0 && w * c.wu_size < c.M && !taken.has(w) ? [w] : [];
        }
        if (!wus.length) { reasons.push(`${f.repo}: no open WUs left`); break; }
        const id = randomId();
        const created = iso(now(env));
        try {
          const liveStmts = [];
          for (let i = 0; i < wus.length; i += 30) {
            const chunk = wus.slice(i, i + 30);
            const vals = chunk.map(() => '(?, ?, ?)').join(',');
            const args = [];
            for (const w of chunk) args.push(c.id, w, id);
            liveStmts.push(q(env, `INSERT INTO live_wus (campaign, wu, assignment) VALUES ${vals}`, ...args));
          }
          await batch(env, [
            q(env, `INSERT INTO assignments (id, campaign, repo, wus, state, created, deadline, attempts, requests) VALUES (?, ?, ?, ?, 'dispatched', ?, ?, 1, 0)`,
              id, c.id, f.repo, JSON.stringify(wus), created, iso(now(env) + r.deadline_hours * 3600 * 1000)),
            ...liveStmts,
          ]);
          made = { id, wus };
          for (const w of wus) taken.add(w);
        } catch (e) {
          if (attempt === 2) {
            const msg = String(e?.message || e);
            reasons.push(`${f.repo}: batch error (${msg.slice(0, 120)})`);
            if (!/UNIQUE constraint/i.test(msg)) await log(env, 'error', `${f.repo}: assignment batch failed: ${msg}`);
          }
        }
      }
    }
    if (!made) continue;

    let order = '';
    if (!isRange) {
      if (costs === null) costs = await partCosts(env, c.id);
      order = orderHint(partsOf(c, made.wus), costs);
    }
    const inputs = { assignment: made.id, campaign: c.id, wus: made.wus.join(','), controller: env.CONTROLLER_URL, ...(order ? { order } : {}) };
    const send = async () => {
      try {
        return await gh(env, 'POST', `/repos/${f.repo}/actions/workflows/vol-run.yml/dispatches`, await installationToken(env, f.installation_id),
          { ref: f.default_branch || 'main', inputs });
      } catch (e) { return { status: 0, data: { message: e.message }, retryAfterMs: 0 }; }
    };
    let res = await send();
    const transient = x => x.status === 0 || x.status === 429 || x.status >= 500;    // 0: the request itself failed
    if (transient(res)) res = await send();
    if (res.status === 204) {
      assigned++;
      if (set[`backoff:${f.repo}`]) await setSetting(env, `backoff:${f.repo}`, '');
      if (isRange) {
        await log(env, 'dispatch', `${f.repo}: slice ${made.tasks.toLocaleString()} tasks (${c.id}: ${made.wus.slice(0, 4).join(',')}${made.wus.length > 4 ? ',…' : ''})`);
      } else {
        await log(env, 'dispatch', `${f.repo}: ${opts.dry ? 'dry run, campaign ' + c.id + ', ' : ''}work units ${made.wus.join(',')}`);
      }
    } else if (transient(res)) {
      const prev = (() => { try { return JSON.parse(set[`backoff:${f.repo}`] || '{}'); } catch { return {}; } })();
      const tries = (Number(prev.tries) || 0) + 1;
      const baseMs = Math.min(3600 * 1000, 5 * 60 * 1000 * Math.pow(2, Math.min(tries - 1, 4)));
      const waitMs = Math.max(baseMs, Number(res.retryAfterMs) || 0);
      const until = iso(now(env) + waitMs);
      await finish(env, made.id, 'failed', { reason: `transient GitHub error (${res.status}), retrying after ${until}` });
      await setSetting(env, `backoff:${f.repo}`, JSON.stringify({ tries, until }));
      reasons.push(`${f.repo}: transient ${res.status} (backoff until ${until})`);
    } else {
      const msg = String(res.data?.message || '');
      const why = res.status === 404
        ? 'fork deleted or inaccessible (status 404): reinstall App or remove fork'
        : res.status === 409
          ? 'fork main has diverged (status 409): press "Sync fork" -> "Discard commits"'
          : (res.status === 403 || /disabled|not enabled/i.test(msg))
            ? `Actions are off in the fork (status ${res.status}): enable them on its Actions tab${msg ? ' (GitHub: ' + msg.slice(0, 160) + ')' : ''}`
            : `dispatch failed (status ${res.status}${msg ? ': ' + msg.slice(0, 100) : ''})`;
      await finish(env, made.id, 'failed', { reason: why });
      await exec(env, `UPDATE forks SET state = 'paused', suspended_reason = ?, updated = ? WHERE installation_id = ?`, why, iso(now(env)), f.installation_id);
      await log(env, 'paused', `${f.repo}: ${why}`);
      reasons.push(`${f.repo}: ${why}`);
    }
  }
  return { assigned, reasons };
}
