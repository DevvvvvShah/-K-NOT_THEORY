// Scheduler, stuck-state recovery, collect queue management, and D1 pruning (Layer 3).

import { iso, now, randomId } from '../lib/util.mjs';
import { MAX_RANGE_INTERVALS, intersectRanges, parseRanges, subtractRanges, takePending, takeRanges } from '../lib/intervals.mjs';
import {
  DEFAULT_MAX_PARTS_PER_RUN, DEFAULT_TARGET_RUN_MIN, HARD_MAX_PARTS_PER_RUN,
  estimateAssignmentWus, maxAssignmentWus, orderHint, partsOf,
} from '../lib/sizing.mjs';
import { budgetForkSlices } from '../lib/velocity.mjs';
import {
  DEFAULT_INTERVAL_MIN, LIVE_SQL, MAX_DEADLINE_HOURS, PRUNE_AFTER_MS, PRUNE_EVERY_MS,
  acquireLease, campaignUrls, casSetting, exec, finish, getSettings, log, noteConflicts, one, q, releaseLease, rows, setSetting,
} from '../infra/db.mjs';
import {
  cancelRun, dispatchCollect, ensureOwnFork, forkCurrent, getJson, gh, installationToken, ownerPaused, syncFork,
} from '../infra/github.mjs';

export const PAUSE_RETRY_MS = 6 * 3600 * 1000;
export const ACTIONS_RETRY_MS = 14 * 60 * 1000;
export const COLLECT_RETRY_MS = 20 * 60 * 1000;
export const MAX_COLLECT_DISPATCHES = 3;
export const MAX_COLLECT_IN_FLIGHT = 2;
export const STUCK_MS = 30 * 60 * 1000;
// range_quorum: a range collected this recently is not given out for its second run, because
// status.json may not show that run yet.
export const PENDING_SETTLE_MS = 15 * 60 * 1000;

export async function drainCollectQueue(env) {
  const activeRow = await one(env, `SELECT COUNT(*) AS n FROM collecting WHERE dispatches > 0`);
  const inFlight = Number(activeRow?.n) || 0;
  if (inFlight >= MAX_COLLECT_IN_FLIGHT) return 0;
  const queued = await rows(env, `SELECT a.id, a.campaign, a.repo, a.wus, a.run_id
                                  FROM collecting c JOIN assignments a ON a.id = c.assignment
                                  WHERE c.dispatches = 0 AND a.state = 'collecting'
                                  ORDER BY c.since ASC LIMIT ?`, MAX_COLLECT_IN_FLIGHT - inFlight);
  let started = 0;
  for (const a of queued) {
    await exec(env, 'UPDATE collecting SET since = ?, dispatches = 1 WHERE assignment = ?', iso(now(env)), a.id);
    const status = await dispatchCollect(env, a, a.run_id);
    if (status !== 204) {
      await finish(env, a.id, 'failed', { reason: `collect dispatch status ${status}` });
      await log(env, 'error', `could not start queued vol-collect for ${a.repo} (status ${status})`);
    } else {
      started++;
      await log(env, 'run', `${a.repo}: dequeued run ${a.run_id} for collecting`);
    }
  }
  return started;
}

export async function runCompleted(env, a, run) {
  await exec(env, 'UPDATE assignments SET run_id = ? WHERE id = ?', run.id, a.id);
  if (run.conclusion === 'skipped') {
    await finish(env, a.id, 'failed', { reason: 'run skipped' });
    await log(env, 'run', `${a.repo}: run skipped`);
    return;
  }
  if (run.conclusion === 'cancelled' || run.conclusion === 'failure') {
    let hasResult = false;
    try {
      const f = await one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', a.repo);
      if (f) {
        const ar = await gh('GET', `/repos/${a.repo}/actions/runs/${run.id}/artifacts?name=result&per_page=10`,
          await installationToken(env, f.installation_id));
        if (ar.status === 200 && Array.isArray(ar.data?.artifacts)) {
          const totalCount = Number.isInteger(ar.data.total_count) ? ar.data.total_count : ar.data.artifacts.length;
          hasResult = totalCount > 0 && ar.data.artifacts.some(x => x.name === 'result' && !x.expired);
        }
      }
    } catch { hasResult = false; }
    if (!hasResult) {
      const reason = run.conclusion === 'cancelled' ? 'run cancelled' : 'run failure (no result artifact)';
      await finish(env, a.id, 'failed', { reason });
      await log(env, 'run', `${a.repo}: ${reason}`);
      return;
    }
  }
  const activeRow = await one(env, `SELECT COUNT(*) AS n FROM collecting WHERE dispatches > 0`);
  const inFlight = Number(activeRow?.n) || 0;
  if (inFlight >= MAX_COLLECT_IN_FLIGHT) {
    await env.DB.batch([
      q(env, `UPDATE assignments SET state = 'collecting' WHERE id = ?`, a.id),
      q(env, `INSERT INTO collecting (assignment, since, dispatches) VALUES (?, ?, 0)
              ON CONFLICT(assignment) DO UPDATE SET since = excluded.since, dispatches = 0`, a.id, iso(now(env))),
    ]);
    await log(env, 'run', `${a.repo}: run ${run.id} ended (${run.conclusion}), queued for collecting (${inFlight}/${MAX_COLLECT_IN_FLIGHT} in flight)`);
    return;
  }
  await env.DB.batch([
    q(env, `UPDATE assignments SET state = 'collecting' WHERE id = ?`, a.id),
    q(env, `INSERT INTO collecting (assignment, since, dispatches) VALUES (?, ?, 1)
            ON CONFLICT(assignment) DO UPDATE SET since = excluded.since, dispatches = 1`, a.id, iso(now(env))),
  ]);
  const status = await dispatchCollect(env, a, run.id);
  if (status !== 204) {
    await finish(env, a.id, 'failed', { reason: `collect dispatch status ${status}` });
    await log(env, 'error', `could not start vol-collect for ${a.repo} (status ${status})`);
  } else {
    await log(env, 'run', `${a.repo}: run ${run.id} ended (${run.conclusion}), collecting`);
  }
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

export async function unstick(env, t) {
  const stuck = iso(t - STUCK_MS);
  for (const a of await rows(env, `SELECT id, repo, run_id FROM assignments WHERE state = 'dispatched' AND created < ?`, stuck)) {
    await finish(env, a.id, 'expired', { reason: 'the run did not start' });
    await exec(env, `UPDATE forks SET state = 'paused', suspended_reason = ?, updated = ? WHERE lower(repo) = lower(?) AND state = 'active'`,
      'the run did not start', iso(t), a.repo);
    await log(env, 'expired', `${a.repo}: assignment ${a.id.slice(0, 8)} did not start within 30 minutes`);
    await cancelRun(env, a);
  }
  for (const a of await rows(env, `SELECT id, campaign, repo, wus, run_id FROM assignments WHERE state = 'running' AND run_id IS NOT NULL AND created < ?`, stuck)) {
    try {
      const f = await one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', a.repo);
      if (!f) continue;
      const r = await gh('GET', `/repos/${a.repo}/actions/runs/${a.run_id}`, await installationToken(env, f.installation_id));
      if (r.status === 404) {
        await finish(env, a.id, 'failed', { reason: 'the run is gone' });
        await log(env, 'run', `${a.repo}: run ${a.run_id} is gone`);
      } else if (r.status === 200 && r.data?.status === 'completed') {
        await runCompleted(env, a, { id: a.run_id, conclusion: r.data.conclusion });
      }
    } catch { /* tried again at the next pass */ }
  }
  const rowsC = await rows(env, `SELECT a.id, a.campaign, a.repo, a.wus, a.run_id, c.since, c.dispatches FROM assignments a
                                 LEFT JOIN collecting c ON c.assignment = a.id WHERE a.state = 'collecting'`);
  for (const a of rowsC) {
    if (!a.since) {
      await exec(env, 'INSERT OR IGNORE INTO collecting (assignment, since, dispatches) VALUES (?, ?, 1)', a.id, iso(t));
      continue;
    }
    if (a.dispatches === 0) continue;
    if (t - Date.parse(a.since) < COLLECT_RETRY_MS) continue;
    if (a.dispatches >= MAX_COLLECT_DISPATCHES) {
      await finish(env, a.id, 'failed', { reason: 'collect did not finish' });
      await log(env, 'error', `${a.repo}: collect did not finish`);
      continue;
    }
    await exec(env, 'UPDATE collecting SET since = ?, dispatches = dispatches + 1 WHERE assignment = ?', iso(t), a.id);
    const status = await dispatchCollect(env, a, a.run_id);
    await log(env, 'run', `${a.repo}: collect started again (start ${a.dispatches + 1} of ${MAX_COLLECT_DISPATCHES}, status ${status})`);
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
  await env.DB.batch(stmts);
  if (oldRows.length) {
    const nextWatermark = oldRows[oldRows.length - 1].finished;
    if (nextWatermark && nextWatermark > watermark) {
      await setSetting(env, 'last_pruned_finished', nextWatermark);
    }
  }
  await setSetting(env, 'last_prune', iso(t));
  return { skipped: false };
}

/** The first campaign of the queue (settings.queue) that still has tasks nobody holds, or null. */
export async function nextInQueue(env, set) {
  for (const id of String(set.queue || '').split(',').filter(Boolean)) {
    let st;
    try { st = await getJson(campaignUrls(env, { campaign: id }).statusUrl, env); }
    catch (e) { await log(env, 'error', `scheduler: queued campaign ${id}: ${e.message}`); continue; }
    if (st.mode !== 'range') {
      if ((st.need0 || []).length) return id;
      continue;
    }
    const held = [];
    for (const row of await rows(env, `SELECT wus FROM assignments WHERE campaign = ? AND state IN (${LIVE_SQL})`, id)) {
      try { held.push(...parseRanges(JSON.parse(row.wus || '[]'))); } catch { /* ignore */ }
    }
    try { held.push(...parseRanges(JSON.parse(set[`accepted_ranges:${id}`] || '[]'))); } catch { /* ignore */ }
    if (subtractRanges(st.remaining || [], held).length) return id;
  }
  return null;
}

export async function schedule(env, opts = {}) {
  const set = await getSettings(env);
  const t = now(env);
  if ((opts.cron || opts.event) && set.paused === '1') return { assigned: 0, skipped: 'paused' };
  if (opts.cron) {
    const every = Math.max(5, Number(set.interval_min) || DEFAULT_INTERVAL_MIN);
    const last = Date.parse(String(set.last_pass || '').split(' ')[0]);
    if (Number.isFinite(last) && t - last < every * 60 * 1000 - 30 * 1000) return { assigned: 0, skipped: 'interval' };
  }
  try { await setSetting(env, 'last_pass', `${iso(t)} ${opts.cron ? 'cron' : 'manual'}`); } catch { /* old database */ }
  // With a queue, each pass serves the first campaign that has open tasks, so no fork waits for the last
  // runs of a shorter length, and tasks of a failed run are picked up again.  With nothing open anywhere the
  // pass goes on with the current campaign, which still expires and collects the live runs.
  if (!opts.campaign && !opts.dry && set.queue) {
    const next = await nextInQueue(env, set);
    if (next && next !== set.campaign) {
      await setSetting(env, 'campaign', next);
      await log(env, 'campaign', `queue: now serving ${next}`);
      set.campaign = next;
    }
  }
  const { campaignUrl, statusUrl } = campaignUrls(env, opts.campaign ? { campaign: opts.campaign } : set);
  let c, st;
  try { [c, st] = await Promise.all([getJson(campaignUrl, env), getJson(statusUrl, env)]); }
  catch (e) { await log(env, 'error', `scheduler: ${e.message}`); return { assigned: 0, error: e.message }; }
  if (!opts.dry && await noteConflicts(env, c.id, st.conflict_count, set)) return { assigned: 0, skipped: 'paused' };
  // range_quorum: need0 is always empty in range mode, and done means confirmed
  const allSettled = st.range_quorum === 2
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
  const heldRows = await rows(env, 'SELECT wu FROM accepted WHERE campaign = ?', c.id);
  const held = new Set(heldRows.map(x => x.wu));
  if (held.size > 0) {
    await exec(env, 'DELETE FROM accepted WHERE campaign = ? AND wu NOT IN (SELECT value FROM json_each(?))', c.id, JSON.stringify(st.need0));
  }
  const r = { ...c.runner };
  const maxParts = Number(set.max_parts_per_run) >= 1 ? Math.min(Math.floor(Number(set.max_parts_per_run)), HARD_MAX_PARTS_PER_RUN) : DEFAULT_MAX_PARTS_PER_RUN;
  if (Number(set.assignment_wus) >= 1) r.assignment_wus = Math.min(Math.floor(Number(set.assignment_wus)), maxAssignmentWus(c, HARD_MAX_PARTS_PER_RUN));
  if (Number(set.deadline_hours) > 0) r.deadline_hours = Math.min(Number(set.deadline_hours), MAX_DEADLINE_HOURS);

  for (const a of await rows(env, `SELECT id, repo, run_id FROM assignments WHERE state IN ('dispatched','running','collecting') AND deadline < ?`, iso(t))) {
    await finish(env, a.id, 'expired', { reason: 'deadline passed' });
    await log(env, 'expired', `${a.repo}: assignment ${a.id.slice(0, 8)} passed its deadline`);
    await cancelRun(env, a);
  }
  await unstick(env, t);
  await exec(env, `UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE state = 'paused' AND COALESCE(suspended_reason, '') NOT IN ('paused by admin', 'by the operator') AND ((COALESCE(suspended_reason, '') LIKE 'Actions are off%' AND updated < ?) OR updated < ?)`, iso(t), iso(t - ACTIONS_RETRY_MS), iso(t - PAUSE_RETRY_MS));
  await ensureOwnFork(env);

  const forks = await rows(env, `
    SELECT f.installation_id, f.repo, f.state, f.default_branch,
           f.ewma_campaign, f.ewma_tasks_ch, f.ewma_mnodes_cs, f.ewma_cv, f.ewma_eff, f.ewma_samples,
           (SELECT MAX(created) FROM assignments a WHERE a.repo = f.repo) AS last_served,
           (SELECT COUNT(*) FROM assignments a WHERE a.repo = f.repo AND a.created > ?) AS runs_today
    FROM forks f
    WHERE f.state IN ('active', 'needs_sync', 'owner_paused')
      AND NOT EXISTS (SELECT 1 FROM assignments a WHERE a.repo = f.repo AND a.state IN ('dispatched','running','collecting'))
    ORDER BY last_served IS NOT NULL, last_served, f.installation_id`, iso(t - 24 * 3600 * 1000));
  let assigned = 0;
  const reasons = [];
  if (!forks.length) reasons.push('no idle active forks');

  const isRange = c.mode === 'range' && Number(c.total_tasks) >= 1;
  const leaseKey = isRange ? `sched_lock:${c.id}` : null;
  const leaseVal = leaseKey ? await acquireLease(env, leaseKey, randomId()) : null;
  if (leaseKey && !leaseVal) {
    return { assigned: 0, reasons: ['range scheduler busy'] };
  }
  try {
  const readTaken = async () => new Set((await rows(env, 'SELECT wu FROM live_wus WHERE campaign = ?', c.id)).map(x => x.wu));
  let taken = isRange ? new Set() : await readTaken();
  let freeRangePool = [];
  const isQuorum = isRange && st.range_quorum === 2;
  let notForSecondRun = [];
  if (isRange) {
    const liveRangeRows = await rows(env, `SELECT wus FROM assignments WHERE campaign = ? AND state IN (${LIVE_SQL})`, c.id);
    const liveIvs = [];
    for (const row of liveRangeRows) {
      try { liveIvs.push(...parseRanges(JSON.parse(row.wus || '[]'))); } catch { /* ignore */ }
    }
    const accKey = `accepted_ranges:${c.id}`;
    let accActive = [];
    await casSetting(env, accKey, prevStr => {
      let accRaw = [];
      try { accRaw = parseRanges(JSON.parse(prevStr || '[]')); } catch { accRaw = []; }
      accActive = accRaw.length ? intersectRanges(accRaw, st.remaining || []) : [];
      if (!accRaw.length) return prevStr;
      return accActive.length ? JSON.stringify(accActive) : null;
    });
    freeRangePool = subtractRanges(subtractRanges(st.remaining || [], liveIvs), accActive);
    if (isQuorum) {
      notForSecondRun = [...liveIvs];
      const recent = await rows(env, `SELECT wus FROM assignments WHERE campaign = ? AND state = 'done' AND finished > ?`,
        c.id, iso(t - PENDING_SETTLE_MS));
      for (const row of recent) {
        try { notForSecondRun.push(...parseRanges(JSON.parse(row.wus || '[]'))); } catch { /* ignore */ }
      }
    }
  }
  // tasks run so far, each run counted once (total_nodes counts both runs under range_quorum)
  const runTasks = isQuorum ? (st.covered_tasks ?? 0) + (st.done ?? 0) : st.done ?? st.covered_tasks ?? 0;
  let secondBudgets = null;

  let costs = null;
  const useStride = !isRange && !opts.only && !opts.dry && !(Array.isArray(opts.wus) && opts.wus.length);
  const targetMin = set.target_run_minutes === undefined || set.target_run_minutes === '' ? DEFAULT_TARGET_RUN_MIN : Number(set.target_run_minutes);
  const freeOpenCount = isRange ? freeRangePool.reduce((s, [a, b]) => s + (b - a), 0) : st.need0.filter(w => !taken.has(w) && !held.has(w)).length;
  const totalActiveRows = await rows(env, `SELECT repo, ewma_campaign, ewma_tasks_ch FROM forks WHERE state IN ('active', 'needs_sync', 'owner_paused')`);
  const totalActiveForks = Math.max(forks.length, totalActiveRows.length);
  const sizing = opts.dry || isRange
    ? { wus: r.assignment_wus }
    : await estimateAssignmentWus(env, c.id, c.wu_size, r.assignment_wus, targetMin, freeOpenCount, totalActiveForks, targetMin === 0 ? HARD_MAX_PARTS_PER_RUN : maxParts);
  r.assignment_wus = sizing.wus;
  let remForks = (useStride || isRange) ? forks.length : 1;
  const stTotalNodes = st.total_nodes ?? st.totals?.nodes
    ?? (st.nodes && typeof st.nodes === 'object' ? Object.values(st.nodes).reduce((s, v) => s + (Number(v) || 0), 0) : 0);
  const rangeBudgets = isRange
    ? budgetForkSlices(
        forks.map(fk => ({ ...fk, max_jobs: fk.max_jobs ?? r.max_jobs ?? 20 })),
        c.id,
        freeRangePool.reduce((s, [a, b]) => s + (b - a), 0),
        { done: isQuorum ? runTasks : st.done ?? st.covered_tasks ?? st.accepted ?? 0, total_nodes: stTotalNodes },
        { allForks: totalActiveRows.map(fk => ({ ...fk, max_jobs: r.max_jobs ?? 20 })) },
      )
    : null;

  for (const f of forks) {
    if (opts.only && f.repo.toLowerCase() !== String(opts.only).toLowerCase()) continue;
    const useFairDiv = useStride || isRange;
    const strideNow = useFairDiv ? Math.max(1, remForks) : 1;
    if (useFairDiv && remForks > 0) remForks--;

    if (!opts.only && set[`backoff:${f.repo}`]) {
      try {
        const bo = JSON.parse(set[`backoff:${f.repo}`]);
        if (bo.until && Date.parse(bo.until) > now(env)) {
          reasons.push(`${f.repo}: backoff until ${bo.until}`);
          continue;
        }
      } catch { /* ignore malformed backoff */ }
    }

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
      const remTasks = freeRangePool.reduce((s, [a, b]) => s + (b - a), 0);
      let slice, rest = freeRangePool;
      const second = remTasks <= 0 && isQuorum;
      if (second) {
        // no never-run task is free: run another owner's unconfirmed chunks again
        const pendingLen = (st.pending || []).reduce((s, [a, b]) => s + (b - a), 0);
        if (secondBudgets === null) {
          secondBudgets = budgetForkSlices(forks.map(fk => ({ ...fk, max_jobs: fk.max_jobs ?? r.max_jobs ?? 20 })),
            c.id, pendingLen, { done: runTasks, total_nodes: stTotalNodes });
        }
        const share = Math.max(1, secondBudgets.get(f.repo) || Math.ceil(pendingLen / forks.length));
        slice = takePending(st.pending, f.repo.split('/')[0], notForSecondRun, share, MAX_RANGE_INTERVALS);
      } else {
        if (remTasks <= 0) { reasons.push(`${f.repo}: no open tasks left`); continue; }
        const share = Math.min(remTasks, Math.max(1, rangeBudgets?.get(f.repo) ?? Math.ceil(remTasks / Math.max(1, strideNow))));
        ({ taken: slice, rest } = takeRanges(freeRangePool, share, MAX_RANGE_INTERVALS));
      }
      if (!slice.length) { reasons.push(`${f.repo}: no open tasks left`); continue; }
      const rangeTokens = slice.map(([a, b]) => `${a}:${b}`);
      const id = randomId();
      const created = iso(now(env));
      try {
        await exec(env, `INSERT INTO assignments (id, campaign, repo, wus, state, created, deadline, attempts, requests) VALUES (?, ?, ?, ?, 'dispatched', ?, ?, 1, 0)`,
          id, c.id, f.repo, JSON.stringify(rangeTokens), created, iso(now(env) + r.deadline_hours * 3600 * 1000));
        made = { id, wus: rangeTokens, tasks: slice.reduce((s, [a, b]) => s + (b - a), 0), second };
        freeRangePool = rest;
        if (second) notForSecondRun = [...notForSecondRun, ...slice];
      } catch (e) {
        reasons.push(`${f.repo}: range insert error (${String(e?.message || e).slice(0, 120)})`);
      }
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
          await env.DB.batch([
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
        return await gh('POST', `/repos/${f.repo}/actions/workflows/vol-run.yml/dispatches`, await installationToken(env, f.installation_id),
          { ref: f.default_branch || 'main', inputs });
      } catch (e) { return { status: 0, data: { message: e.message }, retryAfterMs: 0 }; }
    };
    let res = await send();
    if (res.status === 429 || res.status >= 500) res = await send();
    if (res.status === 204) {
      assigned++;
      if (set[`backoff:${f.repo}`]) await setSetting(env, `backoff:${f.repo}`, '');
      if (isRange) {
        await log(env, 'dispatch', `${f.repo}: ${made.second ? 'second-run' : 'liquid'} slice ${made.tasks.toLocaleString()} tasks (1/${forks.length}: ${made.wus.slice(0, 4).join(',')}${made.wus.length > 4 ? ',…' : ''})`);
      } else {
        await log(env, 'dispatch', `${f.repo}: ${opts.dry ? 'dry run, campaign ' + c.id + ', ' : ''}work units ${made.wus.join(',')}`);
      }
    } else if (res.status === 429 || res.status >= 500) {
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
  } finally {
    if (leaseKey && leaseVal) await releaseLease(env, leaseKey, leaseVal);
  }
}
