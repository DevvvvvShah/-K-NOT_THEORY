// POST /progress, POST /claim (OIDC from fork VMs), and POST /collected (bearer token from vol-collect) (Layer 3).

import { ID_RE, iso, json, now, sameSecret } from '../lib/util.mjs';
import { parseRanges, rangeLen, sliceRangesByOffset, subtractRanges, takeRanges } from '../lib/intervals.mjs';
import { getJson } from '../infra/github.mjs';
import { updateForkVelocity } from '../lib/velocity.mjs';
import { LIVE, LIVE_SQL, acquireLease, alert, campaignUrls, casSetting, exec, finish, getSettings, log, noteConflicts, one, q, releaseLease, rows, setSetting } from '../infra/db.mjs';
import { WORKFLOW_PATH } from '../infra/github.mjs';
import { verifyOidc } from '../infra/auth.mjs';
import { drainCollectQueue, schedule } from './scheduler.mjs';

const MAX_REQUESTS_PER_ASSIGNMENT = 5000;
const CLAIM_CAS_RETRIES = 16;
const FIRST_CLAIM_TASKS = 10000;
// collect is given an assignment's ranges as one input of at most 128 intervals
const MAX_ASSIGNMENT_INTERVALS = 120;

const num = x => (typeof x === 'number' && Number.isFinite(x) && x >= 0 ? x : null);
const int0 = x => (typeof x === 'number' && Number.isFinite(x) && x >= 0 ? Math.min(Number.MAX_SAFE_INTEGER, Math.floor(x)) : 0);

async function verifyVmRequest(request, env, allowedStates = LIVE) {
  const m = /^Bearer (\S+)$/.exec(request.headers.get('Authorization') || '');
  if (!m) return { err: json({ error: 'no token' }, 401) };
  let claims = null;
  try { claims = await verifyOidc(env, m[1]); } catch { claims = null; }
  if (!claims) return { err: json({ error: 'bad token' }, 401) };
  const text = await request.text();
  if (text.length > 65536) return { err: json({ error: 'too large' }, 413) };
  let b;
  try { b = JSON.parse(text); } catch { return { err: json({ error: 'bad json' }, 400) }; }
  if (!b || !ID_RE.test(String(b.assignment))) return { err: json({ error: 'bad assignment' }, 400) };
  const a = await one(env, 'SELECT * FROM assignments WHERE id = ?', b.assignment);
  if (!a) return { err: json({ error: 'unknown assignment' }, 404) };
  const repo = String(claims.repository || '').toLowerCase();
  const ref = String(claims.workflow_ref || '').toLowerCase();
  if (repo !== String(a.repo).toLowerCase()) return { err: json({ error: 'wrong repository' }, 403) };
  if (!ref.startsWith(`${repo}/${WORKFLOW_PATH}@`)) return { err: json({ error: 'wrong workflow' }, 403) };
  if (claims.runner_environment !== 'github-hosted') return { err: json({ error: 'runner is not github-hosted' }, 403) };
  if (!allowedStates.includes(a.state)) return { err: json({ error: 'assignment is not live' }, 409) };
  return { a, b };
}

/**
 * Work for a run whose own slice is used up: tasks nobody holds, else the far end of the slice with the most
 * unclaimed tasks (at most half of it).  They become this assignment's tasks, already claimed, so no run waits while
 * another still has work queued, whatever the forks' speeds or the binary.  Returns the ranges, or null if there is
 * nothing to take, or 'busy' if the scheduler or another claim holds the campaign.
 */
async function moreWork(env, a, reqTasks) {
  const set = await getSettings(env);
  const lockKey = `sched_lock:${a.campaign}`;
  const lock = await acquireLease(env, lockKey, `claim:${a.id}:${now(env)}:${Math.random()}`);
  if (!lock) return 'busy';
  try {
    const urls = campaignUrls(env, { campaign: a.campaign });
    let c, st;
    try { [c, st] = await Promise.all([getJson(urls.campaignUrl, env), getJson(urls.statusUrl, env)]); }
    catch { return null; }
    // a second run of a chunk must come from another owner: the scheduler decides that
    if (c.id !== a.campaign || st.mode !== 'range' || Number(c.range_quorum) >= 2) return null;

    const live = await rows(env, `SELECT id, wus, claim_cursor FROM assignments WHERE campaign = ? AND state IN (${LIVE_SQL})`, a.campaign);
    const rangesOf = row => { try { return parseRanges(JSON.parse(row.wus || '[]')); } catch { return []; } };
    const mine = live.find(x => x.id === a.id);
    if (!mine) return null;
    const stmts = [];
    let taken = [];

    if (set.paused !== '1') {
      let accepted = [];
      try { accepted = parseRanges(JSON.parse(set[`accepted_ranges:${a.campaign}`] || '[]')); } catch { accepted = []; }
      const free = subtractRanges(st.remaining || [], [...live.flatMap(rangesOf), ...accepted]);
      taken = takeRanges(free, reqTasks, 4).taken;
    }
    if (!taken.length) {
      // only from a run that claims (claim_cursor > 0): one that does not is working on its whole slice
      let victim = null, left = 1;
      for (const x of live) {
        const unclaimed = rangeLen(rangesOf(x)) - (Number(x.claim_cursor) || 0);
        if (x.id !== a.id && Number(x.claim_cursor) > 0 && unclaimed > left) { victim = x; left = unclaimed; }
      }
      if (!victim) return null;
      const ivs = rangesOf(victim);
      const total = rangeLen(ivs);
      const keep = total - Math.min(reqTasks, Math.floor(left / 2));
      taken = sliceRangesByOffset(ivs, keep, total);
      // offsets below `keep` are unchanged, so the victim's cursor still points at the same tasks
      stmts.push(q(env, `UPDATE assignments SET wus = ? WHERE id = ? AND COALESCE(claim_cursor, 0) <= ?`,
        JSON.stringify(sliceRangesByOffset(ivs, 0, keep).map(([lo, hi]) => `${lo}:${hi}`)), victim.id, keep));
    }
    if (!taken.length) return null;
    const merged = parseRanges([...rangesOf(mine), ...taken]);
    if (merged.length > MAX_ASSIGNMENT_INTERVALS) return null;
    if (stmts.length) {
      // the victim first: if it claimed past `keep` meanwhile, nothing is moved
      const r = await stmts[0].run();
      if (!r.meta?.changes) return 'busy';
    }
    await exec(env, 'UPDATE assignments SET wus = ?, claim_cursor = ?, requests = requests + 1 WHERE id = ?',
      JSON.stringify(merged.map(([lo, hi]) => `${lo}:${hi}`)), rangeLen(merged), a.id);
    return taken;
  } finally {
    await releaseLease(env, lockKey, lock);
  }
}

export async function claim(request, env) {
  const auth = await verifyVmRequest(request, env, ['dispatched', 'running']);
  if (auth.err) return auth.err;
  const { a, b } = auth;
  let assigned;
  try { assigned = parseRanges(JSON.parse(a.wus || '[]')); } catch { assigned = []; }
  let total = rangeLen(assigned);
  if (total <= 0) return json({ error: 'not a range assignment' }, 400);

  const doneTasks = int0(b.done_tasks);
  const doneNodes = int0(b.done_nodes);
  const doneSecs = int0(b.done_secs);
  const want = int0(b.want);
  // A VM's first claim has no `want` yet (no speed measured): the 20 VMs of a run get at most FIRST_CLAIM_TASKS
  // between them, and later claims are sized from the measured speed.
  const defaultChunk = Math.max(1, Math.min(Math.ceil(total / 160), FIRST_CLAIM_TASKS / 20));
  const maxClaim = Math.max(1, Math.ceil(total / 10));
  const reqTasks = want > 0 ? Math.max(1, Math.min(want, maxClaim)) : defaultChunk;

  let row = a;
  for (let attempt = 0; attempt < CLAIM_CAS_RETRIES; attempt++) {
    if (attempt > 0) {
      row = await one(env, 'SELECT state, claim_cursor, requests, wus FROM assignments WHERE id = ?', a.id);
    }
    if (!row || (row.state !== 'dispatched' && row.state !== 'running')) {
      return json({ error: 'assignment is not live' }, 409);
    }
    if ((Number(row.requests) || 0) >= MAX_REQUESTS_PER_ASSIGNMENT) {
      return json({ error: 'rate limit' }, 429);
    }
    const cur = Math.max(0, Math.floor(Number(row.claim_cursor) || 0));
    try { assigned = parseRanges(JSON.parse(row.wus || '[]')); } catch { assigned = []; }
    total = rangeLen(assigned);
    if (cur >= total) {
      const more = await moreWork(env, a, reqTasks);
      if (more === 'busy') return json({ error: 'contended, retry' }, 503, { 'Retry-After': '1' });
      const upd = await exec(env, `UPDATE assignments SET
          tasks_done = COALESCE(tasks_done, 0) + ?,
          nodes_done = COALESCE(nodes_done, 0) + ?,
          cpu_secs = COALESCE(cpu_secs, 0) + ?,
          requests = requests + 1
        WHERE id = ? AND state IN ('dispatched', 'running') AND requests < ?`,
        doneTasks, doneNodes, doneSecs, a.id, MAX_REQUESTS_PER_ASSIGNMENT);
      if (!upd.meta?.changes) {
        const curRow = await one(env, 'SELECT state, requests FROM assignments WHERE id = ?', a.id);
        if (!curRow || (curRow.state !== 'dispatched' && curRow.state !== 'running')) {
          return json({ error: 'assignment is not live' }, 409);
        }
        return json({ error: 'rate limit' }, 429);
      }
      if (more) {
        return json({ ok: true, ranges: more.map(([lo, hi]) => `${lo}:${hi}`), tasks: rangeLen(more), remaining: 0, done: false });
      }
      return json({ ok: true, ranges: [], tasks: 0, remaining: 0, done: true });
    }
    const next = Math.min(total, cur + reqTasks);
    const used = await exec(env, `UPDATE assignments SET
        claim_cursor = ?,
        state = CASE WHEN state = 'dispatched' THEN 'running' ELSE state END,
        tasks_done = COALESCE(tasks_done, 0) + ?,
        nodes_done = COALESCE(nodes_done, 0) + ?,
        cpu_secs = COALESCE(cpu_secs, 0) + ?,
        requests = requests + 1
      WHERE id = ?
        AND state IN ('dispatched', 'running')
        AND COALESCE(claim_cursor, 0) = ?
        AND wus = ?
        AND requests < ?`,
      next, doneTasks, doneNodes, doneSecs, a.id, cur, row.wus, MAX_REQUESTS_PER_ASSIGNMENT);
    if (used.meta?.changes) {
      const slice = sliceRangesByOffset(assigned, cur, next);
      return json({
        ok: true,
        ranges: slice.map(([lo, hi]) => `${lo}:${hi}`),
        tasks: next - cur,
        remaining: total - next,
        done: false,
      });
    }
  }
  return json({ error: 'contended, retry' }, 503, { 'Retry-After': '1' });
}

export async function progress(request, env) {
  const auth = await verifyVmRequest(request, env, LIVE);
  if (auth.err) return auth.err;
  const { a, b } = auth;
  const used = await exec(env, 'UPDATE assignments SET requests = requests + 1 WHERE id = ? AND requests < ?', a.id, MAX_REQUESTS_PER_ASSIGNMENT);
  if (!used.meta?.changes) return json({ error: 'rate limit' }, 429);

  const t = iso(now(env));
  const R = b.R;
  if (b.event === 'built') {
    await exec(env, `UPDATE assignments SET state = 'running' WHERE id = ? AND state = 'dispatched'`, a.id);
    return json({ ok: true, claim_v1: true });
  } else if (b.event === 'vm_done') {
    await exec(env, `UPDATE assignments SET
        vms_done = COALESCE(vms_done, 0) + 1,
        tasks_done = COALESCE(tasks_done, 0) + ?,
        nodes_done = COALESCE(nodes_done, 0) + ?,
        cpu_secs = COALESCE(cpu_secs, 0) + ?
      WHERE id = ? AND state IN ('dispatched', 'running')`,
      int0(b.tasks), int0(b.nodes), int0(b.secs), a.id);
  } else if (b.event === 'bin_done') {
    const items = [];
    if (Array.isArray(b.done)) {
      for (const row of b.done.slice(0, 200)) {
        if (Array.isArray(row) && Number.isInteger(row[0]) && row[0] >= 0) {
          items.push([row[0], 'done', num(row[1]), num(row[2])]);
        }
      }
    }
    if (Array.isArray(b.failed)) {
      for (const row of b.failed.slice(0, 200)) {
        if (Array.isArray(row) && Number.isInteger(row[0]) && row[0] >= 0) {
          items.push([row[0], 'failed', num(row[1]), null]);
        }
      }
    }
    if (items.length) {
      const stmts = [];
      for (let i = 0; i < items.length; i += 15) {
        const chunk = items.slice(i, i + 15);
        const vals = chunk.map(() => '(?, ?, ?, ?, ?, ?)').join(',');
        const args = [];
        for (const [rNum, st, secs, nds] of chunk) args.push(a.id, rNum, st, secs, nds, t);
        stmts.push(q(env, `INSERT INTO progress (assignment, R, state, seconds, nodes, updated)
          VALUES ${vals}
          ON CONFLICT(assignment, R) DO UPDATE SET
            state = excluded.state,
            seconds = COALESCE(excluded.seconds, progress.seconds),
            nodes = COALESCE(excluded.nodes, progress.nodes),
            updated = excluded.updated`, ...args));
      }
      await env.DB.batch(stmts);
    }
  } else if (['started', 'done', 'failed'].includes(b.event) && Number.isInteger(R) && R >= 0) {
    const state = b.event === 'started' ? 'running' : b.event;
    await exec(env, `INSERT INTO progress (assignment, R, state, seconds, nodes, updated)
      VALUES (?, ?, ?, ?, ?, ?)
      ON CONFLICT(assignment, R) DO UPDATE SET
        state = excluded.state,
        seconds = COALESCE(excluded.seconds, progress.seconds),
        nodes = COALESCE(excluded.nodes, progress.nodes),
        updated = excluded.updated`,
      a.id, R, state, num(b.seconds), num(b.nodes), t);
  } else if (b.event !== 'finished') {
    return json({ error: 'bad event' }, 400);
  }
  return json({ ok: true });
}

export async function collected(request, env, ctx) {
  const m = /^Bearer (\S+)$/.exec(request.headers.get('Authorization') || '');
  if (!m || !env.COLLECTOR_TOKEN || !(await sameSecret(m[1], env.COLLECTOR_TOKEN))) return json({ error: 'unauthorized' }, 401);
  let b;
  try { b = JSON.parse(await request.text()); } catch { return json({ error: 'bad json' }, 400); }
  if (!b || !ID_RE.test(String(b.assignment))) return json({ error: 'bad assignment' }, 400);
  const a = await one(env, 'SELECT * FROM assignments WHERE id = ?', b.assignment);
  if (!a) return json({ error: 'unknown assignment' }, 404);
  if (Number.isInteger(b.conflicts) && b.conflicts > 0) await noteConflicts(env, a.campaign, b.conflicts, await getSettings(env));
  if (!LIVE.includes(a.state)) return json({ ok: true, ignored: `assignment is ${a.state}` });
  const list = x => (Array.isArray(x) ? x.filter(Number.isInteger) : []);
  const rangesAcc = Array.isArray(b.ranges_accepted)
    ? b.ranges_accepted.filter(r => Array.isArray(r) && r.length === 2 && Number.isInteger(r[0]) && Number.isInteger(r[1]) && r[1] > r[0])
    : [];
  const tasksAcc = Number.isInteger(b.tasks_accepted) && b.tasks_accepted > 0 ? b.tasks_accepted : rangesAcc.reduce((s, [lo, hi]) => s + (hi - lo), 0);
  const outcome = {
    status: b.status,
    reason: String(b.reason || '').slice(0, 300),
    wus_accepted: list(b.wus_accepted),
    wus_unfinished: list(b.wus_unfinished),
    wus_disputed: list(b.wus_disputed),
    ...(tasksAcc > 0 || rangesAcc.length ? { tasks_accepted: tasksAcc, ranges_accepted: rangesAcc } : {}),
  };
  if (b.status === 'accepted') {
    const rawWus = JSON.parse(a.wus || '[]');
    const isRangeAsg = Array.isArray(rawWus) && rawWus.some(x => typeof x === 'string' && x.includes(':'));
    if (isRangeAsg) {
      if (rangesAcc.length) {
        const setKey = `accepted_ranges:${a.campaign}`;
        await casSetting(env, setKey, prevStr => {
          let prev = [];
          try { prev = parseRanges(JSON.parse(prevStr || '[]')); } catch { prev = []; }
          return JSON.stringify(parseRanges([...prev, ...rangesAcc]));
        });
      }
      const extra = [];
      try {
        const forkRow = await one(env, 'SELECT ewma_campaign, ewma_tasks_ch, ewma_mnodes_cs, ewma_cv, ewma_eff, ewma_samples FROM forks WHERE lower(repo) = lower(?)', a.repo);
        if (forkRow) {
          const rawTel = b.telemetry && typeof b.telemetry === 'object' ? b.telemetry : null;
          const tel = rawTel && Number(rawTel.core_s) > 0
            ? {
                tasks: tasksAcc,
                nodes: Number(rawTel.nodes) || Number(a.nodes_done) || 0,
                core_s: Number(rawTel.core_s),
                vm_cv: typeof rawTel.vm_cv === 'number' ? rawTel.vm_cv : null,
                mean_eff: typeof rawTel.mean_eff === 'number' ? rawTel.mean_eff : null,
              }
            : {
                tasks: tasksAcc,
                nodes: Number(a.nodes_done) || 0,
                core_s: (Number(a.cpu_secs) || 0) * 4,
                vm_cv: null,
                mean_eff: null,
              };
          const upd = updateForkVelocity(forkRow, a.campaign, tel);
          if (upd) {
            extra.push(q(env, `UPDATE forks SET ewma_campaign = ?, ewma_tasks_ch = ?, ewma_mnodes_cs = ?, ewma_cv = ?, ewma_eff = ?, ewma_samples = ? WHERE lower(repo) = lower(?)`,
              upd.ewma_campaign, upd.ewma_tasks_ch, upd.ewma_mnodes_cs, upd.ewma_cv, upd.ewma_eff, upd.ewma_samples, a.repo));
          }
        }
      } catch { /* never fail /collected on EWMA update error */ }
      await finish(env, a.id, 'done', outcome, extra);
      await log(env, 'collected', `${a.repo}: ${tasksAcc.toLocaleString()} task(s) recorded across ${rangesAcc.length} range(s)`);
    } else {
      const mine = new Set(rawWus);
      outcome.wus_accepted = outcome.wus_accepted.filter(w => mine.has(w));
      await finish(env, a.id, 'done', outcome,
        outcome.wus_accepted.map(w => q(env, 'INSERT OR IGNORE INTO accepted (campaign, wu) VALUES (?, ?)', a.campaign, w)));
      await log(env, 'collected', `${a.repo}: ${outcome.wus_accepted.length} work unit(s) recorded, ${outcome.wus_unfinished.length} unfinished`);
    }
  } else if (b.status === 'witness') {
    await setSetting(env, 'paused', '1');
    await finish(env, a.id, 'done', outcome);
    const msg = `WITNESS QUARANTINED from ${a.repo} (assignment ${a.id.slice(0, 8)}): ${outcome.reason || 'ok=false reported'}`;
    await log(env, 'witness', msg);
    try { await alert(env, 'witness', msg, true); } catch { /* never fail /collected on alert error */ }
  } else if (b.status === 'error' && b.kind === 'stale') {
    await finish(env, a.id, 'failed', outcome);
    await exec(env, `UPDATE forks SET state = 'needs_sync', suspended_reason = ?, updated = ? WHERE lower(repo) = lower(?) AND state IN ('active', 'paused', 'needs_sync')`,
      'out of date: press "Sync fork" on GitHub', iso(now(env)), a.repo);
    await log(env, 'needs_sync', `${a.repo}: the signed commit is not between min_commit and main (${outcome.reason.slice(0, 120)})`);
  } else if (b.status === 'refused') {
    await finish(env, a.id, 'failed', outcome);
    await exec(env, `UPDATE forks SET state = 'suspended', suspended_reason = ?, updated = ? WHERE lower(repo) = lower(?)`,
      outcome.reason || 'result refused', iso(now(env)), a.repo);
    await log(env, 'refused', `${a.repo}: ${outcome.reason}`);
  } else {
    await finish(env, a.id, 'failed', outcome);
    await log(env, 'error', `${a.repo}: collection failed (${outcome.reason})`);
  }
  try { await drainCollectQueue(env); } catch { /* retried on next unstick/cron */ }
  if (ctx?.waitUntil) ctx.waitUntil(schedule(env, { event: true }));
  return json({ ok: true });
}
