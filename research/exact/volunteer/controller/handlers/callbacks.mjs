// POST /progress, POST /claim (OIDC from fork VMs), and POST /collected (bearer token from vol-collect) (Layer 3).

import { CAMPAIGN_ID_RE, ID_RE, iso, json, now, sameSecret } from '../lib/util.mjs';
import { parseRanges, rangeLen, subtractRanges } from '../lib/intervals.mjs';
import { VMS_PER_RUN, claimSize, planBlock, readRow, sliceOrdered, tokens, vmRate, waitingElsewhere } from '../lib/alloc.mjs';
import { updateForkVelocity } from '../lib/velocity.mjs';
import { ACTIVE, CLAIMABLE, CLAIMABLE_SQL, LIVE, alert, casSetting, exec, finish, getSettings, log, noteAuditMismatches, one, batch, q, setSetting } from '../infra/db.mjs';
import { WORKFLOW_PATH } from '../infra/github.mjs';
import { verifyOidc } from '../infra/auth.mjs';
import { freeNow, moveStatements, snapshot } from './pool.mjs';
import { minClaimSecs } from '../lib/quota.mjs';
import { continuePass, drainCollectQueue, retryCollect, schedule } from './scheduler.mjs';

const MAX_REQUESTS_PER_ASSIGNMENT = 5000;
const CLAIM_TRIES = 12;
const CORES_PER_VM = 4;
const WAIT_S = 30;
const WAIT_FOR_START_MS = 10 * 60 * 1000;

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
  const runId = /^\d{1,20}$/.test(String(claims.run_id || '')) ? Number(claims.run_id) : null;
  return { a, b, runId };
}

const NONCE_RE = /^[0-9a-f]{16,32}$/;
const pause = (env, ms) => new Promise(r => setTimeout(r, env.CLOCK ? 0 : ms));
const secs3 = x => (typeof x === 'number' && Number.isFinite(x) && x >= 0 ? Math.min(1e9, Math.round(x * 1000) / 1000) : 0);

/** Tasks per VM-second from finished runs of this campaign, or null. */
async function priorRate(env, campaign) {
  const r = await one(env, 'SELECT AVG(ewma_tasks_ch) AS x FROM forks WHERE ewma_campaign = ? AND ewma_tasks_ch > 0', campaign);
  return r?.x > 0 ? (r.x * CORES_PER_VM) / 3600 : null;
}

/**
 * POST /claim: the next tasks for one claimer of a run.
 *
 *   {assignment, lane, nonce, vm, lanes, left, undone, stop, vm_done, done_tasks, done_nodes, done_secs}
 *
 * lane    number of the claimer in the run; nonce: new for each request, the same when it is sent again.  The answer
 *         to its last request is kept (table jobs), so an answer that got lost is given again.
 * vm      true: the claimer is a VM; otherwise it is one of the `lanes` cores of a VM (an older vol-run.yml)
 * left    seconds until the claimer stops
 * undone  tasks it was given and will not run.  They wait again and may go to any run.
 * stop    it takes nothing more; vm_done: the VM has ended
 *
 * Answer: {ok, ranges, tasks, remaining, done, limit, wait}.  limit: seconds after which the lane should come back
 * even if tasks are left.  wait: nothing now, ask again in so many seconds.  An older vol-run.yml sends {assignment,
 * want} instead and needs only ranges and done.
 *
 * 503 with unchanged: true means that the database refused before anything was changed: the claimer still holds what it
 * would have given back, and may go on with it.
 */
export async function claim(request, env, ctx) {
  const step = { wrote: false };
  try { return await claimOnce(request, env, ctx, step); }
  catch (e) {
    console.error('claim:', e && e.message);
    const refused = /D1_ERROR|limit|quota|exceeded/i.test(String(e?.message));      // a refused batch changes nothing
    if (step.wrote && !refused) throw e;
    return json({ error: 'try again later', unchanged: true }, 503, { 'Retry-After': '300' });
  }
}

async function claimOnce(request, env, ctx, step) {
  const auth = await verifyVmRequest(request, env, CLAIMABLE);
  if (auth.err) return auth.err;
  const { a, b, runId } = auth;
  if (!readRow(a).total) return json({ error: 'not a range assignment' }, 400);
  const nonce = Number.isInteger(b.lane) && b.lane >= 0 && b.lane < 1024 && NONCE_RE.test(String(b.nonce)) ? b.nonce : null;
  const lane = nonce ? b.lane : -1;
  const perVm = nonce && b.vm !== true ? Math.min(64, Math.max(1, int0(b.lanes))) : 1;
  const left = nonce && Number.isFinite(b.left) ? Math.max(1, b.left) : Infinity;
  const report = [int0(b.done_tasks), int0(b.done_nodes), secs3(b.done_secs)];
  const COUNT = `${b.vm_done === true ? 'vms_done = COALESCE(vms_done, 0) + 1, ' : ''}tasks_done = COALESCE(tasks_done, 0) + ?, nodes_done = COALESCE(nodes_done, 0) + ?,
        cpu_secs = COALESCE(cpu_secs, 0) + ?, requests = requests + 1`;

  // D1 bills a row for every index that has a column of the SET list, changed or not.  A column with an index (state,
  // run_id) is therefore set only when it changes: with both of them in it a claim cost 7 written rows instead of 2.
  if (runId && !a.run_id) await exec(env, 'UPDATE assignments SET run_id = ? WHERE id = ? AND run_id IS NULL', runId, a.id);

  for (let attempt = 0; attempt < CLAIM_TRIES; attempt++) {
    if (attempt) await pause(env, 20 + Math.random() * 60 * Math.min(attempt, 5));
    const snap = await snapshot(env, a.campaign, a.id, lane);
    const me = snap.live.find(r => r.id === a.id);
    if (!me || !CLAIMABLE.includes(me.state)) return json({ error: 'assignment is not live' }, 409);
    if ((Number(me.requests) || 0) >= MAX_REQUESTS_PER_ASSIGNMENT) return json({ error: 'rate limit' }, 429);
    if (snap.passNoted && !attempt) await continuePass(env, ctx, true);
    let last = null;
    try { last = nonce && snap.lane ? JSON.parse(snap.lane) : null; } catch { last = null; }
    if (last?.nonce === nonce && nonce) return json(last.answer);

    // what it gives back: only tasks that are out to it
    const out = parseRanges(last?.out || last?.answer?.ranges || []);
    let undone = nonce && Array.isArray(b.undone) ? parseRanges(b.undone.slice(0, 256)) : [];
    if (undone.length && (subtractRanges(undone, out).length || subtractRanges(undone, me.given).length)) undone = [];
    let ivs = me.ivs, cursor = me.cursor;
    if (undone.length) {
      const given = subtractRanges(me.given, undone);
      cursor = rangeLen(given);
      ivs = [...given, ...undone, ...sliceOrdered(me.ivs, me.cursor, me.total)];
    }
    const own = me.total - cursor;

    const runs = Math.max(1, snap.live.filter(r => ACTIVE.includes(r.state)).length);
    const claimers = runs * VMS_PER_RUN * perVm;
    const waiting = own + waitingElsewhere(snap.live, a.id) + snap.pool;
    const speed = vmRate([me]) || vmRate(snap.live) || await priorRate(env, a.campaign);
    const size = claimSize({
      waiting, claimers, rate: speed ? speed / perVm : null, left, minSecs: minClaimSecs(snap.usage, claimers, now(env)),
    });
    const stillOut = answer => tokens(parseRanges([...subtractRanges(out, undone), ...answer.ranges]));
    const want = nonce ? size.n : int0(b.want) > 0 ? Math.min(int0(b.want), size.n) : size.n;

    // the usual case, one statement: many lanes do this at the same time without disturbing each other
    if (own > 0 && !undone.length && !b.stop) {
      const n = Math.min(want, own);
      step.wrote = true;
      const r = await one(env, `UPDATE assignments SET claim_cursor = COALESCE(claim_cursor, 0) + ?,
          ${me.state === 'dispatched' ? "state = 'running', " : ''}${COUNT}
        WHERE id = ? AND state IN (${CLAIMABLE_SQL}) AND wus = ? AND COALESCE(claim_cursor, 0) + ? <= ? AND requests < ?
        RETURNING claim_cursor`, n, ...report, a.id, me.wus, n, me.total, MAX_REQUESTS_PER_ASSIGNMENT);
      if (!r) continue;
      const answer = {
        ok: true, ranges: tokens(sliceOrdered(me.ivs, r.claim_cursor - n, r.claim_cursor)), tasks: n,
        remaining: me.total - r.claim_cursor, done: false, limit: size.limit,
      };
      if (nonce) {
        await exec(env, `INSERT INTO jobs (assignment, job_id, status) VALUES (?, ?, ?)
          ON CONFLICT(assignment, job_id) DO UPDATE SET status = excluded.status`, a.id, lane, JSON.stringify({ nonce, answer, out: stillOut(answer) }));
      }
      return json(answer);
    }

    // the run's own tasks are used up, or the lane gives tasks back: everything changes in one batch or not at all
    let move = { stmts: [], when: ['1 = 1'] };
    let wait = 0;
    if (!own && !b.stop) {
      const free = snap.paused ? [] : await freeNow(env, a.campaign, snap);
      const block = Math.max(want, Math.ceil(((free ? rangeLen(free) : 0)) / (2 * runs)));
      const plan = planBlock({ free: free || [], live: snap.live, selfId: a.id, want: block });
      if (plan) {
        ivs = [...ivs, ...plan.taken];
        move = moveStatements(env, a.campaign, snap, plan.victim, plan.victim ? (free ? 0 : null) : rangeLen(free) - rangeLen(plan.taken));
      } else if (free === null || snap.live.some(r => r.id !== a.id && ACTIVE.includes(r.state) && !r.cursor
          && now(env) - Date.parse(r.created) < WAIT_FOR_START_MS)) {
        wait = WAIT_S;    // the ledger cannot be read, or a run that is starting still holds its whole slice
      }
    }
    const n = b.stop ? 0 : Math.min(want, rangeLen(ivs) - cursor);
    const next = cursor + n;
    const done = !n && !wait;
    const answer = {
      ok: true, ranges: tokens(sliceOrdered(ivs, cursor, next)), tasks: n, remaining: rangeLen(ivs) - next, done,
      ...(n ? { limit: size.limit } : {}), ...(wait ? { wait } : {}),
    };
    // given tasks are kept sorted and merged, so the list stays short
    const wus = JSON.stringify(tokens([...parseRanges(sliceOrdered(ivs, 0, next)), ...sliceOrdered(ivs, next, rangeLen(ivs))]));
    const state = done && ACTIVE.includes(me.state) ? 'draining' : me.state === 'dispatched' ? 'running' : me.state;
    // The lane's record is written first and names this request, so the row changes for no other request.  (Two lanes
    // can plan the very same change; a condition on the changed row itself would let both of them believe they made it.)
    let when = move.when;
    const record = JSON.stringify({ nonce, answer, out: stillOut(answer) });
    const stmts = [...move.stmts];
    if (nonce) {
      stmts.push(q(env, `INSERT INTO jobs (assignment, job_id, status) SELECT ?, ?, ?
        WHERE COALESCE((SELECT status FROM jobs WHERE assignment = ? AND job_id = ?), '') = ?
          AND EXISTS (SELECT 1 FROM assignments WHERE id = ? AND state = ? AND wus = ? AND COALESCE(claim_cursor, 0) = ? AND requests < ?)
          AND ${move.when[0]}
        ON CONFLICT(assignment, job_id) DO UPDATE SET status = excluded.status`,
        a.id, lane, record, a.id, lane, snap.lane ?? '',
        a.id, me.state, me.wus, me.cursor, MAX_REQUESTS_PER_ASSIGNMENT, ...move.when.slice(1)));
      when = ['EXISTS (SELECT 1 FROM jobs WHERE assignment = ? AND job_id = ? AND status = ?)', a.id, lane, record];
    }
    stmts.push(q(env, `UPDATE assignments SET wus = ?, claim_cursor = ?, ${state === me.state ? '' : `state = '${state}', `}${COUNT}
      WHERE id = ? AND state = ? AND wus = ? AND COALESCE(claim_cursor, 0) = ? AND requests < ? AND ${when[0]}`,
      wus, next, ...report, a.id, me.state, me.wus, me.cursor, MAX_REQUESTS_PER_ASSIGNMENT, ...when.slice(1)));
    step.wrote = true;
    const res = await batch(env, stmts);
    if (!res[res.length - 1].meta.changes) continue;
    // every lane finds nothing now, so the fork can get its next run while the last tasks end
    if (state === 'draining' && me.state !== 'draining' && ctx?.waitUntil) ctx.waitUntil(schedule(env, { event: true }));
    return json(answer);
  }
  return json({ error: 'contended, retry' }, 503, { 'Retry-After': '1' });
}

export async function progress(request, env, ctx) {
  const auth = await verifyVmRequest(request, env, LIVE);
  if (auth.err) return auth.err;
  const { a, b, runId } = auth;
  const used = await exec(env, `UPDATE assignments SET requests = requests + 1${runId && !a.run_id ? `, run_id = ${runId}` : ''} WHERE id = ? AND requests < ?`, a.id, MAX_REQUESTS_PER_ASSIGNMENT);
  if (!used.meta?.changes) return json({ error: 'rate limit' }, 429);

  const t = iso(now(env));
  const R = b.R;
  if (b.event === 'built') {
    await exec(env, `UPDATE assignments SET state = 'running' WHERE id = ? AND state = 'dispatched'`, a.id);
    await continuePass(env, ctx);
    return json({ ok: true, claim_v1: true });
  } else if (b.event === 'vm_done') {
    await exec(env, `UPDATE assignments SET
        vms_done = COALESCE(vms_done, 0) + 1,
        tasks_done = COALESCE(tasks_done, 0) + ?,
        nodes_done = COALESCE(nodes_done, 0) + ?,
        cpu_secs = COALESCE(cpu_secs, 0) + ?
      WHERE id = ? AND state IN (${CLAIMABLE_SQL})`,
      int0(b.tasks), int0(b.nodes), secs3(b.secs), a.id);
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
      await batch(env, stmts);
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
  if (b?.audit) {     // from vol-audit.yml: a chunk that was run again gave another answer
    if (!CAMPAIGN_ID_RE.test(String(b.audit.campaign))) return json({ error: 'bad campaign' }, 400);
    return json({ ok: true, paused: await noteAuditMismatches(env, b.audit.campaign, b.audit.mismatches, await getSettings(env)) });
  }
  if (!b || !ID_RE.test(String(b.assignment))) return json({ error: 'bad assignment' }, 400);
  const a = await one(env, 'SELECT * FROM assignments WHERE id = ?', b.assignment);
  if (!a) return json({ error: 'unknown assignment' }, 404);
  const list = x => (Array.isArray(x) ? x.filter(Number.isInteger) : []);
  const rangesAcc = Array.isArray(b.ranges_accepted)
    ? b.ranges_accepted.filter(r => Array.isArray(r) && r.length === 2 && Number.isInteger(r[0]) && Number.isInteger(r[1]) && r[1] > r[0])
    : [];
  if (b.status === 'accepted' && rangesAcc.length) {
    // first of all, so that no pass sees these tasks as neither held nor done; also for a run given up meanwhile
    await casSetting(env, `accepted_ranges:${a.campaign}`, prevStr => {
      let prev = [];
      try { prev = parseRanges(JSON.parse(prevStr || '[]')); } catch { prev = []; }
      return JSON.stringify(parseRanges([...prev, ...rangesAcc]));
    });
  }
  if (!LIVE.includes(a.state)) return json({ ok: true, ignored: `assignment is ${a.state}` });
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
  } else if (b.status === 'error' && await retryCollect(env, a)) {
    // our own failure: the signed result is still there, and it is hours of work
    await log(env, 'run', `${a.repo}: collection failed (${outcome.reason}); it is tried again`);
  } else {
    await finish(env, a.id, 'failed', outcome);
    await log(env, 'error', `${a.repo}: collection failed (${outcome.reason})`);
  }
  try { await drainCollectQueue(env); } catch { /* retried on next unstick/cron */ }
  if (ctx?.waitUntil) ctx.waitUntil(schedule(env, { event: true }));
  return json({ ok: true });
}
