// /admin/api/state and /admin/api/campaigns with live CI, coverage strip & leaderboard (Layer 4).

import { CAMPAIGN_ID_RE, iso, now } from '../lib/util.mjs';
import { coverageBins, parseRanges } from '../lib/intervals.mjs';
import {
  DEFAULT_MAX_PARTS_PER_RUN, DEFAULT_RANGE_BOOTSTRAP_BUDGET, DEFAULT_TARGET_RUN_MIN,
  HARD_MAX_PARTS_PER_RUN, estimateAssignmentWus,
} from '../lib/sizing.mjs';
import { LIVE, campaignUrls, getSettings, rows, setSetting } from '../infra/db.mjs';
import { getJson, gh, installationToken, ownToken } from '../infra/github.mjs';
import { buildLeaderboard } from '../handlers/status.mjs';

export const ADMIN_STATE_CACHE_MS = 30 * 1000;

const CI_WORKFLOWS = new Map([
  ['vol-build.yml', 'vol-build'],
  ['vol-campaign.yml', 'vol-campaign'],
  ['vol-collect.yml', 'vol-collect'],
  ['vol-audit.yml', 'vol-audit'],
]);

function matchCiWorkflow(path) {
  const base = String(path || '').split('@')[0].split('/').pop();
  return CI_WORKFLOWS.get(base) || null;
}

export async function fetchCiRuns(env) {
  try {
    const tok = await ownToken(env);
    const r = await gh('GET', `/repos/${env.REPO}/actions/runs?per_page=15`, tok);
    if (r.status !== 200 || !Array.isArray(r.data?.workflow_runs)) return [];
    const matched = [];
    for (const run of r.data.workflow_runs) {
      const wf = matchCiWorkflow(run.path);
      if (!wf) continue;
      matched.push({
        id: run.id,
        workflow: wf,
        title: run.display_title || run.name || wf,
        status: run.status || 'queued',
        conclusion: run.conclusion || null,
        created_at: run.created_at || null,
        updated_at: run.updated_at || null,
        html_url: run.html_url || `https://github.com/${env.REPO}/actions/runs/${run.id}`,
        job_name: null,
        current_step: null,
        step_num: null,
        step_total: null,
      });
      if (matched.length >= 10) break;
    }
    let inspected = 0;
    for (const item of matched) {
      if (item.status === 'completed' || inspected >= 3) continue;
      inspected++;
      try {
        const jr = await gh('GET', `/repos/${env.REPO}/actions/runs/${item.id}/jobs?per_page=10`, tok);
        if (jr.status === 200 && Array.isArray(jr.data?.jobs) && jr.data.jobs.length) {
          const job = jr.data.jobs.find(j => j.status === 'in_progress') || jr.data.jobs[0];
          item.job_name = job.name || null;
          const steps = Array.isArray(job.steps) ? job.steps : [];
          item.step_total = steps.length || null;
          const cur = steps.find(s => s.status === 'in_progress');
          if (cur) {
            item.current_step = cur.name || 'Running…';
            item.step_num = cur.number || (steps.indexOf(cur) + 1);
          } else {
            const done = [...steps].reverse().find(s => s.status === 'completed');
            if (done) {
              item.current_step = done.name || 'Finishing…';
              item.step_num = done.number || (steps.indexOf(done) + 1);
            } else {
              item.current_step = 'Queued…';
              item.step_num = 0;
            }
          }
        } else {
          item.current_step = 'Queued…';
        }
      } catch {
        item.current_step = 'Queued…';
      }
    }
    return matched;
  } catch {
    return [];
  }
}

export async function state(env) {
  const set = await getSettings(env);
  const t = now(env);
  const dayAgo = iso(t - 24 * 3600 * 1000);
  const weekAgo = iso(t - 7 * 24 * 3600 * 1000);
  const rawForks = await rows(env, `SELECT installation_id, repo, state, suspended_reason, budget_runs_per_day, updated
      FROM forks WHERE state != 'removed' ORDER BY repo`);
  const recentAsg = await rows(env, `SELECT id, repo, campaign, wus, state, created, deadline, run_id, outcome, finished,
      COALESCE(vms_done, 0) AS vms_done, COALESCE(tasks_done, 0) AS tasks_done,
      COALESCE(nodes_done, 0) AS nodes_done, COALESCE(cpu_secs, 0) AS cpu_secs
      FROM assignments ORDER BY created DESC LIMIT 100`);
  const assignments = recentAsg.slice(0, 40);
  const statsByRepo = new Map();
  let wus24h = 0;
  for (const a of recentAsg) {
    if (a.state === 'done' && a.finished && a.finished > dayAgo) {
      try { wus24h += JSON.parse(a.wus || '[]').length; } catch {}
    }
    const key = String(a.repo || '');
    let st = statsByRepo.get(key);
    if (!st) {
      st = { runs_today: 0, done7: 0, failed7: 0, expired7: 0, minSum: 0, minCnt: 0, finishedStates: [] };
      statsByRepo.set(key, st);
    }
    if (a.created && a.created > dayAgo) st.runs_today++;
    if (a.created && a.created > weekAgo) {
      if (a.state === 'done') {
        st.done7++;
        const dt = (Date.parse(a.finished || '') - Date.parse(a.created || '')) / 60000;
        if (Number.isFinite(dt) && dt >= 0) { st.minSum += dt; st.minCnt++; }
      } else if (a.state === 'failed') st.failed7++;
      else if (a.state === 'expired') st.expired7++;
    }
    if (a.state === 'done' || a.state === 'failed' || a.state === 'expired') {
      st.finishedStates.push({ state: a.state, finished: a.finished || a.created || '' });
    }
  }
  const forks = rawForks.map(f => {
    const st = statsByRepo.get(String(f.repo || '')) || { runs_today: 0, done7: 0, failed7: 0, expired7: 0, minSum: 0, minCnt: 0, finishedStates: [] };
    st.finishedStates.sort((x, y) => String(y.finished).localeCompare(String(x.finished)));
    const last3 = st.finishedStates.slice(0, 3);
    const recent_bad = last3.filter(x => x.state === 'failed' || x.state === 'expired').length;
    const last_state = last3.length ? last3[0].state : null;
    return {
      ...f,
      runs_today: st.runs_today,
      done7: st.done7,
      failed7: st.failed7,
      expired7: st.expired7,
      minutes7: st.minCnt ? st.minSum / st.minCnt : null,
      recent_bad,
      last_state,
    };
  });
  const events = await rows(env, 'SELECT t, kind, detail FROM events ORDER BY rowid DESC LIMIT 50');
  const liveAssignments = assignments.filter(a => LIVE.includes(a.state));
  let pace = null;
  let sizing = null;
  let activeCamp = null;
  let coverage = null;
  let leaderboard = [];
  const targetMin = set.target_run_minutes === undefined || set.target_run_minutes === '' ? DEFAULT_TARGET_RUN_MIN : Number(set.target_run_minutes);
  const maxParts = Number(set.max_parts_per_run) >= 1 ? Math.min(Math.floor(Number(set.max_parts_per_run)), HARD_MAX_PARTS_PER_RUN) : DEFAULT_MAX_PARTS_PER_RUN;
  try {
    const urls = campaignUrls(env, set);
    const [camp, st] = await Promise.all([getJson(urls.campaignUrl, env), getJson(urls.statusUrl, env)]);
    activeCamp = camp || null;
    const isRange = camp && camp.mode === 'range' && Number(camp.total_tasks) >= 1;
    const totalUnits = isRange ? Number(camp.total_tasks) : (st.n_wus || 0);
    // range_quorum: done means confirmed by two owners
      const doneUnits = isRange ? Number(st.range_quorum === 2 ? st.done || 0 : st.covered_tasks || st.accepted || 0) : (st.accepted || 0);
    const left = Math.max(0, totalUnits - doneUnits);
    const openCount = isRange ? (st.remaining || []).reduce((s, [a, b]) => s + (b - a), 0) : (st.need0 || []).length;
    pace = {
      n_wus: totalUnits, accepted: doneUnits, open: openCount,
      mode: isRange ? 'range' : 'wu', credit: st.credit || {},
      wus_per_day: wus24h, eta_hours: wus24h ? Math.round((left / wus24h) * 240) / 10 : null,
    };
    leaderboard = buildLeaderboard(st, liveAssignments);
    if (isRange) {
      const liveIvs = [];
      for (const a of liveAssignments.filter(x => x.campaign === camp.id)) {
        try { liveIvs.push(...parseRanges(JSON.parse(a.wus || '[]'))); } catch { /* ignore */ }
      }
      const remIvs = parseRanges(st.remaining || []);
      coverage = {
        total_tasks: totalUnits,
        open_intervals: remIvs.length,
        bins: coverageBins(totalUnits, remIvs, liveIvs, 100),
      };
      const activeForks = forks.filter(f => ['active', 'needs_sync', 'owner_paused'].includes(f.state)).length;
      sizing = {
        mode: 'range',
        active_forks: activeForks,
        open_wus: openCount,
        open_intervals: remIvs.length,
        total_tasks: totalUnits,
        covered_tasks: doneUnits,
        slice_cap: DEFAULT_RANGE_BOOTSTRAP_BUDGET,
        per_fork_tasks: activeForks > 0 ? Math.ceil(openCount / activeForks) : openCount,
        target_run_minutes: targetMin,
      };
    } else if (camp && camp.id) {
      const fallbackWus = Number(set.assignment_wus) >= 1 ? Number(set.assignment_wus) : (camp.runner?.assignment_wus || 8);
      const activeForks = forks.filter(f => ['active', 'needs_sync', 'owner_paused'].includes(f.state)).length;
      const est = await estimateAssignmentWus(env, camp.id, camp.wu_size, fallbackWus, targetMin, openCount, activeForks, targetMin === 0 ? HARD_MAX_PARTS_PER_RUN : maxParts);
      const wuSize = Math.max(1, Number(camp.wu_size) || 1);
      sizing = {
        target_run_minutes: targetMin,
        max_parts: est.maxParts ?? maxParts,
        active_forks: activeForks,
        open_wus: openCount,
        mode: est.mode,
        med_sec: est.medSec === null ? null : Math.round(est.medSec * 10) / 10,
        sample_count: est.sampleCount,
        computed_wus: est.wus,
        computed_parts: est.wus * wuSize,
      };
    }
  } catch { /* shown as unknown */ }

  const liveIds = liveAssignments.map(a => a.id);
  const live_progress = {};
  if (liveIds.length) {
    const campWuSize = Number(activeCamp?.wu_size) >= 1 ? Number(activeCamp.wu_size) : 0;
    const campM = Number(activeCamp?.M) >= 1 ? Number(activeCamp.M) : 0;
    const placeholders = liveIds.map(() => '?').join(',');
    const progMap = new Map();
    for (const row of await rows(env, `SELECT assignment, COUNT(*) AS total_parts,
        SUM(CASE WHEN state = 'done' THEN 1 ELSE 0 END) AS done_parts
        FROM progress WHERE assignment IN (${placeholders}) GROUP BY assignment`, ...liveIds)) {
      progMap.set(row.assignment, { total_parts: Number(row.total_parts) || 0, done_parts: Number(row.done_parts) || 0 });
    }
    for (const a of liveAssignments) {
      const pRow = progMap.get(a.id) || { total_parts: 0, done_parts: 0 };
      let total = pRow.total_parts;
      if (campWuSize > 0 && a.campaign === activeCamp?.id) {
        try {
          const wusArr = JSON.parse(a.wus || '[]');
          total = wusArr.reduce((acc, w) => acc + (campM > 0 ? Math.max(0, Math.min(campM, (w + 1) * campWuSize) - w * campWuSize) : campWuSize), 0);
        } catch { /* keep pRow.total_parts */ }
      }
      live_progress[a.id] = {
        total_parts: Math.max(total, pRow.done_parts),
        done_parts: pRow.done_parts,
        vms_done: Number(a.vms_done) || 0,
        tasks_done: Number(a.tasks_done) || 0,
        nodes_done: Number(a.nodes_done) || 0,
        cpu_secs: Number(a.cpu_secs) || 0,
      };
    }
    const forkIdMap = new Map(forks.map(f => [String(f.repo).toLowerCase(), f.installation_id]));
    for (const a of liveAssignments.filter(x => x.state === 'running' && x.run_id).slice(0, 10)) {
      const iid = forkIdMap.get(String(a.repo).toLowerCase());
      if (!iid) continue;
      try {
        const jr = await gh('GET', `/repos/${a.repo}/actions/runs/${a.run_id}/jobs?per_page=30`, await installationToken(env, iid));
        if (jr.status === 200 && Array.isArray(jr.data?.jobs)) {
          const jobs = { queued: 0, in_progress: 0, completed: 0 };
          for (const j of jr.data.jobs) {
            if (j.status in jobs) jobs[j.status]++;
          }
          live_progress[a.id].jobs = jobs;
        }
      } catch { /* non-fatal */ }
    }
  }

  const ci_runs = await fetchCiRuns(env);
  let pending_ci = null;
  if (set.pending_ci) {
    try {
      const pc = JSON.parse(set.pending_ci);
      const pcAt = Date.parse(pc.at || '');
      const expired = !Number.isFinite(pcAt) || t - pcAt > 3 * 60 * 1000;
      const seen = ci_runs.some(r => r.workflow === pc.workflow && r.created_at && Date.parse(r.created_at) >= pcAt - 10 * 1000);
      if (expired || seen) await setSetting(env, 'pending_ci', '');
      else pending_ci = pc;
    } catch {
      await setSetting(env, 'pending_ci', '');
    }
  }
  return {
    settings: set, forks, assignments, live_progress, coverage, leaderboard,
    ci_runs, pending_ci, events, pace, sizing, alerts: !!env.ALERT_WEBHOOK,
    urls: campaignUrls(env, set), repo: env.REPO,
  };
}

export async function campaigns(env) {
  const tok = await ownToken(env);
  const r = await gh('GET', `/repos/${env.REPO}/contents/research/exact/volunteer/campaigns?ref=vol/ledger`, tok);
  if (r.status !== 200 || !Array.isArray(r.data)) return { error: `GitHub answered ${r.status}` };
  const out = [];
  for (const d of r.data.filter(x => x.type === 'dir' && CAMPAIGN_ID_RE.test(x.name))) {
    const urls = campaignUrls(env, { campaign: d.name });
    try {
      const c = await getJson(urls.campaignUrl, env);
      out.push({ id: d.name, N: c.N, P: c.P, M: c.M, mode: c.mode || 'wu', open: c.open, runner: !!c.runner });
    } catch {
      out.push({ id: d.name, error: 'campaign.json cannot be read' });
    }
  }
  return { campaigns: out };
}
