// Public GET /status, /badge/<owner>.svg, leaderboard, and campaign metadata caching (Layer 3).

import { CORS, iso, now } from '../lib/util.mjs';
import { DEFAULT_INTERVAL_MIN, LIVE, LIVE_SQL, campaignUrls, getSettings, one, rows } from '../infra/db.mjs';
import { getJson } from '../infra/github.mjs';
import { pressure, usageOf } from '../lib/quota.mjs';

export const STATUS_CACHE_S = 60;
export const FINISHED_SHOWN = 20;

let statusMemo = null;
let infoMemo = null;
let creditMemo = null;

export function resetStatusCaches() {
  statusMemo = null;
  infoMemo = null;
  creditMemo = null;
}

export function needOf(f) {
  if (f.state === 'needs_sync') return /own commits/.test(f.suspended_reason || '') ? 'own' : 'sync';
  if (f.state === 'owner_paused') return 'resume';
  if (f.state === 'paused' && /actions/i.test(f.suspended_reason || '')) return 'actions';
  return null;
}

export function buildLeaderboard(st, liveRows = []) {
  if (!st || typeof st !== 'object') return [];
  const credit = st.credit || {};
  const nodes = st.nodes || {};
  const elapsed = st.elapsed_s || {};
  const total = Number(st.total_tasks || st.n_wus) || 0;
  const liveByOwner = new Map();
  for (const a of liveRows) {
    const owner = String(a.repo || '').split('/')[0].toLowerCase();
    if (!owner) continue;
    const prev = liveByOwner.get(owner) || { vms_done: 0, tasks_done: 0, nodes_done: 0, cpu_secs: 0 };
    prev.vms_done += Number(a.vms_done) || 0;
    prev.tasks_done += Number(a.tasks_done) || 0;
    prev.nodes_done += Number(a.nodes_done) || 0;
    prev.cpu_secs += Number(a.cpu_secs) || 0;
    liveByOwner.set(owner, prev);
  }
  const owners = new Set([...Object.keys(credit), ...Object.keys(nodes), ...liveByOwner.keys()]);
  return [...owners].map(owner => {
    const k = owner.toLowerCase();
    const cVal = Number(credit[k] ?? credit[owner]) || 0;
    const nVal = Number(nodes[k] ?? nodes[owner]) || 0;
    const eVal = Number(elapsed[k] ?? elapsed[owner]) || 0;
    const live = liveByOwner.get(k) || { vms_done: 0, tasks_done: 0, nodes_done: 0, cpu_secs: 0 };
    return {
      owner: k,
      tasks: cVal,
      pct: total > 0 ? Math.round((cVal / total) * 10000) / 100 : 0,
      nodes: nVal,
      elapsed_s: Math.round(eVal * 10) / 10,
      mnodes_per_sec: eVal > 0 ? Math.round((nVal / eVal / 1e6) * 100) / 100 : 0,
      live,
    };
  }).sort((a, b) => b.tasks - a.tasks || b.nodes - a.nodes || a.owner.localeCompare(b.owner));
}

export async function pace(env, totals) {
  const since = iso(now(env) - 24 * 3600 * 1000);
  const r = totals?.mode === 'range'
    ? await one(env, `SELECT COALESCE(SUM(COALESCE(CAST(json_extract(outcome, '$.tasks_accepted') AS INTEGER), tasks_done, 0)), 0) AS n FROM assignments WHERE state = 'done' AND finished > ?`, since)
    : await one(env, `SELECT COALESCE(SUM(json_array_length(wus)), 0) AS n FROM assignments WHERE state = 'done' AND finished > ?`, since);
  const perDay = r?.n || 0;
  const left = totals && Number.isFinite(totals.n_wus) ? Math.max(0, totals.n_wus - (totals.accepted || 0)) : null;
  return { wus_per_day: perDay, eta_hours: perDay && left !== null ? Math.round((left / perDay) * 24 * 10) / 10 : null };
}

export async function campaignInfo(env, set) {
  const url = campaignUrls(env, set).campaignUrl;
  const t = now(env);
  const ttl = infoMemo && infoMemo.info !== null ? 600 * 1000 : 15 * 1000;
  if (infoMemo && infoMemo.url === url && t - infoMemo.t < ttl) return infoMemo.info;
  let info = null;
  try {
    const c = await getJson(url, env);
    info = {
      id: c.id, N: c.N, P: c.P, M: c.M, wu_size: c.wu_size,
      mode: c.mode || 'wu', total_tasks: c.total_tasks || null,
      targets: (c.targets || []).filter(x => c.N < x.L).map(x => ({ name: x.name, L: x.L })),
    };
  } catch { info = null; }
  infoMemo = { t, url, info };
  return info;
}

export async function status(env) {
  const forks = await rows(env, `SELECT owner, repo, state, suspended_reason FROM forks WHERE state != 'removed' ORDER BY owner`);
  const as = await rows(env, `SELECT id, campaign, repo, wus, state, created, deadline, run_id, finished,
                                     COALESCE(vms_done, 0) AS vms_done, COALESCE(tasks_done, 0) AS tasks_done,
                                     COALESCE(nodes_done, 0) AS nodes_done, COALESCE(cpu_secs, 0) AS cpu_secs
                              FROM assignments
                              WHERE state IN (${LIVE_SQL})
                                 OR id IN (SELECT id FROM assignments WHERE state NOT IN (${LIVE_SQL}) ORDER BY created DESC LIMIT ?)
                              ORDER BY created DESC`, FINISHED_SHOWN);
  const liveRows = as.filter(a => LIVE.includes(a.state));
  const liveIds = liveRows.map(a => a.id);
  const liveIdsJson = JSON.stringify(liveIds);
  const partRows = liveIds.length
    ? await rows(env, `SELECT assignment, R, state, seconds, nodes, updated FROM progress
                       WHERE assignment IN (SELECT value FROM json_each(?)) ORDER BY R`, liveIdsJson)
    : [];
  const jobRows = liveIds.length
    ? await rows(env, `SELECT assignment, status, COUNT(*) AS n FROM jobs
                       WHERE assignment IN (SELECT value FROM json_each(?))
                         AND status IN ('queued', 'in_progress', 'completed') GROUP BY assignment, status`, liveIdsJson)
    : [];
  const partsOfId = new Map(), jobsOfId = new Map();
  for (const p of partRows) {
    if (!partsOfId.has(p.assignment)) partsOfId.set(p.assignment, {});
    partsOfId.get(p.assignment)[p.R] = { state: p.state, seconds: p.seconds, nodes: p.nodes, since: p.updated };
  }
  for (const j of jobRows) {
    if (!jobsOfId.has(j.assignment)) jobsOfId.set(j.assignment, { queued: 0, in_progress: 0, completed: 0 });
    jobsOfId.get(j.assignment)[j.status] = j.n;
  }
  const out = as.map(a => ({
    id: a.id, owner: a.repo.split('/')[0], repo: a.repo, campaign: a.campaign, run_id: a.run_id || null,
    wus: JSON.parse(a.wus), state: a.state, created: a.created, deadline: a.deadline, finished: a.finished || null,
    vms_done: a.vms_done, tasks_done: a.tasks_done, nodes_done: a.nodes_done, cpu_secs: a.cpu_secs,
    parts: partsOfId.get(a.id) || {}, jobs: jobsOfId.get(a.id) || { queued: 0, in_progress: 0, completed: 0 },
  }));
  const events = await rows(env, 'SELECT t, kind, detail FROM events ORDER BY rowid DESC LIMIT 40');
  let campaign = null, progressTotals = null, leaderboard = [];
  const set = await getSettings(env);
  try {
    const s = await getJson(campaignUrls(env, set).statusUrl, env);
    campaign = s.campaign || null;
    progressTotals = { n_wus: s.n_wus, accepted: s.accepted, mode: s.mode || 'wu', total_tasks: s.total_tasks || null };
    leaderboard = buildLeaderboard(s, liveRows);
  } catch { /* the page shows progress from its own copy of status.json */ }
  const info = await campaignInfo(env, set);
  const live = out.filter(a => LIVE.includes(a.state));
  const liveCamps = new Set(live.map(a => a.campaign).filter(Boolean));
  const queueIds = String(set.queue || '').split(',').map(x => x.trim()).filter(Boolean);
  const activeIdx = queueIds.indexOf(campaign);
  const queue = queueIds.map((id, idx) => {
    let state = 'queued';
    if (id === campaign) state = 'active';
    else if (liveCamps.has(id)) state = 'running';
    else if ((activeIdx > -1 && idx < activeIdx) || set[`done_alerted:${id}`]) state = 'done';
    return { id, state };
  });
  const count = st => out.reduce((n, a) => n + Object.values(a.parts).filter(p => p.state === st).length, 0);
  // the page asks again after poll_s: when a daily limit of Cloudflare comes near, the page is the first to wait
  const load = pressure(usageOf(set.usage, now(env)));
  const poll_s = load > 0.6 ? 900 : load > 0.4 ? 300 : STATUS_CACHE_S;
  return {
    poll_s,
    load: Math.round(load * 100) / 100,
    campaign,
    queue,
    info,
    forks: forks.map(f => ({ owner: f.owner, repo: f.repo, state: f.state, need: needOf(f) })),
    assignments: out,
    leaderboard,
    events,
    totals: {
      forks: forks.length,
      active_forks: forks.filter(f => f.state === 'active').length,
      live_assignments: live.length,
      parts_running: live.reduce((n, a) => n + Object.values(a.parts).filter(p => p.state === 'running').length, 0),
      parts_done: count('done'),
      campaign: progressTotals,
      ...(await pace(env, progressTotals)),
      every_min: Math.max(5, Number(set.interval_min) || DEFAULT_INTERVAL_MIN),
      paused: set.paused === '1',
    },
  };
}

export async function badge(env, owner) {
  const url = campaignUrls(env, await getSettings(env)).statusUrl;
  const t = now(env);
  if (!creditMemo || creditMemo.url !== url || t - creditMemo.t > 600 * 1000) {
    let data = {};
    try { data = await getJson(url, env); } catch { /* shown as 0 */ }
    creditMemo = { t, url, credit: data.credit || {}, mode: data.mode || 'wu' };
  }
  const key = Object.keys(creditMemo.credit).find(k => k.toLowerCase() === owner.toLowerCase());
  const n = key ? Number(creditMemo.credit[key]) || 0 : 0;
  const unit = creditMemo.mode === 'range' ? (n === 1 ? 'task' : 'tasks') : (n === 1 ? 'work unit' : 'work units');
  const left = 'PanDMONium', right = `${n.toLocaleString()} ${unit}`;
  const w = s2 => 10 + Math.round(s2.length * 6.6);
  const lw = w(left), rw = w(right);
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="${lw + rw}" height="20" role="img" aria-label="${left}: ${right}">`
    + `<title>${left}: ${right}</title><rect width="${lw}" height="20" fill="#333"/><rect x="${lw}" width="${rw}" height="20" fill="#0072b2"/>`
    + `<g fill="#fff" font-family="Verdana,DejaVu Sans,sans-serif" font-size="11" text-anchor="middle">`
    + `<text x="${lw / 2}" y="14">${left}</text><text x="${lw + rw / 2}" y="14">${right}</text></g></svg>`;
  return new Response(svg, { status: 200, headers: { ...CORS, 'Content-Type': 'image/svg+xml', 'Cache-Control': 'public, max-age=3600' } });
}

export async function cachedStatus(request, env, ctx) {
  const t = now(env);
  const headersFor = s => ({ ...CORS, 'Cache-Control': `public, max-age=${s}, s-maxage=${Math.max(120, s)}, stale-while-revalidate=300` });
  if (statusMemo && statusMemo.db === env.DB && t - statusMemo.t < statusMemo.s * 1000) {
    return new Response(statusMemo.body, { status: 200, headers: { 'Content-Type': 'application/json', ...headersFor(statusMemo.s) } });
  }
  const cache = globalThis.caches?.default;
  const key = new Request(new URL('/status', request.url).toString());
  if (cache) { try { const hit = await cache.match(key); if (hit) return hit; } catch { /* no cache */ } }
  const data = await status(env);
  const body = JSON.stringify(data);
  statusMemo = { t, db: env.DB, body, s: data.poll_s };
  const res = new Response(body, { status: 200, headers: { 'Content-Type': 'application/json', ...headersFor(data.poll_s) } });
  if (cache) {
    const put = Promise.resolve().then(() => cache.put(key, res.clone())).catch(() => {});
    if (ctx?.waitUntil) ctx.waitUntil(put); else await put;
  }
  return res;
}
