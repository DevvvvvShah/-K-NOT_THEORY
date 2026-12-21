// The operator's control panel of the PanDMONium controller: GET /admin (the page) and /admin/api/*.
//
// Who may use it.  Cloudflare Access sits in front of /admin and asks the operator to log in (a one-time
// code sent to an allowed e-mail address, or GitHub).  Access then adds a signed token (a JWT) to every
// request, in the header Cf-Access-Jwt-Assertion.  This file checks that token itself, against the
// public keys of the Access team, so the panel stays locked even if the Access rule is removed or the
// Worker is reached through another route.  Without ACCESS_TEAM and ACCESS_AUD the panel is off.
//
// Why a request from another web site cannot act for the operator.  The browser sends the Access
// cookie with any request to this host.  Every API call must therefore carry the header X-Admin: 1;
// another site cannot add that header without a CORS preflight, and the Worker answers no preflight
// for /admin.
import { PAGE } from './admin_page.mjs';

const enc = new TextEncoder();
const dec = new TextDecoder();
const REPO_RE = /^[A-Za-z0-9-]{1,39}\/[A-Za-z0-9._-]{1,100}$/;
const ID_RE = /^[0-9a-f]{32}$/;
const TABLES = ['forks', 'assignments', 'live_wus', 'accepted', 'collecting', 'progress', 'jobs', 'events', 'settings'];
const KEYS_TTL_MS = 3600 * 1000;
const KEYS_FORCE_GAP_MS = 60 * 1000;   // an unknown key id forces a refetch of the keys at most this often
const ADMIN_STATE_CACHE_MS = 30 * 1000;
let accessKeys = { team: '', t: 0, tried: 0, keys: null };
let stateMemo = null;                  // {t, db, data}: short-lived cache for /admin/api/state

export function resetAdminCaches() {
  accessKeys = { team: '', t: 0, tried: 0, keys: null };
  stateMemo = null;
}

function b64urlToBytes(s) {
  const b = atob(String(s).replace(/-/g, '+').replace(/_/g, '/') + '==='.slice((String(s).length + 3) % 4));
  return Uint8Array.from(b, ch => ch.charCodeAt(0));
}

/** The public keys of the Access team. A forced refetch (unknown key id) happens at most once every 60
 *  seconds: a request with a made-up key id needs no login, so it must not cost a fetch each time. */
async function teamKeys(env, force) {
  const team = String(env.ACCESS_TEAM);
  const t = env.CLOCK ? env.CLOCK() : Date.now();
  const same = accessKeys.keys && accessKeys.team === team;
  if (!force && same && t - accessKeys.t < KEYS_TTL_MS) return accessKeys.keys;
  if (force && same && t - accessKeys.tried < KEYS_FORCE_GAP_MS) return accessKeys.keys;
  accessKeys = { ...accessKeys, tried: t };
  const r = await fetch(`https://${team}.cloudflareaccess.com/cdn-cgi/access/certs`);
  if (!r.ok) throw new Error(`access certs: status ${r.status}`);
  accessKeys = { team, t, tried: t, keys: (await r.json()).keys || [] };
  return accessKeys.keys;
}

/** The e-mail of the logged-in operator, or null.  Checks signature, issuer, audience, expiry, and ADMIN_EMAILS. */
export async function accessUser(env, request) {
  if (!env.ACCESS_TEAM || !env.ACCESS_AUD || !/^[a-z0-9-]{1,63}$/.test(env.ACCESS_TEAM)) return null;
  const token = request.headers.get('Cf-Access-Jwt-Assertion') || '';
  const parts = token.split('.');
  if (parts.length !== 3) return null;
  let head, claims;
  try { head = JSON.parse(dec.decode(b64urlToBytes(parts[0]))); claims = JSON.parse(dec.decode(b64urlToBytes(parts[1]))); }
  catch { return null; }
  if (head.alg !== 'RS256' || typeof head.kid !== 'string') return null;
  let jwk = (await teamKeys(env, false)).find(k => k.kid === head.kid);
  if (!jwk) jwk = (await teamKeys(env, true)).find(k => k.kid === head.kid);
  if (!jwk) return null;
  const key = await crypto.subtle.importKey('jwk', { kty: jwk.kty, n: jwk.n, e: jwk.e, alg: 'RS256', ext: true },
    { name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256' }, false, ['verify']);
  if (!(await crypto.subtle.verify('RSASSA-PKCS1-v1_5', key, b64urlToBytes(parts[2]), enc.encode(`${parts[0]}.${parts[1]}`)))) return null;
  const t = Math.floor((env.CLOCK ? env.CLOCK() : Date.now()) / 1000);
  const aud = Array.isArray(claims.aud) ? claims.aud : [claims.aud];
  if (claims.iss !== `https://${env.ACCESS_TEAM}.cloudflareaccess.com` || !aud.includes(env.ACCESS_AUD)) return null;
  if (!Number.isFinite(claims.exp) || claims.exp <= t) return null;
  const email = String(claims.email || '').toLowerCase();
  const allowed = String(env.ADMIN_EMAILS || '').toLowerCase().split(',').map(x => x.trim()).filter(Boolean);
  if (!email || !allowed.includes(email)) return null;
  return email;
}

// --- the self-check: one line per thing that SETUP.md asks the operator to do ------------------------------

/** Run every check.  Each result is {step, name, ok: true | false | null (could not tell), detail, fix}. */
export async function selfCheck(env, H, origin) {
  const out = [];
  const add = (step, name, ok, detail, fix) => out.push({ step, name, ok, detail, fix: ok ? '' : fix || '' });
  const placeholder = v => !v || /REPLACE/.test(String(v));

  // Worker configuration (SETUP step 2).
  const missing = ['APP_PRIVATE_KEY', 'WEBHOOK_SECRET', 'COLLECTOR_TOKEN'].filter(k => !env[k]);
  add(2, 'Worker secrets', missing.length === 0, missing.length ? `missing: ${missing.join(', ')}` : 'APP_PRIVATE_KEY, WEBHOOK_SECRET, COLLECTOR_TOKEN are set',
    'Workers & Pages > pandmonium-controller > Settings > Variables and Secrets: add each as a Secret.');
  add(2, 'Worker variables', !placeholder(env.APP_ID) && !placeholder(env.CONTROLLER_URL),
    `APP_ID=${env.APP_ID || '(none)'}, CONTROLLER_URL=${env.CONTROLLER_URL || '(none)'}`, 'Set APP_ID and CONTROLLER_URL in wrangler.toml or the dashboard.');
  if (!placeholder(env.CONTROLLER_URL)) {
    add(2, 'CONTROLLER_URL is this Worker', String(env.CONTROLLER_URL).replace(/\/$/, '') === origin, `this page is served from ${origin}`,
      `Set CONTROLLER_URL to ${origin}.`);
  }
  // Database (SETUP step 2).
  try {
    const have = new Set((await H.rows(env, "SELECT name FROM sqlite_master WHERE type = 'table'")).map(r => r.name));
    const lack = TABLES.filter(x => !have.has(x));
    add(2, 'Database tables', lack.length === 0, lack.length ? `missing: ${lack.join(', ')}` : `${TABLES.length} tables`,
      'D1 > pandmonium > Console: paste schema.sql and run it (it is safe to run again).');
  } catch (e) { add(2, 'Database', false, String(e.message).slice(0, 120), 'Bind the D1 database as DB (Settings > Bindings).'); }

  // GitHub App (SETUP step 1).
  let app = null;
  try {
    const r = await H.gh('GET', '/app', await H.appJwt(env));
    if (r.status === 200) app = r.data;
    add(1, 'App key and App ID', r.status === 200, r.status === 200 ? `signed in as the App "${app.name}" (slug ${app.slug})` : `GitHub answered ${r.status}`,
      'APP_ID must be the App ID on the App page, and APP_PRIVATE_KEY the whole .pem file of a key of that App.');
  } catch (e) { add(1, 'App key and App ID', false, String(e.message).slice(0, 120), 'APP_PRIVATE_KEY must be the whole .pem file, BEGIN and END lines included.'); }
  if (app) {
    const p = app.permissions || {};
    const needP = { actions: 'write', metadata: 'read' };
    const badP = Object.entries(needP).filter(([k, v]) => !(p[k] === v || (v === 'read' && p[k] === 'write')));
    add(1, 'App permissions', badP.length === 0, `actions: ${p.actions || 'none'}, metadata: ${p.metadata || 'none'}`,
      'App settings > Permissions: Actions = Read and write, Metadata = Read-only. Then accept the new permissions on each installation.');
    const ev = new Set(app.events || []);
    const lackE = ['workflow_run', 'workflow_job'].filter(x => !ev.has(x));
    add(1, 'App events', lackE.length === 0, lackE.length ? `not subscribed: ${lackE.join(', ')}` : 'workflow_run, workflow_job',
      'App settings > Permissions & events > Subscribe to events: tick Workflow run and Workflow job.');
    try {
      const r = await H.gh('GET', '/app/hook/config', await H.appJwt(env));
      const want = `${String(env.CONTROLLER_URL).replace(/\/$/, '')}/webhook`;
      const ok = r.status === 200 && r.data?.url === want && r.data?.content_type === 'json' && !!r.data?.secret;
      add(1, 'Webhook settings', ok, r.status === 200 ? `URL ${r.data.url || '(none)'}, content type ${r.data.content_type}, secret ${r.data.secret ? 'set' : 'not set'}` : `GitHub answered ${r.status}`,
        `App settings > General > Webhook: Active, URL ${want}, secret = the WEBHOOK_SECRET of the Worker.`);
    } catch (e) { add(1, 'Webhook settings', null, String(e.message).slice(0, 120)); }
    try {
      const r = await H.gh('GET', '/app/hook/deliveries?per_page=10', await H.appJwt(env));
      const ds = r.status === 200 && Array.isArray(r.data) ? r.data : [];
      const last = ds[0];
      const ok = !last ? null : last.status_code >= 200 && last.status_code < 300;
      add(1, 'Last webhook delivery', ok, last ? `${last.delivered_at} ${last.event}: HTTP ${last.status_code} (${last.status})` : 'no delivery yet; installing the App on a fork sends one',
        'A 401 means WEBHOOK_SECRET differs between the App and the Worker; a 404 or 5xx means the webhook URL is wrong. App settings > Advanced shows each delivery.');
    } catch (e) { add(1, 'Last webhook delivery', null, String(e.message).slice(0, 120)); }
  }
  // Installed on our repository; the collector workflow is there (SETUP steps 1 and 3).
  let own = null;
  try { own = await H.ownToken(env); add(1, `App installed on ${env.REPO}`, true, 'an installation token was issued'); }
  catch (e) { add(1, `App installed on ${env.REPO}`, false, String(e.message).slice(0, 120), `Install the App on ${env.REPO} (App page > Install App), "Only select repositories".`); }
  if (own) {
    const r = await H.gh('GET', `/repos/${env.REPO}/actions/workflows/vol-collect.yml`, own);
    add(3, 'vol-collect.yml on main', r.status === 200 && r.data?.state === 'active', r.status === 200 ? `state ${r.data.state}` : `GitHub answered ${r.status}`,
      'The workflow must be on main and enabled (Actions tab).');
    for (const v of ['VOL_APP_ID', 'VOL_CONTROLLER_URL']) {
      const x = await H.gh('GET', `/repos/${env.REPO}/actions/variables/${v}`, own);
      if (x.status === 200) {
        const want = v === 'VOL_APP_ID' ? String(env.APP_ID) : String(env.CONTROLLER_URL).replace(/\/$/, '');
        add(3, `Repository variable ${v}`, String(x.data.value).replace(/\/$/, '') === want, `value ${x.data.value}`, `Set it to ${want}.`);
      } else if (x.status === 404) add(3, `Repository variable ${v}`, false, 'not set', 'Settings > Secrets and variables > Actions > Variables.');
      else add(3, `Repository variable ${v}`, null, 'cannot be read by the App (it has no Variables permission); check it by hand');
    }
    add(3, 'Repository secrets VOL_APP_KEY, VOL_CONTROLLER_TOKEN', null, 'secrets cannot be read back; the first collected run shows whether they work');
  }
  // Campaign (SETUP step 4).
  const set = await H.getSettings(env);
  const { campaignUrl, statusUrl } = H.campaignUrls(env, set);
  try {
    const c = await H.getJson(campaignUrl, env);
    const r = c.runner || {};
    const ok = /^[0-9a-f]{40}$/.test(r.source_commit || '') && /^[0-9a-f]{40}$/.test(r.min_commit || '') && r.assignment_wus >= 1 && r.deadline_hours > 0;
    add(4, `Campaign ${c.id}`, ok, `N=${c.N}, P=${c.P}, M=${c.M}, runner: ${c.runner ? JSON.stringify(r).slice(0, 160) : 'none'}`,
      'Add the runner block to the campaign on vol/ledger (SETUP step 4).');
    // The binary built once by vol-build (FORKS.md 4.1). Without it the forks still work, only slower,
    // so a missing pin is shown as unknown (?), not as a failure.
    if (c.runner) {
      const pin = r.check42 && /^[0-9a-f]{64}$/.test(r.check42.sha256 || '') ? r.check42 : null;
      add(4, 'check42 built once', pin ? true : null,
        pin ? `pinned ${pin.sha256.slice(0, 12)}…, ${r.parts_per_job || 4} parts per job` : `not pinned: each fork builds check42 itself (3-10 minutes per run)`,
        'Run the vol-build workflow with the source_commit, and paste the check42 block it prints into the runner block (SETUP step 5).');
    }
    const st = await H.getJson(statusUrl, env);
    add(4, 'Campaign status', Array.isArray(st.need0), Array.isArray(st.need0) ? `${st.need0.length} of ${st.n_wus} work units open, ${st.accepted} accepted` : 'status.json has no need0',
      'Run the transition (vol-intake) once so that status.json is written.');
  } catch (e) { add(4, 'Campaign', false, String(e.message).slice(0, 160), 'The campaign files must be on the vol/ledger branch.'); }
  // Cron and forks.
  const lastPass = String(set.last_pass || '');
  const every = Math.max(5, Number(set.interval_min) || H.DEFAULT_INTERVAL_MIN);
  const age = (Date.parse(lastPass.split(' ')[0]) || 0);
  const tnow = env.CLOCK ? env.CLOCK() : Date.now();
  add(2, 'Scheduler', set.paused === '1' ? null : !!lastPass && tnow - age < (every + 10) * 60 * 1000,
    set.paused === '1' ? 'paused on this page' : lastPass ? `last pass ${lastPass}` : 'no pass yet',
    'Add the cron trigger */5 * * * * (Settings > Triggers), or press "Run the scheduler now".');
  add(6, 'Alerts', env.ALERT_WEBHOOK ? true : null, env.ALERT_WEBHOOK ? 'ALERT_WEBHOOK is set; use "Send a test alert"' : 'no ALERT_WEBHOOK: problems show only on this page');
  const fk = await H.rows(env, `SELECT state, COUNT(*) AS n FROM forks GROUP BY state`);
  const nActive = fk.find(x => x.state === 'active')?.n || 0;
  add(5, 'Forks', nActive > 0 ? true : null, fk.length ? fk.map(x => `${x.n} ${x.state}`).join(', ') : 'none yet',
    'Fork the repository, enable Actions in the fork, install the App on the fork. It appears here within seconds.');
  return out;
}

// --- the state shown on the page ---------------------------------------------------------------------------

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

async function fetchCiRuns(env, H) {
  try {
    const tok = await H.ownToken(env);
    const r = await H.gh('GET', `/repos/${env.REPO}/actions/runs?per_page=15`, tok);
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
        const jr = await H.gh('GET', `/repos/${env.REPO}/actions/runs/${item.id}/jobs?per_page=10`, tok);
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

async function state(env, H) {
  const set = await H.getSettings(env);
  const t = env.CLOCK ? env.CLOCK() : Date.now();
  const dayAgo = H.iso(t - 24 * 3600 * 1000);
  const weekAgo = H.iso(t - 7 * 24 * 3600 * 1000);
  // Single query on forks + single bounded query on recent assignments (replaces 7 correlated subqueries per fork).
  const rawForks = await H.rows(env, `SELECT installation_id, repo, state, suspended_reason, budget_runs_per_day, updated
      FROM forks WHERE state != 'removed' ORDER BY repo`);
  const recentAsg = await H.rows(env, `SELECT id, repo, campaign, wus, state, created, deadline, run_id, outcome, finished,
      COALESCE(vms_done, 0) AS vms_done, COALESCE(tasks_done, 0) AS tasks_done, COALESCE(nodes_done, 0) AS nodes_done, COALESCE(cpu_secs, 0) AS cpu_secs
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
  const events = await H.rows(env, 'SELECT t, kind, detail FROM events ORDER BY rowid DESC LIMIT 50');
  let pace = null;
  let sizing = null;
  let activeCamp = null;
  const targetMin = set.target_run_minutes === undefined || set.target_run_minutes === '' ? (H.DEFAULT_TARGET_RUN_MIN ?? 300) : Number(set.target_run_minutes);
  const hardMaxParts = H.HARD_MAX_PARTS_PER_RUN ?? 2048;
  const defaultMaxParts = H.DEFAULT_MAX_PARTS_PER_RUN ?? 2048;
  const maxParts = Number(set.max_parts_per_run) >= 1 ? Math.min(Math.floor(Number(set.max_parts_per_run)), hardMaxParts) : defaultMaxParts;
  try {
    const urls = H.campaignUrls(env, set);
    const [camp, st] = await Promise.all([H.getJson(urls.campaignUrl, env), H.getJson(urls.statusUrl, env)]);
    activeCamp = camp || null;
    const isRange = camp && camp.mode === 'range' && Number(camp.total_tasks) >= 1;
    const totalUnits = isRange ? Number(camp.total_tasks) : (st.n_wus || 0);
    const doneUnits = isRange ? Number(st.covered_tasks || st.accepted || 0) : (st.accepted || 0);
    const left = Math.max(0, totalUnits - doneUnits);
    const openCount = isRange ? (st.remaining || []).reduce((s, [a, b]) => s + (b - a), 0) : (st.need0 || []).length;
    pace = { n_wus: totalUnits, accepted: doneUnits, open: openCount, mode: isRange ? 'range' : 'wu', credit: st.credit || {}, wus_per_day: wus24h, eta_hours: wus24h ? Math.round((left / wus24h) * 240) / 10 : null };
    if (isRange) {
      const activeForks = forks.filter(f => ['active', 'needs_sync', 'owner_paused'].includes(f.state)).length;
      sizing = {
        mode: 'range',
        active_forks: activeForks,
        open_wus: openCount,
        total_tasks: totalUnits,
        covered_tasks: doneUnits,
        per_fork_tasks: activeForks > 0 ? Math.ceil(openCount / activeForks) : openCount,
        target_run_minutes: targetMin,
      };
    } else if (H.estimateAssignmentWus && camp && camp.id) {
      const fallbackWus = Number(set.assignment_wus) >= 1 ? Number(set.assignment_wus) : (camp.runner?.assignment_wus || 8);
      const activeForks = forks.filter(f => ['active', 'needs_sync', 'owner_paused'].includes(f.state)).length;
      const est = await H.estimateAssignmentWus(env, camp.id, camp.wu_size, fallbackWus, targetMin, openCount, activeForks, targetMin === 0 ? hardMaxParts : maxParts);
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
  const liveAssignments = assignments.filter(a => ['dispatched', 'running', 'collecting'].includes(a.state));
  const liveIds = liveAssignments.map(a => a.id);
  const live_progress = {};
  if (liveIds.length) {
    const campWuSize = Number(activeCamp?.wu_size) >= 1 ? Number(activeCamp.wu_size) : 0;
    const campM = Number(activeCamp?.M) >= 1 ? Number(activeCamp.M) : 0;
    const placeholders = liveIds.map(() => '?').join(',');
    const progMap = new Map();
    for (const row of await H.rows(env, `SELECT assignment, COUNT(*) AS total_parts,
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
    // On-demand live job status for currently running assignments (replaces workflow_job D1 writes; covered by 30s stateMemo).
    const forkIdMap = new Map(forks.map(f => [String(f.repo).toLowerCase(), f.installation_id]));
    for (const a of liveAssignments.filter(x => x.state === 'running' && x.run_id).slice(0, 10)) {
      const iid = forkIdMap.get(String(a.repo).toLowerCase());
      if (!iid) continue;
      try {
        const jr = await H.gh('GET', `/repos/${a.repo}/actions/runs/${a.run_id}/jobs?per_page=30`, await H.installationToken(env, iid));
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
  const ci_runs = await fetchCiRuns(env, H);
  let pending_ci = null;
  if (set.pending_ci) {
    try {
      const pc = JSON.parse(set.pending_ci);
      const pcAt = Date.parse(pc.at || '');
      const expired = !Number.isFinite(pcAt) || t - pcAt > 3 * 60 * 1000;
      const seen = ci_runs.some(r => r.workflow === pc.workflow && r.created_at && Date.parse(r.created_at) >= pcAt - 10 * 1000);
      if (expired || seen) {
        await H.setSetting(env, 'pending_ci', '');
      } else {
        pending_ci = pc;
      }
    } catch {
      await H.setSetting(env, 'pending_ci', '');
    }
  }
  return { settings: set, forks, assignments, live_progress, ci_runs, pending_ci, events, pace, sizing, alerts: !!env.ALERT_WEBHOOK, urls: H.campaignUrls(env, set), repo: env.REPO };
}

/** The campaigns on the ledger branch, with N, P and M, so that the operator can pick one. */
async function campaigns(env, H) {
  const tok = await H.ownToken(env);
  const r = await H.gh('GET', `/repos/${env.REPO}/contents/research/exact/volunteer/campaigns?ref=vol/ledger`, tok);
  if (r.status !== 200 || !Array.isArray(r.data)) return { error: `GitHub answered ${r.status}` };
  const out = [];
  for (const d of r.data.filter(x => x.type === 'dir' && H.CAMPAIGN_ID_RE.test(x.name))) {
    const urls = H.campaignUrls(env, { campaign: d.name });
    try { const c = await H.getJson(urls.campaignUrl, env); out.push({ id: d.name, N: c.N, P: c.P, M: c.M, open: c.open, runner: !!c.runner }); }
    catch { out.push({ id: d.name, error: 'campaign.json cannot be read' }); }
  }
  return { campaigns: out };
}

// --- commands ------------------------------------------------------------------------------------------------

/** The campaign the dry run uses: N = 24, one part (FORKS.md 6.6). The panel's "Make the dry-run campaign" makes it. */
export const DRYRUN_CAMPAIGN = 'DRYRUN-N24';

async function mainSha(env, H) {
  try {
    const r = await H.gh('GET', `/repos/${env.REPO}/commits/main`, await H.ownToken(env));
    return r.status === 200 && /^[0-9a-f]{40}$/.test(r.data?.sha || '') ? r.data.sha : null;
  } catch { return null; }
}

const intOr = (v, lo, hi) => { const n = Number(v); return Number.isInteger(n) && n >= lo && n <= hi ? n : NaN; };

async function command(env, H, who, body) {
  const say = msg => H.log(env, 'operator', `${who}: ${msg}`);
  switch (body.cmd) {
    case 'settings': {
      const s = body.settings || {};
      const out = {};
      if ('paused' in s) out.paused = s.paused ? '1' : '';
      if ('interval_min' in s) { const n = intOr(s.interval_min, 5, 1440); if (Number.isNaN(n)) return { error: 'interval: 5 to 1440 minutes' }; out.interval_min = n; }
      if ('target_run_minutes' in s) {
        if (s.target_run_minutes === '') out.target_run_minutes = '';
        else {
          const maxT = H.MAX_TARGET_RUN_MIN || 300;
          const n = intOr(s.target_run_minutes, 0, maxT);
          if (Number.isNaN(n)) return { error: `target run duration: 0 to ${maxT} minutes (0 = manual fixed WUs), or empty` };
          out.target_run_minutes = n;
        }
      }
      if ('max_parts_per_run' in s) {
        if (s.max_parts_per_run === '') out.max_parts_per_run = '';
        else {
          const hardMax = H.HARD_MAX_PARTS_PER_RUN || 2048;
          const n = intOr(s.max_parts_per_run, 1, hardMax);
          if (Number.isNaN(n)) return { error: `max parts per fork: 1 to ${hardMax}, or empty (default ${H.DEFAULT_MAX_PARTS_PER_RUN || 2048})` };
          out.max_parts_per_run = n;
        }
      }
      if ('assignment_wus' in s && s.assignment_wus !== '') {
        // A run has at most HARD_MAX_PARTS_PER_RUN (2048) parts, so the limit depends on the size of a
        // work unit in the active campaign (the one being saved now, if the campaign is changed in the same call).
        const cid = 'campaign' in s ? s.campaign : (await H.getSettings(env)).campaign;
        const hardMax = H.HARD_MAX_PARTS_PER_RUN || 2048;
        let cap;
        try { cap = H.maxAssignmentWus(await H.getJson(H.campaignUrls(env, { campaign: cid || '' }).campaignUrl, env), hardMax); }
        catch { return { error: 'cannot read the campaign to check the number of work units per assignment' }; }
        const n = intOr(s.assignment_wus, 1, cap);
        if (Number.isNaN(n)) return { error: `work units per assignment: 1 to ${cap} for this campaign (${hardMax} divided by the size of a work unit), or empty` };
        out.assignment_wus = n;
      } else if ('assignment_wus' in s) out.assignment_wus = '';
      if ('deadline_hours' in s) { const n = s.deadline_hours === '' ? '' : intOr(s.deadline_hours, 1, H.MAX_DEADLINE_HOURS); if (Number.isNaN(n)) return { error: `deadline: 1 to ${H.MAX_DEADLINE_HOURS} hours, or empty` }; out.deadline_hours = n; }
      if ('campaign' in s) {
        if (s.campaign !== '' && !H.CAMPAIGN_ID_RE.test(s.campaign)) return { error: 'bad campaign id' };
        if (s.campaign) {   // refuse a campaign that the scheduler could not use
          try { const c = await H.getJson(H.campaignUrls(env, { campaign: s.campaign }).campaignUrl, env); if (!c.runner) return { error: `campaign ${s.campaign} has no runner block` }; }
          catch { return { error: `campaign ${s.campaign} is not on vol/ledger` }; }
        }
        out.campaign = s.campaign;
      }
      for (const [k, v] of Object.entries(out)) await H.setSetting(env, k, v);
      await say(`settings ${JSON.stringify(out)}`);
      return { ok: true };
    }
    case 'schedule': {
      const r = await H.schedule(env, {});
      const why = !r.assigned && !r.error && r.reasons?.length ? r.reasons.join('; ') : '';
      await say(`ran the scheduler: ${r.assigned} assigned${r.error ? ', ' + r.error : why ? ' (' + why + ')' : ''}`);
      return why ? { ...r, detail: `0 assigned: ${why}` } : r;
    }
    case 'dispatch': {
      if (!REPO_RE.test(body.repo || '')) return { error: 'bad repository' };
      const wus = String(body.wus || '').split(',').map(x => x.trim()).filter(Boolean).map(Number);
      if (wus.some(w => !Number.isInteger(w) || w < 0)) return { error: 'work units: a list like 4,5,6' };
      const r = await H.schedule(env, { only: body.repo, wus });
      const why = !r.assigned && !r.error && r.reasons?.length ? r.reasons.join('; ') : '';
      await say(`dispatch to ${body.repo}${wus.length ? ' wus ' + wus.join(',') : ''}: ${r.assigned ? 'sent' : 'nothing sent'}${why ? ' (' + why + ')' : ''}`);
      if (!r.assigned && !r.error) r.error = why ? `nothing sent: ${why}` : 'nothing sent: the fork is not active, already has a live assignment, or none of those work units is open and free';
      return r;
    }
    case 'fork': {
      const f = await H.one(env, 'SELECT installation_id, repo, state FROM forks WHERE lower(repo) = lower(?)', String(body.repo || ''));
      if (!f) return { error: 'no such fork' };
      if (body.action === 'pause' || body.action === 'suspend') {
        await H.exec(env, 'UPDATE forks SET state = ?, suspended_reason = ?, updated = ? WHERE installation_id = ?',
          body.action === 'pause' ? 'paused' : 'suspended',
          body.action === 'pause' ? 'paused by admin' : 'by the operator',
          H.iso(env.CLOCK ? env.CLOCK() : Date.now()), f.installation_id);
      } else if (body.action === 'resume') {
        await H.exec(env, "UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE installation_id = ?", H.iso(env.CLOCK ? env.CLOCK() : Date.now()), f.installation_id);
      } else if (body.action === 'budget') {
        const n = intOr(body.budget, 0, 1000); if (Number.isNaN(n)) return { error: 'budget: 0 (unlimited) to 1000 runs a day' };
        await H.exec(env, 'UPDATE forks SET budget_runs_per_day = ? WHERE installation_id = ?', n, f.installation_id);
      } else if (body.action === 'check') {
        const c = await H.checkFork(env, f.installation_id, f.repo);
        if (!c.ok) return { ok: false, detail: c.why };
        const w = await H.gh('GET', `/repos/${f.repo}/actions/workflows/vol-run.yml`, await H.installationToken(env, f.installation_id));
        let minCommit = null;
        try { minCommit = (await H.getJson(H.campaignUrls(env, await H.getSettings(env)).campaignUrl, env)).runner?.min_commit; } catch { /* not checked */ }
        const full = await H.one(env, 'SELECT installation_id, repo, default_branch FROM forks WHERE installation_id = ?', f.installation_id);
        let cur = await H.forkCurrent(env, full, minCommit);
        let syncNote = '';
        if (cur === false && typeof H.syncFork === 'function') {
          const sr = await H.syncFork(env, full);
          if (sr.ok) {
            await H.exec(env, "UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE installation_id = ?", H.iso(H.now(env)), f.installation_id);
            await say(`${f.repo}: auto-synced with upstream`);
            cur = true;
            syncNote = '; auto-synced with upstream';
          } else {
            syncNote = sr.status === 403
              ? '; auto-sync denied (grant Contents+Workflows write on App)'
              : sr.status === 409
                ? '; auto-sync conflict (fork has own commits)'
                : `; auto-sync failed (status ${sr.status})`;
          }
        }
        const detail = (w.status === 200 ? `public fork of ${env.REPO}; vol-run.yml is ${w.data.state}` : `public fork, but vol-run.yml cannot be read (status ${w.status}): Actions may be off in the fork`)
          + (cur === false ? `; the fork is OLDER than min_commit${syncNote}: its owner must press "Sync fork"` : cur === 'own' ? '; the fork has COMMITS OF ITS OWN: its owner must discard them ("Sync fork", "Discard commits")' : cur === null ? '; could not compare with min_commit' : `${syncNote}; up to date with min_commit`);
        return { ok: w.status === 200 && w.data.state === 'active' && cur !== false, detail };
      } else return { error: 'unknown action' };
      await say(`${f.repo}: ${body.action}${body.action === 'budget' ? ' ' + body.budget : ''}`);
      return { ok: true };
    }
    case 'assignment': {
      if (!ID_RE.test(body.id || '')) return { error: 'bad assignment id' };
      const a = await H.one(env, 'SELECT id, campaign, repo, state, run_id, wus FROM assignments WHERE id = ?', body.id);
      if (!a) return { error: 'no such assignment' };
      const f = await H.one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', a.repo);
      if (body.action === 'cancel') {
        if (!H.LIVE.includes(a.state)) return { error: `the assignment is ${a.state}` };
        if (a.run_id && f) { try { await H.gh('POST', `/repos/${a.repo}/actions/runs/${a.run_id}/cancel`, await H.installationToken(env, f.installation_id)); } catch { /* gone */ } }
        await H.finish(env, a.id, 'failed', { reason: 'cancelled by the operator' });
        await say(`cancelled assignment ${a.id.slice(0, 8)} of ${a.repo}`);
        return { ok: true };
      }
      if (body.action === 'recollect') {
        if (!a.run_id) return { error: 'the assignment has no run yet' };
        const r = await H.gh('POST', `/repos/${env.REPO}/actions/workflows/vol-collect.yml/dispatches`, await H.ownToken(env),
          { ref: 'main', inputs: H.collectInputs(a, a.run_id) });
        await say(`collect again: assignment ${a.id.slice(0, 8)} of ${a.repo}: status ${r.status}`);
        return r.status === 204 ? { ok: true } : { error: `GitHub answered ${r.status}` };
      }
      return { error: 'unknown action' };
    }
    case 'test-alert': {
      if (!env.ALERT_WEBHOOK) return { error: 'ALERT_WEBHOOK is not set (SETUP.md, step 6)' };
      const ok = await H.alert(env, 'test', `a test alert from ${who}`, true);
      return ok ? { ok: true, detail: 'sent; look in your channel' } : { error: 'the alert webhook did not accept it' };
    }
    case 'redeliver': {
      if (!/^\d{1,20}$/.test(String(body.id || ''))) return { error: 'bad delivery id' };
      const r = await H.gh('POST', `/app/hook/deliveries/${body.id}/attempts`, await H.appJwt(env));
      await say(`redelivered webhook ${body.id}: status ${r.status}`);
      return r.status === 202 ? { ok: true, detail: 'GitHub is sending it again' } : { error: `GitHub answered ${r.status}` };
    }
    // Campaign files on vol/ledger, through the vol-campaign workflow (FORKS.md 6.6). The workflow checks the
    // spec again, field by field; here only its shape is checked, so that a typo is answered at once.
    case 'campaign': {
      const spec = body.spec;
      if (!spec || typeof spec !== 'object' || !['new', 'update'].includes(spec.action) || !H.CAMPAIGN_ID_RE.test(spec.id || '')) {
        return { error: 'spec: {action: "new" or "update", id, ...}' };
      }
      if (spec.min_commit === 'main' || spec.source_commit === 'main') {
        const sha = await mainSha(env, H);
        if (!sha) return { error: 'could not read the commit of main' };
        if (spec.min_commit === 'main') spec.min_commit = sha;
        if (spec.source_commit === 'main') spec.source_commit = sha;
      }
      const hardMax = H.HARD_MAX_PARTS_PER_RUN || 2048;
      if (spec.wu_size !== undefined && spec.assignment_wus !== undefined &&
          Number(spec.wu_size) * Number(spec.assignment_wus) > hardMax) {
        return { error: `wu_size * assignment_wus must be <= ${hardMax} (vol-run limit)` };
      }
      const text = JSON.stringify(spec);
      if (text.length > 3000) return { error: 'spec too long' };
      const r = await H.gh('POST', `/repos/${env.REPO}/actions/workflows/vol-campaign.yml/dispatches`, await H.ownToken(env), { ref: 'main', inputs: { spec: text } });
      if (r.status === 204) {
        await H.setSetting(env, 'pending_ci', JSON.stringify({ workflow: 'vol-campaign', campaign: spec.id, at: H.iso(H.now(env)) }));
      }
      await say(`campaign ${spec.action} ${spec.id}: ${text.slice(0, 200)} (status ${r.status})`);
      return r.status === 204
        ? { ok: true, detail: `vol-campaign started; the campaign file changes in about a minute. ${spec.min_commit ? 'min_commit = ' + spec.min_commit.slice(0, 12) : ''}` }
        : { error: `GitHub answered ${r.status}: ${String(r.data?.message || '').slice(0, 120)}` };
    }
    // 1-click "Start search": select + unpause the campaign, schedule immediately if already pinned/open,
    // or dispatch idempotent vol-build.yml to auto-create/pin it on vol/ledger (webhook schedules when done).
    case 'start-search': {
      const id = String(body.id || '').trim();
      const N = Number(body.N);
      const P = body.P === undefined ? 0 : Number(body.P);
      const wu_size = body.wu_size === undefined ? 16 : Number(body.wu_size);
      const assignment_wus = body.assignment_wus === undefined ? 8 : Number(body.assignment_wus);
      const forceRebuild = Boolean(body.force_rebuild);
      if (!H.CAMPAIGN_ID_RE.test(id)) return { error: 'bad campaign id (letters, digits, hyphens; 1-40 chars)' };
      if (!Number.isInteger(N) || N < 4 || N > 60) return { error: 'N must be an integer between 4 and 60' };
      if (!Number.isInteger(P) || (P !== 0 && P !== 1)) return { error: 'P must be 0 or 1' };
      if (!Number.isInteger(wu_size) || wu_size < 1 || wu_size > 4096) return { error: 'wu_size must be 1..4096' };
      const hardMax = H.HARD_MAX_PARTS_PER_RUN || 2048;
      if (!Number.isInteger(assignment_wus) || assignment_wus < 1 || assignment_wus > hardMax) return { error: `assignment_wus must be 1..${hardMax}` };
      if (wu_size * assignment_wus > hardMax) return { error: `wu_size * assignment_wus must be <= ${hardMax} (vol-run limit)` };
      await H.setSetting(env, 'campaign', id);
      await H.setSetting(env, 'paused', '');
      let existing = null;
      if (!forceRebuild) {
        try {
          const tok = await H.ownToken(env);
          const cr = await H.gh('GET', `/repos/${env.REPO}/contents/research/exact/volunteer/campaigns/${encodeURIComponent(id)}/campaign.json?ref=vol/ledger`, tok);
          if (cr.status === 200 && cr.data?.content) {
            existing = JSON.parse(atob(String(cr.data.content).replace(/\s+/g, '')));
          }
        } catch { existing = null; }
      }
      const pinPrefix = `https://github.com/${env.REPO}/releases/download/`;
      const ready = existing && existing.open === true && existing.runner && existing.runner.min_commit &&
        existing.runner.check42 && typeof existing.runner.check42.url === 'string' &&
        existing.runner.check42.url.startsWith(pinPrefix);
      if (ready) {
        const sr = await H.schedule(env);
        const why = !sr.assigned && sr.reasons?.length ? sr.reasons.join('; ') : '';
        await say(`start-search ${id} (fast path, already pinned): assigned ${sr.assigned || 0}${why ? ' (' + why + ')' : ''}`);
        return {
          ok: true,
          fast: true,
          assigned: sr.assigned || 0,
          ...(why ? { reasons: sr.reasons } : {}),
          detail: `Started ${id} and scheduled across ready forks (${sr.assigned || 0} assigned${why ? ': ' + why : ''}).`,
        };
      }
      const create_spec = JSON.stringify({ id, N, P, wu_size, assignment_wus, mode: body.mode === 'wu' ? 'wu' : 'range' });
      const r = await H.gh('POST', `/repos/${env.REPO}/actions/workflows/vol-build.yml/dispatches`, await H.ownToken(env),
        { ref: 'main', inputs: { source_commit: '', pin_campaigns: '', create_spec } });
      if (r.status === 204) {
        await H.setSetting(env, 'pending_ci', JSON.stringify({ workflow: 'vol-build', campaign: id, at: H.iso(H.now(env)) }));
      }
      await say(`start-search ${id} (vol-build dispatched, status ${r.status}): ${create_spec}`);
      return r.status === 204
        ? { ok: true, fast: false, detail: `Preparing ${id} (building/pinning check42 via vol-build); forks will start automatically once ready.` }
        : { error: `GitHub answered ${r.status}: ${String(r.data?.message || '').slice(0, 120)}` };
    }
    case 'cancel-all': {
      await H.setSetting(env, 'paused', '1');
      const live = await H.rows(env, `SELECT id, repo, run_id, state FROM assignments WHERE state IN ('dispatched', 'running', 'collecting')`);
      let cancelled = 0;
      for (const a of live) {
        if (a.run_id) {
          try {
            const f = await H.one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', a.repo);
            if (f) await H.gh('POST', `/repos/${a.repo}/actions/runs/${a.run_id}/cancel`, await H.installationToken(env, f.installation_id));
          } catch { /* dead/deleted fork must not block cancelling the rest */ }
        }
        await H.finish(env, a.id, 'failed', { reason: 'cancelled by operator (cancel all)' });
        cancelled++;
      }
      await say(`cancel-all: paused scheduler and cancelled ${cancelled} active assignment(s)`);
      return { ok: true, cancelled, detail: `Paused scheduler and cancelled ${cancelled} active assignment(s).` };
    }
    // One work unit of the test campaign to one fork: the whole chain, end to end, in a few minutes.
    case 'dryrun': {
      if (!REPO_RE.test(body.repo || '')) return { error: 'bad repository' };
      const campaign = H.CAMPAIGN_ID_RE.test(body.campaign || '') ? body.campaign : DRYRUN_CAMPAIGN;
      const r = await H.schedule(env, { only: body.repo, dry: true, campaign, wus: [0] });
      await say(`dry run to ${body.repo} (campaign ${campaign}): ${r.assigned ? 'sent' : 'nothing sent'}${r.error ? ', ' + r.error : ''}`);
      if (!r.assigned && !r.error) r.error = 'nothing sent: the fork is not active, already has a live assignment, or the dry run is still running';
      return r;
    }
    default: return { error: 'unknown command' };
  }
}

// --- routes ---------------------------------------------------------------------------------------------------

const HEADERS = {
  'Cache-Control': 'no-store', 'X-Frame-Options': 'DENY', 'Referrer-Policy': 'no-referrer', 'X-Content-Type-Options': 'nosniff',
};
const ADMIN_COOKIE = 'pandmonium_admin';
const LOGIN_CSP = "default-src 'none'; style-src 'unsafe-inline'; base-uri 'none'; form-action 'self'; frame-ancestors 'none'";

async function sha256Hex(s) {
  const buf = await crypto.subtle.digest('SHA-256', enc.encode(String(s)));
  return [...new Uint8Array(buf)].map(b => b.toString(16).padStart(2, '0')).join('');
}

function timingSafeEq(a, b) {
  if (typeof a !== 'string' || typeof b !== 'string' || a.length !== b.length) return false;
  let diff = 0;
  for (let i = 0; i < a.length; i++) diff |= a.charCodeAt(i) ^ b.charCodeAt(i);
  return diff === 0;
}

function readCookie(request, name) {
  const raw = request.headers.get('Cookie') || '';
  for (const part of raw.split(';')) {
    const i = part.indexOf('=');
    if (i < 0) continue;
    if (part.slice(0, i).trim() === name) return part.slice(i + 1).trim();
  }
  return '';
}

async function tokenCookieValue(env) {
  return sha256Hex(`pandmonium-admin-cookie:${env.ADMIN_TOKEN}`);
}

export async function tokenUser(env, request) {
  const secret = String(env.ADMIN_TOKEN || '');
  if (!secret) return null;
  const auth = request.headers.get('Authorization') || '';
  if (auth.startsWith('Bearer ')) {
    const [given, expected] = await Promise.all([sha256Hex(auth.slice(7).trim()), sha256Hex(secret)]);
    return timingSafeEq(given, expected) ? 'admin' : null;
  }
  const cookie = readCookie(request, ADMIN_COOKIE);
  if (cookie) {
    const expected = await tokenCookieValue(env);
    return timingSafeEq(cookie, expected) ? 'admin' : null;
  }
  return null;
}

function loginPage(msg) {
  const err = msg ? `<p class="err">${msg}</p>` : '';
  return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>PanDMONium admin</title>
<style>body{margin:0;min-height:100vh;display:grid;place-items:center;background:#111317;color:#e8eaf0;font:15px/1.5 system-ui,-apple-system,sans-serif}
form{width:min(360px,90vw);padding:24px;border:1px solid #2a2f3a;border-radius:10px;background:#181b22}
h1{margin:0 0 8px;font-size:18px}p{margin:0 0 14px;color:#9aa3b2;font-size:13px}.err{color:#ff7b72}
input{width:100%;box-sizing:border-box;padding:10px 12px;border:1px solid #303642;border-radius:6px;background:#0d0f14;color:#fff;font:14px ui-monospace,monospace}
button{width:100%;margin-top:12px;padding:10px;border:0;border-radius:6px;background:#2f81f7;color:#fff;font-weight:600;cursor:pointer}
button:hover{background:#388bfd}</style></head>
<body><form method="post" action="/admin/login"><h1>PanDMONium admin</h1>
<p>Enter the controller's <code>ADMIN_TOKEN</code> secret.</p>${err}
<input type="password" name="token" placeholder="ADMIN_TOKEN" autocomplete="current-password" required autofocus>
<button type="submit">Sign in</button></form></body></html>`;
}

export async function admin(request, env, H) {
  const url = new URL(request.url);
  const hasAccess = Boolean(env.ACCESS_TEAM && env.ACCESS_AUD && env.ADMIN_EMAILS);
  const hasToken = Boolean(String(env.ADMIN_TOKEN || ''));
  if (!hasAccess && !hasToken) {
    return new Response('The control panel is off: set ADMIN_TOKEN (or ACCESS_TEAM, ACCESS_AUD and ADMIN_EMAILS) in Worker settings.', { status: 503, headers: HEADERS });
  }
  const isHttps = url.protocol === 'https:';
  const secureFlag = isHttps ? '; Secure' : '';
  if (hasToken && url.pathname === '/admin/logout') {
    return new Response(null, { status: 303, headers: { ...HEADERS, Location: '/admin',
      'Set-Cookie': `${ADMIN_COOKIE}=; HttpOnly${secureFlag}; SameSite=Strict; Path=/admin; Max-Age=0` } });
  }
  if (hasToken && url.pathname === '/admin/login') {
    if (request.method !== 'POST') return new Response('', { status: 405, headers: HEADERS });
    let given = '';
    const ct = request.headers.get('Content-Type') || '';
    if (ct.includes('application/x-www-form-urlencoded') || ct.includes('multipart/form-data')) {
      try { given = String((await request.formData()).get('token') || ''); } catch { given = ''; }
    } else if (ct.includes('application/json')) {
      try { given = String((await request.json()).token || ''); } catch { given = ''; }
    }
    const [givenH, expectedH] = await Promise.all([sha256Hex(given), sha256Hex(String(env.ADMIN_TOKEN))]);
    if (!given || !timingSafeEq(givenH, expectedH)) {
      return new Response(loginPage('Invalid token.'), { status: 403, headers: { ...HEADERS, 'Content-Type': 'text/html; charset=utf-8', 'Content-Security-Policy': LOGIN_CSP } });
    }
    const val = await tokenCookieValue(env);
    return new Response(null, { status: 303, headers: { ...HEADERS, Location: '/admin',
      'Set-Cookie': `${ADMIN_COOKIE}=${val}; HttpOnly${secureFlag}; SameSite=Strict; Path=/admin; Max-Age=2592000` } });
  }
  const who = (hasAccess ? await accessUser(env, request) : null) || (hasToken ? await tokenUser(env, request) : null);
  if (!who) {
    if (hasToken && (url.pathname === '/admin' || url.pathname === '/admin/') && request.method === 'GET') {
      return new Response(loginPage(''), { status: 401, headers: { ...HEADERS, 'Content-Type': 'text/html; charset=utf-8', 'Content-Security-Policy': LOGIN_CSP } });
    }
    return new Response('Not logged in, or not an operator.', { status: 403, headers: HEADERS });
  }
  if (url.pathname === '/admin' || url.pathname === '/admin/') {
    if (request.method !== 'GET') return new Response('', { status: 405, headers: HEADERS });
    return new Response(PAGE, { headers: { ...HEADERS, 'Content-Type': 'text/html; charset=utf-8',
      'Content-Security-Policy': "default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; connect-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'" } });
  }
  if (request.headers.get('X-Admin') !== '1') return H.json({ error: 'missing X-Admin header' }, 400, HEADERS);
  const route = url.pathname.slice('/admin/api/'.length);
  if (request.method === 'GET') {
    if (route === 'state') {
      const t = env.CLOCK ? env.CLOCK() : Date.now();
      const fresh = url.searchParams.get('fresh') === '1';
      if (!fresh && !env.CLOCK && stateMemo && stateMemo.db === env.DB && t - stateMemo.t < ADMIN_STATE_CACHE_MS) {
        return H.json({ who, ...stateMemo.data }, 200, HEADERS);
      }
      const data = await state(env, H);
      if (!env.CLOCK) stateMemo = { t, db: env.DB, data };
      return H.json({ who, ...data }, 200, HEADERS);
    }
    if (route === 'check') return H.json({ checks: await selfCheck(env, H, url.origin) }, 200, HEADERS);
    if (route === 'campaigns') return H.json(await campaigns(env, H), 200, HEADERS);
    if (route === 'deliveries') {
      const r = await H.gh('GET', '/app/hook/deliveries?per_page=50', await H.appJwt(env));
      if (r.status !== 200 || !Array.isArray(r.data)) return H.json({ error: `GitHub answered ${r.status}` }, 200, HEADERS);
      return H.json({ deliveries: r.data.map(d => ({ id: d.id, at: d.delivered_at, event: d.event, action: d.action, code: d.status_code, redelivery: d.redelivery })) }, 200, HEADERS);
    }
  } else if (request.method === 'POST' && route === 'command') {
    let body;
    try { body = await request.json(); } catch { return H.json({ error: 'bad json' }, 400, HEADERS); }
    stateMemo = null;
    return H.json(await command(env, H, who, body || {}), 200, HEADERS);
  }
  return H.json({ error: 'not found' }, 404, HEADERS);
}
