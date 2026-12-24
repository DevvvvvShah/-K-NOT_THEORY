// /admin/api/check: one line per setup step (Layer 4).

import { DEFAULT_INTERVAL_MIN, campaignUrls, getSettings, rows } from '../infra/db.mjs';
import { appJwt, getJson, gh, ownToken } from '../infra/github.mjs';

const TABLES = ['forks', 'assignments', 'live_wus', 'accepted', 'collecting', 'progress', 'jobs', 'events', 'settings'];

export async function selfCheck(env, origin) {
  const out = [];
  const add = (step, name, ok, detail, fix) => out.push({ step, name, ok, detail, fix: ok ? '' : fix || '' });
  const placeholder = v => !v || /REPLACE/.test(String(v));

  const missing = ['APP_PRIVATE_KEY', 'WEBHOOK_SECRET', 'COLLECTOR_TOKEN'].filter(k => !env[k]);
  add(2, 'Worker secrets', missing.length === 0, missing.length ? `missing: ${missing.join(', ')}` : 'APP_PRIVATE_KEY, WEBHOOK_SECRET, COLLECTOR_TOKEN are set',
    'Workers & Pages > pandmonium-controller > Settings > Variables and Secrets: add each as a Secret.');
  add(2, 'Worker variables', !placeholder(env.APP_ID) && !placeholder(env.CONTROLLER_URL),
    `APP_ID=${env.APP_ID || '(none)'}, CONTROLLER_URL=${env.CONTROLLER_URL || '(none)'}`, 'Set APP_ID and CONTROLLER_URL in wrangler.toml or the dashboard.');
  if (!placeholder(env.CONTROLLER_URL)) {
    add(2, 'CONTROLLER_URL is this Worker', String(env.CONTROLLER_URL).replace(/\/$/, '') === origin, `this page is served from ${origin}`,
      `Set CONTROLLER_URL to ${origin}.`);
  }
  try {
    const have = new Set((await rows(env, "SELECT name FROM sqlite_master WHERE type = 'table'")).map(r => r.name));
    const lack = TABLES.filter(x => !have.has(x));
    add(2, 'Database tables', lack.length === 0, lack.length ? `missing: ${lack.join(', ')}` : `${TABLES.length} tables`,
      'D1 > pandmonium > Console: paste schema.sql and run it (it is safe to run again).');
  } catch (e) { add(2, 'Database', false, String(e.message).slice(0, 120), 'Bind the D1 database as DB (Settings > Bindings).'); }

  let app = null;
  try {
    const r = await gh(env, 'GET', '/app', await appJwt(env));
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
    const lackE = ['workflow_run'].filter(x => !ev.has(x));
    add(1, 'App events', lackE.length === 0, lackE.length ? `not subscribed: ${lackE.join(', ')}` : 'workflow_run',
      'App settings > Permissions & events > Subscribe to events: tick Workflow run (leave Workflow job unticked to save D1/Worker quota).');
    try {
      const r = await gh(env, 'GET', '/app/hook/config', await appJwt(env));
      const want = `${String(env.CONTROLLER_URL).replace(/\/$/, '')}/webhook`;
      const ok = r.status === 200 && r.data?.url === want && r.data?.content_type === 'json' && !!r.data?.secret;
      add(1, 'Webhook settings', ok, r.status === 200 ? `URL ${r.data.url || '(none)'}, content type ${r.data.content_type}, secret ${r.data.secret ? 'set' : 'not set'}` : `GitHub answered ${r.status}`,
        `App settings > General > Webhook: Active, URL ${want}, secret = the WEBHOOK_SECRET of the Worker.`);
    } catch (e) { add(1, 'Webhook settings', null, String(e.message).slice(0, 120)); }
    try {
      const r = await gh(env, 'GET', '/app/hook/deliveries?per_page=10', await appJwt(env));
      const ds = r.status === 200 && Array.isArray(r.data) ? r.data : [];
      const last = ds[0];
      const ok = !last ? null : last.status_code >= 200 && last.status_code < 300;
      add(1, 'Last webhook delivery', ok, last ? `${last.delivered_at} ${last.event}: HTTP ${last.status_code} (${last.status})` : 'no delivery yet; installing the App on a fork sends one',
        'A 401 means WEBHOOK_SECRET differs between the App and the Worker; a 404 or 5xx means the webhook URL is wrong. App settings > Advanced shows each delivery.');
    } catch (e) { add(1, 'Last webhook delivery', null, String(e.message).slice(0, 120)); }
  }
  let own = null;
  try { own = await ownToken(env); add(1, `App installed on ${env.REPO}`, true, 'an installation token was issued'); }
  catch (e) { add(1, `App installed on ${env.REPO}`, false, String(e.message).slice(0, 120), `Install the App on ${env.REPO} (App page > Install App), "Only select repositories".`); }
  if (own) {
    const r = await gh(env, 'GET', `/repos/${env.REPO}/actions/workflows/vol-collect.yml`, own);
    add(3, 'vol-collect.yml on main', r.status === 200 && r.data?.state === 'active', r.status === 200 ? `state ${r.data.state}` : `GitHub answered ${r.status}`,
      'The workflow must be on main and enabled (Actions tab).');
    for (const v of ['VOL_APP_ID', 'VOL_CONTROLLER_URL']) {
      const x = await gh(env, 'GET', `/repos/${env.REPO}/actions/variables/${v}`, own);
      if (x.status === 200) {
        const want = v === 'VOL_APP_ID' ? String(env.APP_ID) : String(env.CONTROLLER_URL).replace(/\/$/, '');
        add(3, `Repository variable ${v}`, String(x.data.value).replace(/\/$/, '') === want, `value ${x.data.value}`, `Set it to ${want}.`);
      } else if (x.status === 404) add(3, `Repository variable ${v}`, false, 'not set', 'Settings > Secrets and variables > Actions > Variables.');
      else add(3, `Repository variable ${v}`, null, 'cannot be read by the App (it has no Variables permission); check it by hand');
    }
    add(3, 'Repository secrets VOL_APP_KEY, VOL_CONTROLLER_TOKEN', null, 'secrets cannot be read back; the first collected run shows whether they work');
  }
  const set = await getSettings(env);
  const { campaignUrl, statusUrl } = campaignUrls(env, set);
  try {
    const c = await getJson(campaignUrl, env);
    const r = c.runner || {};
    const ok = /^[0-9a-f]{40}$/.test(r.source_commit || '') && /^[0-9a-f]{40}$/.test(r.min_commit || '') && r.assignment_wus >= 1 && r.deadline_hours > 0;
    add(4, `Campaign ${c.id}`, ok, `N=${c.N}, P=${c.P}, M=${c.M}, runner: ${c.runner ? JSON.stringify(r).slice(0, 160) : 'none'}`,
      'Add the runner block to the campaign on vol/ledger (SETUP step 4).');
    if (c.runner) {
      const pin = r.check42 && /^[0-9a-f]{64}$/.test(r.check42.sha256 || '') ? r.check42 : null;
      add(4, 'check42 built once', pin ? true : null,
        pin ? `pinned ${pin.sha256.slice(0, 12)}…, ${r.parts_per_job || 4} parts per job` : 'not pinned: each fork builds check42 itself (3-10 minutes per run)',
        'Run the vol-build workflow with the source_commit, and paste the check42 block it prints into the runner block (SETUP step 5).');
    }
    const st = await getJson(statusUrl, env);
    add(4, 'Campaign status', Array.isArray(st.need0), Array.isArray(st.need0) ? `${st.need0.length} of ${st.n_wus} work units open, ${st.accepted} accepted` : 'status.json has no need0',
      'Run the transition (vol-intake) once so that status.json is written.');
  } catch (e) { add(4, 'Campaign', false, String(e.message).slice(0, 160), 'The campaign files must be on the vol/ledger branch.'); }

  const lastPass = String(set.last_pass || '');
  const every = Math.max(5, Number(set.interval_min) || DEFAULT_INTERVAL_MIN);
  const age = Date.parse(lastPass.split(' ')[0]) || 0;
  const tnow = env.CLOCK ? env.CLOCK() : Date.now();
  add(2, 'Scheduler', set.paused === '1' ? null : !!lastPass && tnow - age < (every + 10) * 60 * 1000,
    set.paused === '1' ? 'paused on this page' : lastPass ? `last pass ${lastPass}` : 'no pass yet',
    'Add the cron trigger */5 * * * * (Settings > Triggers), or press "Run the scheduler now".');
  add(6, 'Alerts', env.ALERT_WEBHOOK ? true : null, env.ALERT_WEBHOOK ? 'ALERT_WEBHOOK is set; use "Send a test alert"' : 'no ALERT_WEBHOOK: problems show only on this page');
  const fk = await rows(env, `SELECT state, COUNT(*) AS n FROM forks GROUP BY state`);
  const nActive = fk.find(x => x.state === 'active')?.n || 0;
  add(5, 'Forks', nActive > 0 ? true : null, fk.length ? fk.map(x => `${x.n} ${x.state}`).join(', ') : 'none yet',
    'Fork the repository, enable Actions in the fork, install the App on the fork. It appears here within seconds.');
  return out;
}
