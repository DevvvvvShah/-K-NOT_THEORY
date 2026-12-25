// GitHub App webhook handler (Layer 3).

import { dec, iso, json, now } from '../lib/util.mjs';
import { LIVE, LIVE_SQL, exec, finish, log, one, batch, q, rows, setSetting } from '../infra/db.mjs';
import { WORKFLOW_PATH, checkFork, syncFork } from '../infra/github.mjs';
import { signatureOk } from '../infra/auth.mjs';
import { fetchesLeft } from '../infra/net.mjs';
import { continuePass, runCompleted, schedule } from './scheduler.mjs';

const MAX_BODY = 1024 * 1024;
const LAST_WEBHOOK_GAP_MS = 60 * 1000;

async function registerInstallation(env, installationId, fullNames) {
  const t = iso(now(env));
  let chosen = (await one(env, 'SELECT repo FROM forks WHERE installation_id = ? AND state != ?', installationId, 'removed'))?.repo || null;
  // an installation can cover all repositories of an account: look at the one with our name first
  const ours = n => String(n).split('/')[1]?.toLowerCase() === String(env.REPO).split('/')[1]?.toLowerCase();
  for (const name of [...fullNames.filter(ours), ...fullNames.filter(n => !ours(n))]) {
    if (chosen) { await log(env, 'ignored', `${name}: the installation already serves ${chosen}`); continue; }
    if (fetchesLeft(env) < 2) { await log(env, 'ignored', `${name} and the repositories after it: too many to look at`); break; }
    const c = await checkFork(env, installationId, name);
    if (!c.ok) { await log(env, 'ignored', `${name}: ${c.why}`); continue; }
    const old = await one(env, 'SELECT installation_id, state FROM forks WHERE repo = ?', c.info.repo);
    const state = old && old.state === 'suspended' ? 'suspended' : 'active';
    await batch(env, [
      q(env, 'DELETE FROM forks WHERE repo = ? AND installation_id != ?', c.info.repo, installationId),
      q(env, `INSERT INTO forks (installation_id, repo, owner, state, created, default_branch, updated) VALUES (?, ?, ?, ?, ?, ?, ?)
              ON CONFLICT(installation_id) DO UPDATE SET repo = excluded.repo, owner = excluded.owner, state = excluded.state,
              default_branch = excluded.default_branch, updated = excluded.updated`,
        installationId, c.info.repo, c.info.owner, state, t, c.info.branch, t),
    ]);
    await log(env, 'fork', `${c.info.repo} ${state === 'active' ? 'joined' : 'is suspended'}`);
    chosen = c.info.repo;
  }
}

async function releaseFork(env, repo, why) {
  for (const a of await rows(env, `SELECT id FROM assignments WHERE repo = ? AND state IN (${LIVE_SQL})`, repo)) {
    await finish(env, a.id, 'failed', { reason: why });
  }
}

async function onInstallation(env, p) {
  const id = p.installation?.id;
  if (!Number.isInteger(id)) return;
  if (p.action === 'deleted' || p.action === 'suspend') {
    const f = await one(env, 'SELECT repo FROM forks WHERE installation_id = ?', id);
    if (f) {
      await exec(env, `UPDATE forks SET state = 'removed', updated = ? WHERE installation_id = ? AND state != 'suspended'`, iso(now(env)), id);
      await releaseFork(env, f.repo, 'the App was removed');
      await log(env, 'fork', `${f.repo} left`);
    }
  } else if (p.action === 'created' || p.action === 'unsuspend') {
    await registerInstallation(env, id, (p.repositories || []).map(r => r.full_name));
  }
}

async function onInstallationRepositories(env, p) {
  const id = p.installation?.id;
  if (!Number.isInteger(id)) return;
  for (const r of p.repositories_removed || []) {
    const f = await one(env, 'SELECT repo FROM forks WHERE installation_id = ? AND repo = ?', id, r.full_name);
    if (f) {
      await exec(env, `UPDATE forks SET state = 'removed', updated = ? WHERE installation_id = ? AND state != 'suspended'`, iso(now(env)), id);
      await releaseFork(env, f.repo, 'the repository was removed from the App');
      await log(env, 'fork', `${f.repo} left`);
    }
  }
  if ((p.repositories_added || []).length) {
    await registerInstallation(env, id, p.repositories_added.map(r => r.full_name));
  }
}

async function assignmentOfRun(env, run, repoFull) {
  const m = /^knot ([0-9a-f]{32})$/.exec(String(run.display_title || run.run_name || ''));
  if (!m) return null;
  const a = await one(env, 'SELECT * FROM assignments WHERE id = ?', m[1]);
  if (!a || String(a.repo).toLowerCase() !== String(repoFull).toLowerCase()) return null;
  return a;
}

async function onWorkflowRun(env, p, ctx) {
  const run = p.workflow_run;
  const repoFull = p.repository?.full_name || run?.repository?.full_name;
  if (!run) return;
  const wfPath = String(run.path || '').split('@')[0];
  if (repoFull === env.REPO && p.action === 'completed' && run.conclusion === 'success' &&
      (wfPath.endsWith('/vol-build.yml') || wfPath.endsWith('/vol-campaign.yml') || wfPath === 'vol-build.yml' || wfPath === 'vol-campaign.yml')) {
    await log(env, 'workflow', `${wfPath} completed; running scheduler`);
    if (ctx?.waitUntil) ctx.waitUntil(schedule(env, { event: true }));
    return;
  }
  if (wfPath !== WORKFLOW_PATH) return;
  const a = await assignmentOfRun(env, run, repoFull);
  if (!a || !LIVE.includes(a.state) || !Number.isInteger(run.id)) return;
  if (a.state === 'collecting') return;
  await exec(env, 'UPDATE assignments SET run_id = ? WHERE id = ?', run.id, a.id);
  if (p.action !== 'completed') await continuePass(env, ctx);      // GitHub says `requested` seconds after a dispatch
  if (p.action === 'in_progress') {
    await exec(env, `UPDATE assignments SET state = 'running' WHERE id = ? AND state = 'dispatched'`, a.id);
  } else if (p.action === 'completed') {
    await runCompleted(env, a, run);
    if (ctx?.waitUntil) ctx.waitUntil(schedule(env, { event: true }));
  }
}

/** workflow_job webhooks are a fast 200 no-op to eliminate high-volume D1 writes. */
async function onWorkflowJob(_env, _p) {
  return;
}

async function noteWebhook(env, event) {
  try {
    const t = now(env);
    const last = Date.parse(String((await one(env, 'SELECT v FROM settings WHERE k = ?', 'last_webhook'))?.v || '').split(' ')[0]);
    if (Number.isFinite(last) && t - last < LAST_WEBHOOK_GAP_MS) return;
    await setSetting(env, 'last_webhook', `${iso(t)} ${String(event).slice(0, 40)}`);
  } catch { /* old database */ }
}

async function onPushMain(env) {
  const list = await rows(env, `SELECT installation_id, repo, state, default_branch FROM forks WHERE state IN ('active', 'needs_sync')`);
  let synced = 0, failed = 0;
  for (const f of list) {
    if (String(f.repo).toLowerCase() === String(env.REPO || '').toLowerCase()) continue;
    if (fetchesLeft(env) < 3) break;      // a fork that is behind is synced before it gets work
    const sr = await syncFork(env, f);
    if (sr.ok) {
      synced++;
      if (f.state === 'needs_sync') {
        await exec(env, `UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE installation_id = ?`,
          iso(now(env)), f.installation_id);
      }
    } else {
      failed++;
    }
  }
  if (synced || failed) {
    await log(env, 'fork', `main push: auto-synced ${synced} fork(s)${failed ? `, ${failed} failed` : ''}`);
  }
  await schedule(env, { event: true });
}

export async function webhook(request, env, ctx) {
  const raw = new Uint8Array(await request.arrayBuffer());
  if (raw.length > MAX_BODY) return json({ error: 'too large' }, 413);
  if (!(await signatureOk(env, request.headers.get('X-Hub-Signature-256'), raw))) return json({ error: 'bad signature' }, 401);
  let p;
  try { p = JSON.parse(dec.decode(raw)); } catch { return json({ error: 'bad json' }, 400); }
  const event = request.headers.get('X-GitHub-Event');
  if (event === 'workflow_job') return json({ ok: true });
  await noteWebhook(env, event);
  const soon = () => { if (ctx?.waitUntil) ctx.waitUntil(schedule(env, { event: true })); };
  if (event === 'installation') { await onInstallation(env, p); if (p.action === 'created' || p.action === 'unsuspend') soon(); }
  else if (event === 'installation_repositories') { await onInstallationRepositories(env, p); if ((p.repositories_added || []).length) soon(); }
  else if (event === 'workflow_run') await onWorkflowRun(env, p, ctx);
  else if (event === 'push' && String(p.repository?.full_name || '').toLowerCase() === String(env.REPO || '').toLowerCase() && p.ref === 'refs/heads/main') {
    if (ctx?.waitUntil) ctx.waitUntil(onPushMain(env)); else await onPushMain(env);
  }
  return json({ ok: true });
}
