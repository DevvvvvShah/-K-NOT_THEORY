// The PanDMONium controller (FORKS.md, section 6): a Cloudflare Worker with a schedule and a D1 database.
//
// What it does. Volunteers fork the repository and install the GitHub App "PanDMONium" on their fork.
// The controller gives each fork a set of work units (an assignment), starts the fork's copy of
// vol-run.yml with that set as input, shows the live progress on the page, and starts vol-collect.yml
// in our repository when the run has ended.
//
// What it does not do. It never decides what is true. The results are verified and recorded by
// vol-collect.yml, from GitHub's artifact attestation. The state here is a schedule. If this worker
// were compromised, the worst case is wasted runs, not wrong results.
//
//   POST /webhook    GitHub App events (HMAC checked before anything is parsed)
//   POST /progress   live progress from a run (GitHub OIDC token checked)
//   POST /collected  the outcome from vol-collect.yml (bearer COLLECTOR_TOKEN)
//   GET  /status     public state for the page
//   cron             the scheduler (section 6.4)
//
// Settings: see wrangler.toml (plain values) and SETUP.md (secrets).

import { admin } from './admin.mjs';

const WORKFLOW_PATH = '.github/workflows/vol-run.yml';
const OIDC_ISSUER = 'https://token.actions.githubusercontent.com';
const JWKS_URL = `${OIDC_ISSUER}/.well-known/jwks`;
const AUDIENCE = 'knot-controller';
const API = 'https://api.github.com';
const LIVE = ['dispatched', 'running', 'collecting'];
const MAX_REQUESTS_PER_ASSIGNMENT = 5000;
const MAX_BODY = 1024 * 1024;
const PAUSE_RETRY_MS = 6 * 3600 * 1000;    // a paused fork is tried again after this long
const JWKS_TTL_MS = 3600 * 1000;
const JWKS_FORCE_GAP_MS = 60 * 1000;       // an unknown key id forces a refetch of the JWKS at most this often
const COLLECT_RETRY_MS = 20 * 60 * 1000;   // a collect that has not answered after this long is started again ...
const MAX_COLLECT_DISPATCHES = 3;          // ... at most twice (three starts in all); then the assignment fails
const MAX_COLLECT_IN_FLIGHT = 2;           // controller-side cap on simultaneous vol-collect runs
const MAX_RANGE_INTERVALS = 64;            // hard cap on intervals per range dispatch (prevents URL/input bloat)
const DEFAULT_RANGE_BOOTSTRAP_BUDGET = 10000; // Sprint 1 conservative cap before empirical throughput data exists
const STUCK_MS = 30 * 60 * 1000;           // a run that has not started, or a running one that is not heard of, after this long
const LAST_WEBHOOK_GAP_MS = 60 * 1000;     // last_webhook is written at most once a minute
const STATUS_CACHE_S = 60;                 // /status is kept this many seconds
const FINISHED_SHOWN = 20;                 // finished assignments in /status (all live ones are always shown)
const PRUNE_AFTER_MS = 6 * 3600 * 1000;    // keep finished progress/jobs for 6h so D1 stays tiny
const PRUNE_EVERY_MS = 6 * 3600 * 1000;
const MAX_DEADLINE_HOURS = 24;             // the longest deadline the operator may set
const DEFAULT_INTERVAL_MIN = 5;            // minutes between scheduler passes unless the operator sets another
const DEFAULT_TARGET_RUN_MIN = 300;        // 5h target sprint per fork (matches vol-run.yml 300m soft timeout; 0 = manual fixed WUs)
const MAX_TARGET_RUN_MIN = 300;
const DEFAULT_MAX_PARTS_PER_RUN = 2048;    // double-scheduling: fork subdivides up to 2048 parts across 20 VMs × 4 cores
const HARD_MAX_PARTS_PER_RUN = 2048;       // matches vol-run.yml assert 1 <= len(parts) <= 2048
const MAX_WUS_PER_RUN = 512;               // matches vol-run.yml IN_WUS regex (at most 512 WUs)
const CORES_PER_FORK = 80;                 // 20 matrix runners × 4 cores each
const TOKEN_MARGIN_MS = 5 * 60 * 1000;
const ID_RE = /^[0-9a-f]{32}$/;
const REPO_RE = /^[A-Za-z0-9-]{1,39}\/[A-Za-z0-9._-]{1,100}$/;

// --- small helpers ---------------------------------------------------------------------------------

const now = env => (env.CLOCK ? env.CLOCK() : Date.now());
const iso = ms => new Date(ms).toISOString().replace(/\.\d+Z$/, 'Z');
const enc = new TextEncoder();
const dec = new TextDecoder();

function json(obj, status = 200, extra = {}) {
  return new Response(JSON.stringify(obj), { status, headers: { 'Content-Type': 'application/json', ...extra } });
}

function b64urlToBytes(s) {
  const b = atob(s.replace(/-/g, '+').replace(/_/g, '/').padEnd(Math.ceil(s.length / 4) * 4, '='));
  return Uint8Array.from(b, c => c.charCodeAt(0));
}
function bytesToB64url(bytes) {
  let s = '';
  for (const b of bytes) s += String.fromCharCode(b);
  return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}
const hex = bytes => [...bytes].map(b => b.toString(16).padStart(2, '0')).join('');
function hexToBytes(h) {
  if (!/^([0-9a-f]{2})+$/i.test(h)) return null;
  return Uint8Array.from(h.match(/../g), x => parseInt(x, 16));
}
function randomId() {
  return hex(crypto.getRandomValues(new Uint8Array(16)));
}

/** Constant-time equality of two strings: compare SHA-256 digests byte by byte without early exit. */
async function sameSecret(a, b) {
  const [x, y] = await Promise.all([a, b].map(async s => new Uint8Array(await crypto.subtle.digest('SHA-256', enc.encode(s)))));
  let d = 0;
  for (let i = 0; i < x.length; i++) d |= x[i] ^ y[i];
  return d === 0;
}

// --- the database ------------------------------------------------------------------------------------

const q = (env, sql, ...args) => env.DB.prepare(sql).bind(...args);
const one = (env, sql, ...args) => q(env, sql, ...args).first();
const rows = async (env, sql, ...args) => (await q(env, sql, ...args).all()).results || [];
const exec = (env, sql, ...args) => q(env, sql, ...args).run();

/** Add a line to the log shown on the page (pruned daily to 1000 rows in prune()). Never put a secret in detail. */
async function log(env, kind, detail) {
  await exec(env, 'INSERT INTO events (t, kind, detail) VALUES (?, ?, ?)', iso(now(env)), kind, String(detail).slice(0, 300));
  if (ALERT_KINDS.has(kind)) { try { await alert(env, kind, detail); } catch { /* an alert never stops the controller */ } }
}

// Alerts: the events the operator should hear about at once are posted to ALERT_WEBHOOK (a Discord
// or Slack incoming-webhook URL, kept as a secret). At most one alert per kind every 15 minutes; the
// next one says how many were held back, so a burst of expiries is one message, not fifty.
const ALERT_KINDS = new Set(['error', 'expired', 'paused', 'refused', 'needs_sync', 'campaign_done', 'witness', 'test']);
const ALERT_GAP_MS = 15 * 60 * 1000;
export async function alert(env, kind, detail, force = false) {
  if (!env.ALERT_WEBHOOK || !/^https:\/\//.test(env.ALERT_WEBHOOK)) return false;
  const set = await getSettings(env);
  const last = Date.parse(set[`alert_at:${kind}`] || '');
  const held = Number(set[`alert_held:${kind}`] || 0);
  if (!force && Number.isFinite(last) && now(env) - last < ALERT_GAP_MS) { await setSetting(env, `alert_held:${kind}`, held + 1); return false; }
  const text = `PanDMONium ${kind}: ${String(detail).slice(0, 300)}` + (held ? ` (and ${held} more ${kind} since the last alert)` : '');
  // Discord reads "content", Slack reads "text"; each ignores the other field.
  const r = await fetch(env.ALERT_WEBHOOK, { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ content: text, text }) });
  await setSetting(env, `alert_at:${kind}`, iso(now(env)));
  await setSetting(env, `alert_held:${kind}`, '');
  return r.ok;
}

// --- operator settings (set on the /admin page, kept in the settings table) ----------------------------

/** All settings as an object of strings. A missing table (old database) reads as no settings. */
export async function getSettings(env) {
  try { return Object.fromEntries((await rows(env, 'SELECT k, v FROM settings')).map(r => [r.k, r.v])); }
  catch { return {}; }
}
export async function setSetting(env, k, v) {
  if (v === null || v === undefined || v === '') await exec(env, 'DELETE FROM settings WHERE k = ?', k);
  else await exec(env, 'INSERT INTO settings (k, v) VALUES (?, ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v', k, String(v));
}
const CAMPAIGN_ID_RE = /^[A-Za-z0-9-]{1,40}$/;
/** The campaign and status URLs. The `campaign` setting replaces the campaign id in CAMPAIGN_URL and STATUS_URL. */
export function campaignUrls(env, settings) {
  const id = settings && CAMPAIGN_ID_RE.test(settings.campaign || '') ? settings.campaign : null;
  if (!id) return { campaignUrl: env.CAMPAIGN_URL, statusUrl: env.STATUS_URL };
  return {
    campaignUrl: String(env.CAMPAIGN_URL).replace(/\/campaigns\/[^/]+\/campaign\.json$/, `/campaigns/${id}/campaign.json`),
    statusUrl: String(env.STATUS_URL).replace(/\/ledger\/[^/]+\/status\.json$/, `/ledger/${id}/status.json`),
  };
}

// --- GitHub App authentication (section 6.5) -----------------------------------------------------------

let keyCache = { pem: '', key: null };
let tokenCache = new Map();         // installation id -> {token, exp}
let ownInstallation = null;
let jwksCache = { t: 0, tried: 0, keys: null };
let statusMemo = null;              // {t, db, body}: the last /status answer, kept STATUS_CACHE_S seconds in this isolate
let indexedDbs = new WeakSet();     // D1 handles whose secondary indexes have been ensured in this isolate

/** Ensure secondary indexes and new range-counter columns exist once per isolate (idempotent). */
async function ensureIndexes(env) {
  if (!env?.DB || typeof env.DB.batch !== 'function' || indexedDbs.has(env.DB)) return;
  indexedDbs.add(env.DB);
  try {
    await env.DB.batch([
      q(env, 'CREATE INDEX IF NOT EXISTS idx_assignments_campaign_created ON assignments(campaign, created DESC)'),
      q(env, 'CREATE INDEX IF NOT EXISTS idx_assignments_repo_created ON assignments(repo, created DESC)'),
      q(env, 'CREATE INDEX IF NOT EXISTS idx_assignments_state_created ON assignments(state, created)'),
      q(env, 'CREATE INDEX IF NOT EXISTS idx_assignments_state_finished ON assignments(state, finished)'),
      q(env, 'CREATE INDEX IF NOT EXISTS idx_assignments_run_id ON assignments(run_id)'),
      q(env, 'CREATE INDEX IF NOT EXISTS idx_live_wus_assignment ON live_wus(assignment)'),
      q(env, 'DROP INDEX IF EXISTS idx_progress_state_updated'),
      q(env, 'CREATE INDEX IF NOT EXISTS idx_progress_asg_state ON progress(assignment, state)'),
      q(env, 'CREATE INDEX IF NOT EXISTS idx_forks_state ON forks(state)'),
    ]);
  } catch { /* non-fatal: tables may not exist yet on a fresh DB */ }
  for (const col of ['vms_done INTEGER DEFAULT 0', 'tasks_done INTEGER DEFAULT 0', 'nodes_done INTEGER DEFAULT 0', 'cpu_secs INTEGER DEFAULT 0']) {
    try { await exec(env, `ALTER TABLE assignments ADD COLUMN ${col}`); }
    catch { /* column already exists */ }
  }
}

/** Forget everything cached. For tests. */
export function resetCaches() {
  keyCache = { pem: '', key: null };
  tokenCache = new Map();
  ownInstallation = null;
  jwksCache = { t: 0, tried: 0, keys: null };
  statusMemo = null;
  infoMemo = null;
  creditMemo = null;
  indexedDbs = new WeakSet();
}

/** DER length field. */
function derLen(n) {
  if (n < 128) return [n];
  const bytes = [];
  for (let x = n; x > 0; x = Math.floor(x / 256)) bytes.unshift(x % 256);
  return [0x80 | bytes.length, ...bytes];
}

/** Wrap a PKCS#1 RSA private key (what GitHub gives, "BEGIN RSA PRIVATE KEY") as PKCS#8 (what WebCrypto imports). */
export function pkcs1ToPkcs8(pkcs1) {
  const version = [0x02, 0x01, 0x00];
  const rsaAlgorithm = [0x30, 0x0d, 0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01, 0x05, 0x00];
  const octets = [0x04, ...derLen(pkcs1.length), ...pkcs1];
  const inner = [...version, ...rsaAlgorithm, ...octets];
  return Uint8Array.from([0x30, ...derLen(inner.length), ...inner]);
}

async function privateKey(env) {
  const pem = String(env.APP_PRIVATE_KEY || '');
  if (keyCache.pem === pem && keyCache.key) return keyCache.key;
  const pkcs1 = pem.includes('BEGIN RSA PRIVATE KEY');
  if (!pkcs1 && !pem.includes('BEGIN PRIVATE KEY')) {
    throw new Error('APP_PRIVATE_KEY must be a PEM private key ("BEGIN PRIVATE KEY" or "BEGIN RSA PRIVATE KEY")');
  }
  let der = Uint8Array.from(atob(pem.replace(/-----[A-Z ]+-----/g, '').replace(/\s+/g, '')), c => c.charCodeAt(0));
  if (pkcs1) der = pkcs1ToPkcs8(der);
  const key = await crypto.subtle.importKey('pkcs8', der, { name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256' }, false, ['sign']);
  keyCache = { pem, key };
  return key;
}

/** The App's own JWT: RS256 over {iat: now-60, exp: now+540, iss: APP_ID}. */
export async function appJwt(env) {
  const t = Math.floor(now(env) / 1000);
  const head = bytesToB64url(enc.encode(JSON.stringify({ alg: 'RS256', typ: 'JWT' })));
  const body = bytesToB64url(enc.encode(JSON.stringify({ iat: t - 60, exp: t + 540, iss: String(env.APP_ID) })));
  const sig = await crypto.subtle.sign('RSASSA-PKCS1-v1_5', await privateKey(env), enc.encode(`${head}.${body}`));
  return `${head}.${body}.${bytesToB64url(new Uint8Array(sig))}`;
}

/** One call to the GitHub API. Returns {status, data, retryAfterMs}. Respects Retry-After / X-RateLimit-Reset. */
async function gh(method, path, token, body) {
  const r = await fetch(API + path, {
    method,
    headers: {
      Accept: 'application/vnd.github+json', Authorization: `Bearer ${token}`,
      'User-Agent': 'pandmonium-controller', 'X-GitHub-Api-Version': '2022-11-28',
      ...(body ? { 'Content-Type': 'application/json' } : {}),
    },
    body: body ? JSON.stringify(body) : undefined,
  });
  let retryAfterMs = 0;
  const ra = r.headers?.get?.('Retry-After');
  const rlReset = r.headers?.get?.('X-RateLimit-Reset');
  const rlRem = r.headers?.get?.('X-RateLimit-Remaining');
  if (ra) {
    const secs = Number(ra);
    retryAfterMs = Number.isFinite(secs) ? Math.max(0, secs * 1000) : Math.max(0, (Date.parse(ra) || 0) - Date.now());
  } else if ((r.status === 429 || (r.status === 403 && rlRem === '0')) && rlReset) {
    const ts = Number(rlReset) * 1000;
    if (Number.isFinite(ts) && ts > Date.now()) retryAfterMs = ts - Date.now();
  }
  let data = null;
  try { data = await r.json(); } catch { /* empty body */ }
  return { status: r.status, data, retryAfterMs };
}

/** An installation token, cached until 5 minutes before it expires. */
async function installationToken(env, id) {
  const hit = tokenCache.get(id);
  if (hit && hit.exp - TOKEN_MARGIN_MS > now(env)) return hit.token;
  const r = await gh('POST', `/app/installations/${id}/access_tokens`, await appJwt(env));
  if (r.status !== 201 || !r.data?.token) throw new Error(`installation token for ${id}: status ${r.status}`);
  tokenCache.set(id, { token: r.data.token, exp: Date.parse(r.data.expires_at) });
  return r.data.token;
}

/** The installation of our own repository, looked up once. */
async function ownToken(env) {
  if (ownInstallation === null) {
    const r = await gh('GET', `/repos/${env.REPO}/installation`, await appJwt(env));
    if (r.status !== 200 || !r.data?.id) throw new Error(`the App is not installed on ${env.REPO}: status ${r.status}`);
    ownInstallation = r.data.id;
  }
  return installationToken(env, ownInstallation);
}

// --- webhook (section 6.3) -----------------------------------------------------------------------------

/** True when X-Hub-Signature-256 is the HMAC-SHA256 of the raw body under WEBHOOK_SECRET. */
async function signatureOk(env, header, raw) {
  const m = /^sha256=([0-9a-f]{64})$/i.exec(header || '');
  if (!m || !env.WEBHOOK_SECRET) return false;
  const key = await crypto.subtle.importKey('raw', enc.encode(env.WEBHOOK_SECRET), { name: 'HMAC', hash: 'SHA-256' }, false, ['verify']);
  return crypto.subtle.verify('HMAC', key, hexToBytes(m[1]), raw);   // constant time
}

/** Decide whether a repository may become a fork of ours. Returns {ok, why, info}. */
async function checkFork(env, installationId, fullName) {
  if (!REPO_RE.test(fullName || '')) return { ok: false, why: 'bad repository name' };
  const r = await gh('GET', `/repos/${fullName}`, await installationToken(env, installationId));
  if (r.status !== 200 || !r.data) return { ok: false, why: `cannot read it (status ${r.status})` };
  const d = r.data;
  const isMainRepo = String(d.full_name).toLowerCase() === String(env.REPO).toLowerCase();
  if (!isMainRepo) {
    if (d.fork !== true) return { ok: false, why: 'not a fork' };
    if (!d.parent || String(d.parent.full_name).toLowerCase() !== String(env.REPO).toLowerCase()) return { ok: false, why: 'not a fork of ' + env.REPO };
  }
  if (d.private !== false) return { ok: false, why: 'not public' };
  return { ok: true, info: { repo: d.full_name, owner: d.owner?.login || d.full_name.split('/')[0], branch: d.default_branch || 'main' } };
}

/** Register the first acceptable fork among the repositories of one installation. */
async function registerInstallation(env, installationId, fullNames) {
  const t = iso(now(env));
  let chosen = (await one(env, 'SELECT repo FROM forks WHERE installation_id = ? AND state != ?', installationId, 'removed'))?.repo || null;
  for (const name of fullNames) {
    if (chosen) { await log(env, 'ignored', `${name}: the installation already serves ${chosen}`); continue; }
    const c = await checkFork(env, installationId, name);
    if (!c.ok) { await log(env, 'ignored', `${name}: ${c.why}`); continue; }
    const old = await one(env, 'SELECT installation_id, state FROM forks WHERE repo = ?', c.info.repo);
    const state = old && old.state === 'suspended' ? 'suspended' : 'active';   // a reinstall does not lift a suspension
    await env.DB.batch([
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

/** The assignments of a fork that is leaving go back to the pool. */
async function releaseFork(env, repo, why) {
  for (const a of await rows(env, `SELECT id FROM assignments WHERE repo = ? AND state IN ('dispatched','running','collecting')`, repo)) {
    await finish(env, a.id, 'failed', { reason: why });
  }
}

/** Close an assignment and immediately free its live_wus, collecting, and progress rows (D1 slimming). */
async function finish(env, id, state, outcome, extra = []) {
  await env.DB.batch([
    q(env, 'UPDATE assignments SET state = ?, outcome = ?, finished = ? WHERE id = ?', state, JSON.stringify(outcome || {}), iso(now(env)), id),
    q(env, 'DELETE FROM live_wus WHERE assignment = ?', id),
    q(env, 'DELETE FROM collecting WHERE assignment = ?', id),
    q(env, 'DELETE FROM progress WHERE assignment = ?', id),
    ...extra,
  ]);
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
  if ((p.repositories_added || []).length) await registerInstallation(env, id, p.repositories_added.map(r => r.full_name));
}

/** Find the live assignment that a workflow run belongs to, by its run name "knot <id>" and its repository. */
async function assignmentOfRun(env, run, repoFull) {
  const m = /^knot ([0-9a-f]{32})$/.exec(String(run.display_title || run.run_name || ''));
  if (!m) return null;
  const a = await one(env, 'SELECT * FROM assignments WHERE id = ?', m[1]);
  if (!a || String(a.repo).toLowerCase() !== String(repoFull).toLowerCase()) return null;
  return a;
}

/** The inputs of vol-collect.yml. `wus` lets the collector refuse a result that holds other work units
 *  than the ones we gave (a fork chooses its own workflow inputs). */
function collectInputs(a, runId) {
  return { fork: a.repo, run_id: String(runId), assignment: a.id, campaign: a.campaign, wus: JSON.parse(a.wus).join(',') };
}

/** Start vol-collect.yml for an assignment. Returns the HTTP status (0 if the call itself failed). */
async function dispatchCollect(env, a, runId) {
  try {
    const r = await gh('POST', `/repos/${env.REPO}/actions/workflows/vol-collect.yml/dispatches`, await ownToken(env),
      { ref: 'main', inputs: collectInputs(a, runId) });
    return r.status;
  } catch { return 0; }
}

/** Dispatch queued collecting assignments (dispatches = 0) up to MAX_COLLECT_IN_FLIGHT. */
async function drainCollectQueue(env) {
  const activeRow = await one(env, `SELECT COUNT(*) AS n FROM collecting WHERE dispatches > 0`);
  let inFlight = Number(activeRow?.n) || 0;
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

/** A run has ended (seen by the webhook, or by the poll of a run that looks stuck). Cancelled or failed runs
 *  without a non-expired result artifact release immediately; otherwise enqueue/start the collector. */
async function runCompleted(env, a, run) {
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

async function onWorkflowRun(env, p, ctx) {
  const run = p.workflow_run;
  const repoFull = p.repository?.full_name || run?.repository?.full_name;
  if (!run) return;
  const wfPath = String(run.path || '').split('@')[0];
  // When vol-build or vol-campaign finishes in our own repo, fan out work to ready forks immediately.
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
  if (p.action === 'in_progress') {
    await exec(env, `UPDATE assignments SET state = 'running' WHERE id = ? AND state = 'dispatched'`, a.id);
  } else if (p.action === 'completed') {
    await runCompleted(env, a, run);
    if (ctx?.waitUntil) ctx.waitUntil(schedule(env, { event: true }));
  }
}

/** workflow_job webhooks are a fast 200 no-op to eliminate high-volume D1 writes.
 *  Live job status is fetched on-demand in /admin/api/state for currently running assignments. */
async function onWorkflowJob(_env, _p) {
  return;
}

/** Write last_webhook (shown on /admin) at most once a minute. The time stored is compared first, so a
 *  burst of webhooks costs one read each and one write a minute. */
async function noteWebhook(env, event) {
  try {
    const t = now(env);
    const last = Date.parse(String((await one(env, 'SELECT v FROM settings WHERE k = ?', 'last_webhook'))?.v || '').split(' ')[0]);
    if (Number.isFinite(last) && t - last < LAST_WEBHOOK_GAP_MS) return;
    await setSetting(env, 'last_webhook', `${iso(t)} ${String(event).slice(0, 40)}`);
  } catch { /* old database */ }
}

/** Sync a fork's default branch with upstream main via GitHub's merge-upstream API. */
async function syncFork(env, f) {
  if (!f?.repo || String(f.repo).toLowerCase() === String(env.REPO || '').toLowerCase()) {
    return { ok: true, skipped: true };
  }
  try {
    const r = await gh('POST', `/repos/${f.repo}/merge-upstream`, await installationToken(env, f.installation_id),
      { branch: f.default_branch || 'main' });
    const message = String(r.data?.message || '');
    return { ok: r.status === 200, status: r.status, message };
  } catch (e) {
    return { ok: false, status: 0, message: String(e?.message || e) };
  }
}

/** Proactively sync all active/needs_sync forks when main is updated. */
async function onPushMain(env) {
  const list = await rows(env, `SELECT installation_id, repo, state, default_branch FROM forks WHERE state IN ('active', 'needs_sync')`);
  let synced = 0, failed = 0;
  for (const f of list) {
    if (String(f.repo).toLowerCase() === String(env.REPO || '').toLowerCase()) continue;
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

async function webhook(request, env, ctx) {
  const raw = new Uint8Array(await request.arrayBuffer());
  if (raw.length > MAX_BODY) return json({ error: 'too large' }, 413);
  if (!(await signatureOk(env, request.headers.get('X-Hub-Signature-256'), raw))) return json({ error: 'bad signature' }, 401);
  let p;
  try { p = JSON.parse(dec.decode(raw)); } catch { return json({ error: 'bad json' }, 400); }
  const event = request.headers.get('X-GitHub-Event');
  await noteWebhook(env, event);
  // A new fork may take work at once: run the scheduler after the answer is sent (not on the next tick).
  const soon = () => { if (ctx?.waitUntil) ctx.waitUntil(schedule(env, { event: true })); };
  if (event === 'installation') { await onInstallation(env, p); if (p.action === 'created' || p.action === 'unsuspend') soon(); }
  else if (event === 'installation_repositories') { await onInstallationRepositories(env, p); if ((p.repositories_added || []).length) soon(); }
  else if (event === 'workflow_run') await onWorkflowRun(env, p, ctx);
  else if (event === 'workflow_job') await onWorkflowJob(env, p);
  else if (event === 'push' && String(p.repository?.full_name || '').toLowerCase() === String(env.REPO || '').toLowerCase() && p.ref === 'refs/heads/main') {
    if (ctx?.waitUntil) ctx.waitUntil(onPushMain(env)); else await onPushMain(env);
  }
  return json({ ok: true });
}

// --- progress (section 4.5, 6.3) -------------------------------------------------------------------------

/** GitHub's public keys. A forced refetch (the token names a key we do not know) happens at most once
 *  every 60 seconds: anyone can send a token with a made-up key id, and no login is needed to do it. */
async function jwks(env, force) {
  const t = now(env);
  if (!force && jwksCache.keys && t - jwksCache.t < JWKS_TTL_MS) return jwksCache.keys;
  if (force && jwksCache.keys && t - jwksCache.tried < JWKS_FORCE_GAP_MS) return jwksCache.keys;
  jwksCache.tried = t;
  const r = await fetch(JWKS_URL, { headers: { 'User-Agent': 'pandmonium-controller' } });
  if (!r.ok) throw new Error(`jwks status ${r.status}`);
  jwksCache = { t, tried: t, keys: (await r.json()).keys || [] };
  return jwksCache.keys;
}

/** Verify a GitHub Actions OIDC token. Returns the claims, or null if anything is wrong. */
export async function verifyOidc(env, token) {
  const parts = String(token || '').split('.');
  if (parts.length !== 3) return null;
  let head, claims;
  try {
    head = JSON.parse(dec.decode(b64urlToBytes(parts[0])));
    claims = JSON.parse(dec.decode(b64urlToBytes(parts[1])));
  } catch { return null; }
  if (head.alg !== 'RS256' || typeof head.kid !== 'string') return null;
  let jwk = (await jwks(env, false)).find(k => k.kid === head.kid);
  if (!jwk) jwk = (await jwks(env, true)).find(k => k.kid === head.kid);   // GitHub rotates keys
  if (!jwk) return null;
  const key = await crypto.subtle.importKey('jwk', { kty: jwk.kty, n: jwk.n, e: jwk.e, alg: 'RS256', ext: true },
    { name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256' }, false, ['verify']);
  const ok = await crypto.subtle.verify('RSASSA-PKCS1-v1_5', key, b64urlToBytes(parts[2]), enc.encode(`${parts[0]}.${parts[1]}`));
  if (!ok) return null;
  const t = Math.floor(now(env) / 1000);
  const aud = Array.isArray(claims.aud) ? claims.aud : [claims.aud];
  if (claims.iss !== OIDC_ISSUER || !aud.includes(AUDIENCE)) return null;
  if (!Number.isFinite(claims.exp) || claims.exp <= t) return null;
  if (Number.isFinite(claims.nbf) && claims.nbf > t + 60) return null;
  return claims;
}

async function progress(request, env) {
  const m = /^Bearer (\S+)$/.exec(request.headers.get('Authorization') || '');
  if (!m) return json({ error: 'no token' }, 401);
  let claims = null;
  try { claims = await verifyOidc(env, m[1]); } catch { claims = null; }
  if (!claims) return json({ error: 'bad token' }, 401);
  const text = await request.text();
  if (text.length > 65536) return json({ error: 'too large' }, 413);
  let b;
  try { b = JSON.parse(text); } catch { return json({ error: 'bad json' }, 400); }
  if (!b || !ID_RE.test(String(b.assignment))) return json({ error: 'bad assignment' }, 400);
  const a = await one(env, 'SELECT * FROM assignments WHERE id = ?', b.assignment);
  if (!a) return json({ error: 'unknown assignment' }, 404);
  const repo = String(claims.repository || '').toLowerCase();
  const ref = String(claims.workflow_ref || '').toLowerCase();
  if (repo !== String(a.repo).toLowerCase()) return json({ error: 'wrong repository' }, 403);
  if (!ref.startsWith(`${repo}/${WORKFLOW_PATH}@`)) return json({ error: 'wrong workflow' }, 403);
  if (claims.runner_environment !== 'github-hosted') return json({ error: 'runner is not github-hosted' }, 403);
  if (!LIVE.includes(a.state)) return json({ error: 'assignment is not live' }, 409);
  const used = await exec(env, 'UPDATE assignments SET requests = requests + 1 WHERE id = ? AND requests < ?', a.id, MAX_REQUESTS_PER_ASSIGNMENT);
  if (!used.meta?.changes) return json({ error: 'rate limit' }, 429);

  const t = iso(now(env));
  const R = b.R;
  const num = x => (typeof x === 'number' && Number.isFinite(x) && x >= 0 ? x : null);
  const int0 = x => (typeof x === 'number' && Number.isFinite(x) && x >= 0 ? Math.floor(x) : 0);
  if (b.event === 'built') {
    await exec(env, `UPDATE assignments SET state = 'running' WHERE id = ? AND state = 'dispatched'`, a.id);
  } else if (b.event === 'vm_done') {
    // Atomic range-mode VM summary counters on assignments row: 0 writes to progress table.
    await exec(env, `UPDATE assignments SET
        vms_done = COALESCE(vms_done, 0) + 1,
        tasks_done = COALESCE(tasks_done, 0) + ?,
        nodes_done = COALESCE(nodes_done, 0) + ?,
        cpu_secs = COALESCE(cpu_secs, 0) + ?
      WHERE id = ? AND state IN ('dispatched', 'running')`,
      int0(b.tasks), int0(b.nodes), int0(b.secs), a.id);
  } else if (b.event === 'bin_done') {
    // Batched per-VM progress report: 1 HTTP call per matrix job instead of 1 per part.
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

// --- collected (section 6.3) -----------------------------------------------------------------------------

async function collected(request, env, ctx) {
  const m = /^Bearer (\S+)$/.exec(request.headers.get('Authorization') || '');
  if (!m || !env.COLLECTOR_TOKEN || !(await sameSecret(m[1], env.COLLECTOR_TOKEN))) return json({ error: 'unauthorized' }, 401);
  let b;
  try { b = JSON.parse(await request.text()); } catch { return json({ error: 'bad json' }, 400); }
  if (!b || !ID_RE.test(String(b.assignment))) return json({ error: 'bad assignment' }, 400);
  const a = await one(env, 'SELECT * FROM assignments WHERE id = ?', b.assignment);
  if (!a) return json({ error: 'unknown assignment' }, 404);
  if (!LIVE.includes(a.state)) return json({ ok: true, ignored: `assignment is ${a.state}` });
  const list = x => (Array.isArray(x) ? x.filter(Number.isInteger) : []);
  const rangesAcc = Array.isArray(b.ranges_accepted)
    ? b.ranges_accepted.filter(r => Array.isArray(r) && r.length === 2 && Number.isInteger(r[0]) && Number.isInteger(r[1]) && r[1] > r[0])
    : [];
  const tasksAcc = Number.isInteger(b.tasks_accepted) && b.tasks_accepted > 0 ? b.tasks_accepted : rangesAcc.reduce((s, [lo, hi]) => s + (hi - lo), 0);
  const outcome = { status: b.status, reason: String(b.reason || '').slice(0, 300),
    wus_accepted: list(b.wus_accepted), wus_unfinished: list(b.wus_unfinished), wus_disputed: list(b.wus_disputed),
    ...(tasksAcc > 0 || rangesAcc.length ? { tasks_accepted: tasksAcc, ranges_accepted: rangesAcc } : {}) };
  if (b.status === 'accepted') {
    const rawWus = JSON.parse(a.wus || '[]');
    const isRangeAsg = Array.isArray(rawWus) && rawWus.some(x => typeof x === 'string' && x.includes(':'));
    if (isRangeAsg) {
      // Cache recently-accepted ranges in settings so CDN lag in status.json never re-dispatches them.
      if (rangesAcc.length) {
        const setKey = `accepted_ranges:${a.campaign}`;
        const curSet = await getSettings(env);
        let prev = [];
        try { prev = parseRanges(JSON.parse(curSet[setKey] || '[]')); } catch { prev = []; }
        const merged = parseRanges([...prev, ...rangesAcc]);
        await setSetting(env, setKey, JSON.stringify(merged));
      }
      await finish(env, a.id, 'done', outcome);
      await log(env, 'collected', `${a.repo}: ${tasksAcc.toLocaleString()} task(s) recorded across ${rangesAcc.length} range(s)`);
    } else {
      // The published status.json can lag behind the ledger by minutes and would still list the accepted work
      // units as open. They are held in the `accepted` table until status.json stops listing them (see schedule()).
      // Only the work units that were accepted AND belong to this assignment are held: the others go back to the pool.
      const mine = new Set(rawWus);
      outcome.wus_accepted = outcome.wus_accepted.filter(w => mine.has(w));
      await finish(env, a.id, 'done', outcome,
        outcome.wus_accepted.map(w => q(env, 'INSERT OR IGNORE INTO accepted (campaign, wu) VALUES (?, ?)', a.campaign, w)));
      await log(env, 'collected', `${a.repo}: ${outcome.wus_accepted.length} work unit(s) recorded, ${outcome.wus_unfinished.length} unfinished`);
    }
  } else if (b.status === 'witness') {
    // Valid attested counterexample found (ok=false): quarantine, auto-pause scheduler, and alert immediately.
    await setSetting(env, 'paused', '1');
    await finish(env, a.id, 'done', outcome);
    const msg = `WITNESS QUARANTINED from ${a.repo} (assignment ${a.id.slice(0, 8)}): ${outcome.reason || 'ok=false reported'}`;
    await log(env, 'witness', msg);
    try { await alert(env, 'witness', msg, true); } catch { /* never fail /collected on alert error */ }
  } else if (b.status === 'error' && b.kind === 'stale') {
    // The fork is behind (or beside) our main. That is fixed by "Sync fork", so the fork is held as needs_sync,
    // not suspended; the scheduler checks it again at every pass.
    await finish(env, a.id, 'failed', outcome);
    await exec(env, `UPDATE forks SET state = 'needs_sync', suspended_reason = ?, updated = ? WHERE lower(repo) = lower(?) AND state IN ('active', 'paused', 'needs_sync')`,
      'out of date: press "Sync fork" on GitHub', iso(now(env)), a.repo);
    await log(env, 'needs_sync', `${a.repo}: the signed commit is not between min_commit and main (${outcome.reason.slice(0, 120)})`);
  } else if (b.status === 'refused') {
    // A refused result (bad attestation or bad content) is the fork's fault: no more work for it, and its
    // work units return to the pool.
    await finish(env, a.id, 'failed', outcome);
    await exec(env, `UPDATE forks SET state = 'suspended', suspended_reason = ?, updated = ? WHERE lower(repo) = lower(?)`,
      outcome.reason || 'result refused', iso(now(env)), a.repo);
    await log(env, 'refused', `${a.repo}: ${outcome.reason}`);
  } else {
    // Our own failure (or no result at all). The fork is not blamed; its work units return to the pool.
    await finish(env, a.id, 'failed', outcome);
    await log(env, 'error', `${a.repo}: collection failed (${outcome.reason})`);
  }
  try { await drainCollectQueue(env); } catch { /* retried on next unstick/cron */ }
  if (ctx?.waitUntil) ctx.waitUntil(schedule(env, { event: true }));
  return json({ ok: true });
}

// --- status (section 6.3) ----------------------------------------------------------------------------------

const LIVE_SQL = LIVE.map(x => `'${x}'`).join(',');

/** The answer of GET /status. Seven database reads, however many assignments are shown: the progress and
 *  the jobs of all of them are read in one query each (json_each turns the list of ids into rows). */
async function status(env) {
  const forks = await rows(env, `SELECT owner, repo, state, suspended_reason FROM forks WHERE state != 'removed' ORDER BY owner`);
  // Every live assignment, and the most recent finished ones.
  const as = await rows(env, `SELECT id, campaign, repo, wus, state, created, deadline, run_id, finished FROM assignments
                              WHERE state IN (${LIVE_SQL})
                                 OR id IN (SELECT id FROM assignments WHERE state NOT IN (${LIVE_SQL}) ORDER BY created DESC LIMIT ?)
                              ORDER BY created DESC`, FINISHED_SHOWN);
  const liveIds = as.filter(a => LIVE.includes(a.state)).map(a => a.id);
  const liveIdsJson = JSON.stringify(liveIds);
  const partRows = liveIds.length
    ? await rows(env, `SELECT assignment, R, state, seconds, nodes, updated FROM progress
                       WHERE assignment IN (SELECT value FROM json_each(?)) ORDER BY R`, liveIdsJson)
    : [];
  const jobRows = liveIds.length
    ? await rows(env, `SELECT assignment, status, COUNT(*) AS n FROM jobs
                       WHERE assignment IN (SELECT value FROM json_each(?)) GROUP BY assignment, status`, liveIdsJson)
    : [];
  const partsOfId = new Map(), jobsOfId = new Map();
  for (const p of partRows) {
    if (!partsOfId.has(p.assignment)) partsOfId.set(p.assignment, {});
    // since: when the part last changed state (for a running part, when it started), so that the page can run
    // a clock without asking again.
    partsOfId.get(p.assignment)[p.R] = { state: p.state, seconds: p.seconds, nodes: p.nodes, since: p.updated };
  }
  for (const j of jobRows) {
    if (!jobsOfId.has(j.assignment)) jobsOfId.set(j.assignment, { queued: 0, in_progress: 0, completed: 0 });
    jobsOfId.get(j.assignment)[j.status] = j.n;
  }
  const out = as.map(a => ({
    id: a.id, owner: a.repo.split('/')[0], repo: a.repo, campaign: a.campaign, run_id: a.run_id || null,
    wus: JSON.parse(a.wus), state: a.state, created: a.created, deadline: a.deadline, finished: a.finished || null,
    parts: partsOfId.get(a.id) || {}, jobs: jobsOfId.get(a.id) || { queued: 0, in_progress: 0, completed: 0 },
  }));
  const events = (await rows(env, 'SELECT t, kind, detail FROM events ORDER BY rowid DESC LIMIT 40'));
  let campaign = null, progressTotals = null;
  const set = await getSettings(env);
  try {
    const s = await getJson(campaignUrls(env, set).statusUrl, env);
    campaign = s.campaign || null;
    progressTotals = { n_wus: s.n_wus, accepted: s.accepted };
  } catch { /* the page shows the campaign progress from its own copy of status.json */ }
  const info = await campaignInfo(env, set);
  const live = out.filter(a => LIVE.includes(a.state));
  const count = st => out.reduce((n, a) => n + Object.values(a.parts).filter(p => p.state === st).length, 0);
  return {
    campaign,
    info,
    forks: forks.map(f => ({ owner: f.owner, repo: f.repo, state: f.state, need: needOf(f) })),
    assignments: out,
    events,
    totals: {
      forks: forks.length, active_forks: forks.filter(f => f.state === 'active').length,
      live_assignments: live.length,
      parts_running: live.reduce((n, a) => n + Object.values(a.parts).filter(p => p.state === 'running').length, 0),
      parts_done: count('done'), campaign: progressTotals,
      ...(await pace(env, progressTotals)),
      every_min: Math.max(5, Number(set.interval_min) || DEFAULT_INTERVAL_MIN), paused: set.paused === '1',
    },
  };
}

/** What a part of the campaign is, for the page: N, P, M, the work-unit size and the knots it tests (the targets
 *  with N < L). campaign.json changes rarely, so it is read at most every 10 minutes in this isolate. */
let infoMemo = null;   // {t, url, info}
async function campaignInfo(env, set) {
  const url = campaignUrls(env, set).campaignUrl;
  const t = now(env);
  const ttl = infoMemo && infoMemo.info !== null ? 600 * 1000 : 15 * 1000;
  if (infoMemo && infoMemo.url === url && t - infoMemo.t < ttl) return infoMemo.info;
  let info = null;
  try {
    const c = await getJson(url, env);
    info = { id: c.id, N: c.N, P: c.P, M: c.M, wu_size: c.wu_size,
      targets: (c.targets || []).filter(x => c.N < x.L).map(x => ({ name: x.name, L: x.L })) };
  } catch { info = null; }
  infoMemo = { t, url, info };
  return info;
}

/** GET /badge/<owner>.svg: a small badge with the work units recorded for a GitHub account, for a README.
 *  The count comes from the campaign's status.json (its credit table), read at most every 10 minutes. */
let creditMemo = null;   // {t, url, credit}
async function badge(env, owner) {
  const url = campaignUrls(env, await getSettings(env)).statusUrl;
  const t = now(env);
  if (!creditMemo || creditMemo.url !== url || t - creditMemo.t > 600 * 1000) {
    let credit = {};
    try { credit = (await getJson(url, env)).credit || {}; } catch { /* shown as 0 */ }
    creditMemo = { t, url, credit };
  }
  const key = Object.keys(creditMemo.credit).find(k => k.toLowerCase() === owner.toLowerCase());
  const n = key ? Number(creditMemo.credit[key]) || 0 : 0;
  const left = 'PanDMONium', right = `${n} work unit${n === 1 ? '' : 's'}`;
  const w = s2 => 10 + Math.round(s2.length * 6.6);
  const lw = w(left), rw = w(right);
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="${lw + rw}" height="20" role="img" aria-label="${left}: ${right}">`
    + `<title>${left}: ${right}</title><rect width="${lw}" height="20" fill="#333"/><rect x="${lw}" width="${rw}" height="20" fill="#0072b2"/>`
    + `<g fill="#fff" font-family="Verdana,DejaVu Sans,sans-serif" font-size="11" text-anchor="middle">`
    + `<text x="${lw / 2}" y="14">${left}</text><text x="${lw + rw / 2}" y="14">${right}</text></g></svg>`;
  return new Response(svg, { status: 200, headers: { ...CORS, 'Content-Type': 'image/svg+xml', 'Cache-Control': 'public, max-age=3600' } });
}

/** GET /status, kept for 15 seconds: in this isolate, and in the Cloudflare cache of the data centre when
 *  it is available (it is not on workers.dev). The page of every visitor polls this URL. */
async function cachedStatus(request, env, ctx) {
  const t = now(env);
  const headers = { ...CORS, 'Cache-Control': `public, max-age=${STATUS_CACHE_S}, stale-while-revalidate=300` };
  if (statusMemo && statusMemo.db === env.DB && t - statusMemo.t < STATUS_CACHE_S * 1000) return new Response(statusMemo.body, { status: 200, headers: { 'Content-Type': 'application/json', ...headers } });
  const cache = globalThis.caches?.default;
  const key = new Request(new URL('/status', request.url).toString());
  if (cache) { try { const hit = await cache.match(key); if (hit) return hit; } catch { /* no cache */ } }
  const body = JSON.stringify(await status(env));
  statusMemo = { t, db: env.DB, body };
  const res = new Response(body, { status: 200, headers: { 'Content-Type': 'application/json', ...headers } });
  if (cache) {
    const put = Promise.resolve().then(() => cache.put(key, res.clone())).catch(() => {});
    if (ctx?.waitUntil) ctx.waitUntil(put); else await put;
  }
  return res;
}

/** What a fork's owner must do before it gets work: 'sync' (the fork is older than min_commit),
 *  'actions' (Actions are off in the fork), or null.  Shown to the owner on the page. */
function needOf(f) {
  if (f.state === 'needs_sync') return /own commits/.test(f.suspended_reason || '') ? 'own' : 'sync';
  if (f.state === 'owner_paused') return 'resume';
  if (f.state === 'paused' && /actions/i.test(f.suspended_reason || '')) return 'actions';
  return null;
}

/** Work units accepted in the last 24 hours, and the hours left at that pace (null if none). */
async function pace(env, totals) {
  const r = await one(env, `SELECT COALESCE(SUM(json_array_length(wus)), 0) AS n FROM assignments WHERE state = 'done' AND finished > ?`,
    iso(now(env) - 24 * 3600 * 1000));
  const perDay = r?.n || 0;
  const left = totals && Number.isFinite(totals.n_wus) ? Math.max(0, totals.n_wus - (totals.accepted || 0)) : null;
  return { wus_per_day: perDay, eta_hours: perDay && left !== null ? Math.round((left / perDay) * 24 * 10) / 10 : null };
}

/** Is the fork's default branch at or after min_commit?  true, false, or null (could not tell). */
async function forkCurrent(env, f, minCommit) {
  if (!/^[0-9a-f]{40}$/.test(minCommit || '')) return true;
  try {
    const branch = encodeURIComponent(f.default_branch || 'main');
    const r = await gh('GET', `/repos/${f.repo}/compare/${minCommit}...${branch}`, await installationToken(env, f.installation_id));
    if (r.status !== 200) return null;
    if (!(r.data?.status === 'ahead' || r.data?.status === 'identical')) return false;
    // The main repo itself is always in the history of main.
    if (String(f.repo).toLowerCase() === String(env.REPO).toLowerCase()) return true;
    // Newer than min_commit is not enough: the branch must also be a commit of our main. A fork with commits
    // of its own runs a workflow file that vol-collect refuses, again and again. Asked of our repository
    // (cross-fork compare, base main, head owner:branch): "behind" or "identical" means the fork's branch
    // is in the history of main. If GitHub cannot tell, the fork is given work; vol-collect still checks.
    const owner = f.repo.split('/')[0];
    const m = await gh('GET', `/repos/${env.REPO}/compare/main...${encodeURIComponent(owner)}:${branch}`, await ownToken(env));
    if (m.status !== 200) return true;
    return m.data?.status === 'behind' || m.data?.status === 'identical' ? true : 'own';
  } catch { return null; }
}

/** Has the volunteer switched off the vol-run workflow in the fork (Actions, vol-run, "Disable workflow")?
 *  That is how a volunteer pauses the fork without uninstalling anything. true, false, or null (unknown). */
async function ownerPaused(env, f) {
  try {
    const r = await gh('GET', `/repos/${f.repo}/actions/workflows/vol-run.yml`, await installationToken(env, f.installation_id));
    if (r.status !== 200) return null;
    return r.data?.state === 'disabled_manually';
  } catch { return null; }
}

// --- scheduling (section 6.4) -------------------------------------------------------------------------------

async function getJson(url, env) {
  if (env && env.APP_ID && env.APP_PRIVATE_KEY && env.REPO) {
    const m = /^https:\/\/raw\.githubusercontent\.com\/([^/]+)\/([^/]+)\/(vol\/ledger|[^/]+)\/(.+)$/.exec(String(url));
    if (m) {
      const [, owner, repo, ref, path] = m;
      try {
        const tok = await ownToken(env);
        const r = await fetch(`https://api.github.com/repos/${owner}/${repo}/contents/${path}?ref=${encodeURIComponent(ref)}`, {
          headers: {
            Authorization: `Bearer ${tok}`,
            Accept: 'application/vnd.github.raw+json',
            'User-Agent': 'pandmonium-controller',
            'X-GitHub-Api-Version': '2022-11-28',
          },
        });
        if (r.status === 200) return await r.json();
      } catch { /* fall back to raw.githubusercontent.com */ }
    }
  }
  const r = await fetch(url, { headers: { 'User-Agent': 'pandmonium-controller' } });
  if (!r.ok) throw new Error(`${url}: status ${r.status}`);
  return r.json();
}

function partsOf(c, wus) {
  const out = [];
  for (const w of wus) for (let R = w * c.wu_size; R < Math.min(c.M, (w + 1) * c.wu_size); R++) out.push(R);
  return out;
}

/** [R, seconds] of recently finished parts of a campaign (capped to the latest 10 assignments / 500 rows to bound D1 reads). */
async function partCosts(env, campaign) {
  const recentIds = (await rows(env, `SELECT id FROM assignments WHERE campaign = ? AND state IN ('done','running','collecting')
                                      ORDER BY created DESC LIMIT 10`, campaign)).map(x => x.id);
  if (!recentIds.length) return [];
  const ph = recentIds.map(() => '?').join(',');
  return (await rows(env, `SELECT R, seconds AS s FROM progress
                           WHERE assignment IN (${ph}) AND state = 'done' AND seconds > 0 ORDER BY R LIMIT 500`, ...recentIds))
    .map(x => [x.R, x.s]);
}

/** The parts of an assignment, costliest first, for vol-run to pack its jobs (FORKS.md 4.2). Every part is run
 *  once, so its own cost is never known in advance. Its estimate is the time of the finished part nearest to it
 *  in R: parts with close numbers are close subtrees of the search. '' when fewer than 4 parts are known; then
 *  vol-run deals the parts round-robin. The hint only orders the parts; vol-run refuses one that changes them. */
export function orderHint(parts, costs) {
  if (!costs || costs.length < 4 || parts.length < 2) return '';
  const est = R => {
    let lo = 0, hi = costs.length - 1;
    while (lo < hi) { const mid = (lo + hi) >> 1; if (costs[mid][0] < R) lo = mid + 1; else hi = mid; }
    const a = costs[lo], b = costs[Math.max(0, lo - 1)];
    return Math.abs(a[0] - R) <= Math.abs(b[0] - R) ? a[1] : b[1];
  };
  return parts.map(R => [R, est(R)]).sort((x, y) => y[1] - x[1] || x[0] - y[0]).map(x => x[0]).join(',');
}

// --- liquid interval helpers (range mode: zero powers of 2) ------------------------------------------

export function parseRanges(raw) {
  const out = [];
  for (const item of raw || []) {
    if (Array.isArray(item) && item.length === 2) {
      const a = Number(item[0]), b = Number(item[1]);
      if (Number.isInteger(a) && Number.isInteger(b) && b > a) out.push([a, b]);
    } else if (typeof item === 'string' && item.includes(':')) {
      const [as, bs] = item.split(':');
      const a = Number(as), b = Number(bs);
      if (Number.isInteger(a) && Number.isInteger(b) && b > a) out.push([a, b]);
    }
  }
  out.sort((x, y) => x[0] - y[0] || x[1] - y[1]);
  const merged = [];
  for (const [a, b] of out) {
    if (merged.length && a <= merged[merged.length - 1][1]) {
      if (b > merged[merged.length - 1][1]) merged[merged.length - 1][1] = b;
    } else merged.push([a, b]);
  }
  return merged;
}

export function subtractRanges(base, sub) {
  const b = parseRanges(base), s = parseRanges(sub);
  if (!b.length || !s.length) return b;
  const out = [];
  let j = 0;
  for (let [lo, hi] of b) {
    while (j < s.length && s[j][1] <= lo) j++;
    let k = j;
    while (k < s.length && s[k][0] < hi) {
      if (s[k][0] > lo) out.push([lo, s[k][0]]);
      lo = Math.max(lo, s[k][1]);
      if (lo >= hi) break;
      k++;
    }
    if (lo < hi) out.push([lo, hi]);
  }
  return out;
}

export function intersectRanges(a, b) {
  const pa = parseRanges(a);
  if (!pa.length) return [];
  const pb = parseRanges(b);
  if (!pb.length) return [];
  return subtractRanges(pa, subtractRanges(pa, pb));
}

/** Hole-first range allocation: take small leftover holes whole from the front of pool before slicing
 *  large intervals, strictly capped at `maxSegments` intervals per dispatch. */
export function takeRanges(pool, want, maxSegments = MAX_RANGE_INTERVALS) {
  const norm = parseRanges(pool);
  let rem = Math.max(0, Math.floor(want));
  const cap = Math.max(1, Math.floor(maxSegments || MAX_RANGE_INTERVALS));
  const taken = [];
  const leftover = [];
  if (rem <= 0 || !norm.length) return { taken, rest: norm };

  // Pass 1: take small holes whole first (smallest first to reduce fragmentation).
  const indexed = norm.map((iv, idx) => ({ lo: iv[0], hi: iv[1], len: iv[1] - iv[0], idx }));
  const consumed = new Set();
  for (const item of indexed.slice().sort((a, b) => a.len - b.len || a.lo - b.lo)) {
    if (taken.length >= cap || rem <= 0) break;
    if (item.len <= rem) {
      taken.push([item.lo, item.hi]);
      consumed.add(item.idx);
      rem -= item.len;
    }
  }
  // Pass 2: slice remaining tasks from unconsumed intervals in ascending order.
  for (const item of indexed) {
    if (consumed.has(item.idx)) continue;
    if (rem <= 0 || taken.length >= cap) {
      leftover.push([item.lo, item.hi]);
      continue;
    }
    const take = Math.min(rem, item.len);
    taken.push([item.lo, item.lo + take]);
    rem -= take;
    if (item.lo + take < item.hi) leftover.push([item.lo + take, item.hi]);
  }
  taken.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  leftover.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  return { taken, rest: leftover };
}

/** Estimate a fork's 1.5x expected 5-hour task budget from recent completed range assignments. */
async function estimateRangeBudget(env, campaign, repo) {
  const recent = await rows(env, `SELECT repo, created, finished, outcome FROM assignments
    WHERE campaign = ? AND state = 'done' AND finished IS NOT NULL ORDER BY finished DESC LIMIT 30`, campaign);
  const computeRate = list => {
    let tasks = 0, secs = 0;
    for (const row of list) {
      let out;
      try { out = JSON.parse(row.outcome || '{}'); } catch { continue; }
      const ta = Number(out.tasks_accepted) || 0;
      const dt = (Date.parse(row.finished) - Date.parse(row.created)) / 1000;
      if (ta > 0 && Number.isFinite(dt) && dt >= 60) {
        tasks += ta;
        secs += dt;
      }
    }
    return secs > 0 ? tasks / secs : null;
  };
  const repoRate = computeRate(recent.filter(r => String(r.repo).toLowerCase() === String(repo).toLowerCase()));
  const fleetRate = repoRate ?? computeRate(recent);
  if (!(fleetRate > 0)) return DEFAULT_RANGE_BOOTSTRAP_BUDGET;
  return Math.max(1, Math.ceil(fleetRate * 5 * 3600 * 1.5));
}

/** The most work units one assignment may hold: capped at maxParts (default HARD_MAX_PARTS_PER_RUN = 2048) and MAX_WUS_PER_RUN (512). */
export function maxAssignmentWus(c, maxParts = HARD_MAX_PARTS_PER_RUN) {
  const size = Number(c && c.wu_size) >= 1 ? Number(c.wu_size) : 1;
  const cap = Math.max(1, Math.min(HARD_MAX_PARTS_PER_RUN, Math.floor(Number(maxParts) || HARD_MAX_PARTS_PER_RUN)));
  return Math.max(1, Math.min(Math.floor(cap / size), MAX_WUS_PER_RUN));
}

function medianOf(values) {
  const s = values.slice().sort((a, b) => a - b);
  const mid = Math.floor(s.length / 2);
  return s.length % 2 === 1 ? s[mid] : (s[mid - 1] + s[mid]) / 2;
}

/** Dynamically size work units per assignment to hit `targetMin` minutes across CORES_PER_FORK (80) cores,
 *  capped at `maxParts` (default 80 = 1 part per core, max 320). Applies a fair-share tail cap when remaining
 *  open WUs are smaller than `desired * activeForks`. */
export async function estimateAssignmentWus(env, campaign, wuSize, fallbackWus, targetMin, openWus, activeForks, maxParts = DEFAULT_MAX_PARTS_PER_RUN) {
  const size = Math.max(1, Number(wuSize) || 1);
  const effectiveMaxParts = Math.max(1, Math.min(HARD_MAX_PARTS_PER_RUN, Math.floor(Number(maxParts) || DEFAULT_MAX_PARTS_PER_RUN)));
  const maxWus = maxAssignmentWus({ wu_size: size }, effectiveMaxParts);
  const fb = Math.max(1, Math.min(maxWus, Math.floor(Number(fallbackWus) || 1)));
  const tMin = targetMin === undefined || targetMin === '' || targetMin === null ? DEFAULT_TARGET_RUN_MIN : Number(targetMin);
  // Strictly PK-bounded lookup: query each of the 3 most recent assignments by (assignment, state) with no ORDER BY
  // so SQLite NEVER scans historical rows of other campaigns.
  const recentIds = (await rows(env, `SELECT id FROM assignments WHERE campaign = ? AND state IN ('done','running','collecting')
    ORDER BY created DESC LIMIT 3`, campaign)).map(x => x.id);
  const samples = [];
  for (const id of recentIds) {
    if (samples.length >= 40) break;
    const need = 40 - samples.length;
    const partRows = await rows(env, `SELECT seconds AS s FROM progress
      WHERE assignment = ? AND state = 'done' AND seconds > 0 LIMIT ?`, id, need);
    for (const r of partRows) {
      const v = Number(r.s);
      if (Number.isFinite(v) && v > 0) samples.push(v);
    }
  }
  const sampleCount = samples.length;
  const medSec = sampleCount > 0 ? Math.max(0.5, medianOf(samples)) : null;

  const nForks = Math.max(0, Number(activeForks) || 0);
  const nOpen = Math.max(0, Number(openWus) || 0);

  let mode;
  let desired;
  let targetParts = null;
  if (!(tMin > 0)) {
    mode = 'manual';
    desired = fb;
  } else if (sampleCount < 4) {
    mode = 'cold-start';
    // Divide remaining open WUs evenly across active forks (capped at maxWus); vol-run's 5h soft timeout commits partial results safely.
    const fair = nOpen > 0 ? Math.ceil(nOpen / Math.max(1, nForks)) : fb;
    desired = Math.max(1, Math.min(maxWus, fair));
  } else {
    mode = 'auto';
    targetParts = (tMin * 60 * CORES_PER_FORK) / medSec;
    desired = Math.max(1, Math.min(maxWus, Math.round(targetParts / size)));
  }

  if (nForks > 1 && nOpen > 0 && nOpen < desired * nForks) {
    desired = Math.max(1, Math.ceil(nOpen / nForks));
  }
  return { wus: desired, mode, medSec, sampleCount, maxParts: effectiveMaxParts, targetParts: targetParts === null ? null : Math.round(targetParts) };
}

/** Cancel a run of a fork, if there is one. The run may be gone already. */
async function cancelRun(env, a) {
  if (!a.run_id) return;
  try {
    const f = await one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', a.repo);
    if (f) await gh('POST', `/repos/${a.repo}/actions/runs/${a.run_id}/cancel`, await installationToken(env, f.installation_id));
  } catch { /* the run may be gone already */ }
}

/**
 * Assignments that wait for something that may never come. Three cases:
 *  - dispatched, and 30 minutes later the run has not started: the assignment expires and the fork is paused
 *    ("the run did not start"; a paused fork is tried again after 6 hours);
 *  - running for more than 30 minutes: ask GitHub about the run, once per pass. If it has completed (the
 *    webhook was lost), go on as the webhook would have done;
 *  - collecting for more than 20 minutes: vol-collect is started again, at most twice; then the assignment
 *    fails with "collect did not finish" and its work units are free.
 */
async function unstick(env, t) {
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
    if (!a.since) {   // an assignment from before the table existed: its clock starts now
      await exec(env, 'INSERT OR IGNORE INTO collecting (assignment, since, dispatches) VALUES (?, ?, 1)', a.id, iso(t));
      continue;
    }
    if (a.dispatches === 0) continue; // waiting in collect queue for an in-flight slot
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

/** Periodically prune old progress/jobs rows using a monotonic `last_pruned_finished` watermark
 *  so historical finished assignments are never rescanned, and cap events strictly by rowid. */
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
  stmts.push(q(env, 'DELETE FROM events WHERE rowid NOT IN (SELECT rowid FROM events ORDER BY rowid DESC LIMIT 200)'));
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

/**
 * Give work to the forks that have none.  Safe to run twice at the same time: a work unit can only be
 * live twice (primary key of live_wus, inserted in the same batch as the assignment) and a fork can
 * only hold one live assignment (unique index). A failed batch means "someone else was faster": skip.
 * A work unit that a fork got accepted (the `accepted` table, filled by /collected) is not given out again
 * while the published status.json still lists it as open: that file can lag behind the ledger by minutes.
 *
 * opts.cron: the cron tick; it also waits for the interval. opts.event: a webhook started the pass; it
 * respects the pause only. Neither: the operator pressed a button.
 */
export async function schedule(env, opts = {}) {
  const set = await getSettings(env);
  const t = now(env);
  // From the cron or a webhook: nothing while the operator has paused the scheduler.
  if ((opts.cron || opts.event) && set.paused === '1') return { assigned: 0, skipped: 'paused' };
  // From the cron: nothing before the interval has passed.
  if (opts.cron) {
    const every = Math.max(5, Number(set.interval_min) || DEFAULT_INTERVAL_MIN);
    const last = Date.parse(String(set.last_pass || '').split(' ')[0]);
    if (Number.isFinite(last) && t - last < every * 60 * 1000 - 30 * 1000) return { assigned: 0, skipped: 'interval' };
  }
  try { await setSetting(env, 'last_pass', `${iso(t)} ${opts.cron ? 'cron' : 'manual'}`); } catch { /* old database */ }
  // A dry run (opts.dry, from the panel) sends one work unit of a small test campaign to one fork, to try the
  // whole chain: dispatch, build, run, attestation, collect, ledger. The work unit may be done already.
  const { campaignUrl, statusUrl } = campaignUrls(env, opts.campaign ? { campaign: opts.campaign } : set);
  let c, st;
  try { [c, st] = await Promise.all([getJson(campaignUrl, env), getJson(statusUrl, env)]); }
  catch (e) { await log(env, 'error', `scheduler: ${e.message}`); return { assigned: 0, error: e.message }; }
  if (!opts.dry && Array.isArray(st.need0) && !st.need0.length && !(st.need1 || []).length && !set[`done_alerted:${c.id}`]) {
    await setSetting(env, `done_alerted:${c.id}`, iso(t));
    await log(env, 'campaign_done', `campaign ${c.id} has every work unit settled (${st.accepted} accepted)`);
  }
  if (!c.runner || !Array.isArray(st.need0)) { await log(env, 'error', 'scheduler: the campaign has no runner block'); return { assigned: 0, error: 'no runner block' }; }
  // status.json has caught up with an accepted work unit once it no longer lists it as open: forget the hold.
  const heldRows = await rows(env, 'SELECT wu FROM accepted WHERE campaign = ?', c.id);
  const held = new Set(heldRows.map(x => x.wu));
  if (held.size > 0) {
    await exec(env, 'DELETE FROM accepted WHERE campaign = ? AND wu NOT IN (SELECT value FROM json_each(?))', c.id, JSON.stringify(st.need0));
  }
  // The operator may override the size of an assignment and its deadline (the campaign gives the defaults).
  const r = { ...c.runner };
  const maxParts = Number(set.max_parts_per_run) >= 1 ? Math.min(Math.floor(Number(set.max_parts_per_run)), HARD_MAX_PARTS_PER_RUN) : DEFAULT_MAX_PARTS_PER_RUN;
  if (Number(set.assignment_wus) >= 1) r.assignment_wus = Math.min(Math.floor(Number(set.assignment_wus)), maxAssignmentWus(c, HARD_MAX_PARTS_PER_RUN));
  if (Number(set.deadline_hours) > 0) r.deadline_hours = Math.min(Number(set.deadline_hours), MAX_DEADLINE_HOURS);

  // 3. Expire assignments past their deadline; cancel the run if there is one.
  for (const a of await rows(env, `SELECT id, repo, run_id FROM assignments WHERE state IN ('dispatched','running','collecting') AND deadline < ?`, iso(t))) {
    await finish(env, a.id, 'expired', { reason: 'deadline passed' });
    await log(env, 'expired', `${a.repo}: assignment ${a.id.slice(0, 8)} passed its deadline`);
    if (a.run_id) {
      try {
        const f = await one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', a.repo);
        if (f) await gh('POST', `/repos/${a.repo}/actions/runs/${a.run_id}/cancel`, await installationToken(env, f.installation_id));
      } catch { /* the run may be gone already */ }
    }
  }
  // 3b. Stuck states. A run that GitHub never started, a run that ended without a webhook, a collect that never answered.
  await unstick(env, t);
  // A system-paused fork (for example Actions were off) is tried again after a while; admin-paused forks stay paused.
  await exec(env, `UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE state = 'paused' AND COALESCE(suspended_reason, '') NOT IN ('paused by admin', 'by the operator') AND updated < ?`, iso(t), iso(t - PAUSE_RETRY_MS));

  // Ensure env.REPO itself is registered as a contributing fork if the App is already installed on it
  // (never overrides an existing row, so admin pause/suspend/budget settings are preserved).
  await ensureOwnFork(env);

  // 4. Idle forks, least recently served first (no daily run cap).
  const forks = await rows(env, `
    SELECT f.installation_id, f.repo, f.state, f.default_branch,
           (SELECT MAX(created) FROM assignments a WHERE a.repo = f.repo) AS last_served,
           (SELECT COUNT(*) FROM assignments a WHERE a.repo = f.repo AND a.created > ?) AS runs_today
    FROM forks f
    WHERE f.state IN ('active', 'needs_sync', 'owner_paused')
      AND NOT EXISTS (SELECT 1 FROM assignments a WHERE a.repo = f.repo AND a.state IN ('dispatched','running','collecting'))
    ORDER BY last_served IS NOT NULL, last_served, f.installation_id`, iso(t - 24 * 3600 * 1000));
  let assigned = 0;
  const reasons = [];
  if (!forks.length) reasons.push('no idle active forks');
  // Work units that are live in an assignment, or were accepted and are still listed open by status.json.
  // Read once per pass, not once per fork. `taken` is read again only after a batch failed, because then
  // another pass was faster.
  const isRange = c.mode === 'range' && Number(c.total_tasks) >= 1;
  const readTaken = async () => new Set((await rows(env, 'SELECT wu FROM live_wus WHERE campaign = ?', c.id)).map(x => x.wu));
  let taken = isRange ? new Set() : await readTaken();
  let freeRangePool = [];
  if (isRange) {
    const liveRangeRows = await rows(env, `SELECT wus FROM assignments WHERE campaign = ? AND state IN (${LIVE_SQL})`, c.id);
    const liveIvs = [];
    for (const row of liveRangeRows) {
      try { liveIvs.push(...parseRanges(JSON.parse(row.wus || '[]'))); } catch { /* ignore */ }
    }
    // Trim accepted_ranges:<campaign> against status.json remaining (CDN-lag guard).
    const accKey = `accepted_ranges:${c.id}`;
    let accRaw = [];
    try { accRaw = parseRanges(JSON.parse(set[accKey] || '[]')); } catch { accRaw = []; }
    const accActive = accRaw.length ? intersectRanges(accRaw, st.remaining || []) : [];
    if (accRaw.length && JSON.stringify(accActive) !== JSON.stringify(accRaw)) {
      await setSetting(env, accKey, accActive.length ? JSON.stringify(accActive) : '');
    }
    freeRangePool = subtractRanges(subtractRanges(st.remaining || [], liveIvs), accActive);
  }
  let costs = null;   // seconds of the finished parts of this campaign, read when the first fork gets work
  const useStride = !isRange && !opts.only && !opts.dry && !(Array.isArray(opts.wus) && opts.wus.length);
  const targetMin = set.target_run_minutes === undefined || set.target_run_minutes === '' ? DEFAULT_TARGET_RUN_MIN : Number(set.target_run_minutes);
  const freeOpenCount = isRange ? freeRangePool.reduce((s, [a, b]) => s + (b - a), 0) : st.need0.filter(w => !taken.has(w) && !held.has(w)).length;
  const totalActiveRow = await one(env, `SELECT COUNT(*) AS n FROM forks WHERE state IN ('active', 'needs_sync', 'owner_paused')`);
  const totalActiveForks = Math.max(forks.length, Number(totalActiveRow?.n) || 0);
  const sizing = opts.dry || isRange
    ? { wus: r.assignment_wus }
    : await estimateAssignmentWus(env, c.id, c.wu_size, r.assignment_wus, targetMin, freeOpenCount, totalActiveForks, targetMin === 0 ? HARD_MAX_PARTS_PER_RUN : maxParts);
  r.assignment_wus = sizing.wus;
  let remForks = (useStride || isRange) ? forks.length : 1;
  for (const f of forks) {
    // A manual dispatch (opts.only) serves one fork.
    if (opts.only && f.repo.toLowerCase() !== String(opts.only).toLowerCase()) continue;
    const useFairDiv = useStride || isRange;
    const strideNow = useFairDiv ? Math.max(1, remForks) : 1;
    if (useFairDiv && remForks > 0) remForks--;
    // Respect transient backoff window (429 / 5xx) before calling GitHub for this fork again.
    if (!opts.only && set[`backoff:${f.repo}`]) {
      try {
        const bo = JSON.parse(set[`backoff:${f.repo}`]);
        if (bo.until && Date.parse(bo.until) > now(env)) {
          reasons.push(`${f.repo}: backoff until ${bo.until}`);
          continue;
        }
      } catch { /* ignore malformed backoff */ }
    }
    // A fork older than min_commit would run a workflow that vol-collect refuses: ask its owner to sync it
    // (the page shows a "Sync fork" link), and check again at every pass.
    // The volunteer paused the fork by disabling the vol-run workflow: no work until it is enabled again.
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
      if (off !== false) {
        reasons.push(`${f.repo}: owner_paused`);
        continue;
      }
      await exec(env, `UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE installation_id = ?`, iso(now(env)), f.installation_id);
      await log(env, 'fork', `${f.repo} was resumed by its owner`);
      f.state = 'active';
    }
    // A fork older than min_commit, or with commits of its own, would run a workflow that vol-collect refuses:
    // ask its owner to sync it (the page shows how), and check again at every pass.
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
      if (cur !== true) {
        reasons.push(`${f.repo}: needs_sync`);
        continue;
      }
      await exec(env, `UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE installation_id = ?`, iso(now(env)), f.installation_id);
      await log(env, 'fork', `${f.repo} is synced and active again`);
    }
    let made = null;
    if (isRange) {
      const remTasks = freeRangePool.reduce((s, [a, b]) => s + (b - a), 0);
      if (remTasks <= 0) {
        reasons.push(`${f.repo}: no open tasks left`);
        continue;
      }
      const budget = await estimateRangeBudget(env, c.id, f.repo);
      const nForksNow = Math.max(1, strideNow);
      const fairShare = Math.max(1, Math.ceil(remTasks / nForksNow));
      const share = remTasks <= nForksNow * budget ? fairShare : Math.max(1, Math.min(fairShare, budget));
      const { taken: slice, rest } = takeRanges(freeRangePool, share, MAX_RANGE_INTERVALS);
      if (!slice.length) {
        reasons.push(`${f.repo}: no open tasks left`);
        continue;
      }
      const rangeTokens = slice.map(([a, b]) => `${a}:${b}`);
      const id = randomId();
      const created = iso(now(env));
      try {
        await exec(env, `INSERT INTO assignments (id, campaign, repo, wus, state, created, deadline, attempts, requests) VALUES (?, ?, ?, ?, 'dispatched', ?, ?, 1, 0)`,
          id, c.id, f.repo, JSON.stringify(rangeTokens), created, iso(now(env) + r.deadline_hours * 3600 * 1000));
        made = { id, wus: rangeTokens, tasks: slice.reduce((s, [a, b]) => s + (b - a), 0) };
        freeRangePool = rest;
      } catch (e) {
        const msg = String(e?.message || e);
        reasons.push(`${f.repo}: range insert error (${msg.slice(0, 120)})`);
      }
    } else {
      for (let attempt = 0; attempt < 3 && !made; attempt++) {
        if (attempt > 0) taken = await readTaken();
        let wus = st.need0.filter(w => !taken.has(w) && !held.has(w)).sort((x, y) => x - y);
        // A manual dispatch may name the work units; only open, free ones are given.
        if (Array.isArray(opts.wus) && opts.wus.length) { const want = new Set(opts.wus); wus = wus.filter(w => want.has(w)); }
        if (useStride && strideNow > 1) wus = wus.filter((_, i) => i % strideNow === 0);
        wus = wus.slice(0, r.assignment_wus);
        if (opts.dry) {
          const w = Number.isInteger(opts.wus?.[0]) ? opts.wus[0] : 0;
          wus = w >= 0 && w * c.wu_size < c.M && !taken.has(w) ? [w] : [];
        }
        if (!wus.length) {
          reasons.push(`${f.repo}: no open WUs left`);
          break;
        }
        const id = randomId();
        const created = iso(now(env));
        try {
          // Pack live_wus into multi-row INSERT statements (30 rows each) so 256 WUs = 10 statements in one batch.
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
            if (!/UNIQUE constraint/i.test(msg)) {
              await log(env, 'error', `${f.repo}: assignment batch failed: ${msg}`);
            }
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
      } catch (e) { return { status: 0, data: { message: e.message } }; }
    };
    let res = await send();
    if (res.status === 429 || res.status >= 500) res = await send();   // transient error: retry once
    if (res.status === 204) {
      assigned++;
      if (set[`backoff:${f.repo}`]) await setSetting(env, `backoff:${f.repo}`, '');
      if (isRange) {
        await log(env, 'dispatch', `${f.repo}: liquid slice ${made.tasks.toLocaleString()} tasks (1/${forks.length}: ${made.wus.slice(0, 4).join(',')}${made.wus.length > 4 ? ',…' : ''})`);
      } else {
        await log(env, 'dispatch', `${f.repo}: ${opts.dry ? 'dry run, campaign ' + c.id + ', ' : ''}work units ${made.wus.join(',')}`);
      }
    } else if (res.status === 429 || res.status >= 500) {
      // Transient rate-limit / server error: exponential backoff without blaming or pausing the fork permanently.
      const prev = (() => { try { return JSON.parse(set[`backoff:${f.repo}`] || '{}'); } catch { return {}; } })();
      const tries = (Number(prev.tries) || 0) + 1;
      const baseMs = Math.min(3600 * 1000, 5 * 60 * 1000 * Math.pow(2, Math.min(tries - 1, 4)));
      const waitMs = Math.max(baseMs, Number(res.retryAfterMs) || 0);
      const until = iso(now(env) + waitMs);
      await finish(env, made.id, 'failed', { reason: `transient GitHub error (${res.status}), retrying after ${until}` });
      await setSetting(env, `backoff:${f.repo}`, JSON.stringify({ tries, until }));
      reasons.push(`${f.repo}: transient ${res.status} (backoff until ${until})`);
    } else {
      // Actionable fork errors (403 Actions disabled, 409 diverged main, 404 deleted/inaccessible).
      const msg = String(res.data?.message || '');
      const why = res.status === 404
        ? `fork deleted or inaccessible (status 404): reinstall App or remove fork`
        : res.status === 409
          ? `fork main has diverged (status 409): press "Sync fork" -> "Discard commits"`
          : (res.status === 403 || /disabled|not enabled/i.test(msg))
            ? `Actions are off in the fork (status ${res.status}): enable them on its Actions tab`
            : `dispatch failed (status ${res.status}${msg ? ': ' + msg.slice(0, 100) : ''})`;
      await finish(env, made.id, 'failed', { reason: why });
      await exec(env, `UPDATE forks SET state = 'paused', suspended_reason = ?, updated = ? WHERE installation_id = ?`, why, iso(now(env)), f.installation_id);
      await log(env, 'paused', `${f.repo}: ${why}`);
      reasons.push(`${f.repo}: ${why}`);
    }
  }
  return { assigned, reasons };
}

// Auto-register the main repository (env.REPO) as a contributing fork when the App is installed on it.
// Uses INSERT OR IGNORE so any existing row (paused, suspended, custom budget) is never overwritten.
async function ensureOwnFork(env) {
  if (!env.REPO) return;
  try {
    const existing = await one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', env.REPO);
    if (existing) return;
    if (ownInstallation === null) {
      const ir = await gh('GET', `/repos/${env.REPO}/installation`, await appJwt(env));
      if (ir.status !== 200 || !ir.data?.id) return;
      ownInstallation = ir.data.id;
    }
    const tok = await installationToken(env, ownInstallation);
    const rr = await gh('GET', `/repos/${env.REPO}`, tok);
    if (rr.status !== 200 || !rr.data?.full_name || rr.data.private !== false) return;
    const t = iso(now(env));
    const repo = rr.data.full_name;
    const owner = rr.data.owner?.login || repo.split('/')[0];
    const branch = rr.data.default_branch || 'main';
    await exec(env, `INSERT OR IGNORE INTO forks (installation_id, repo, owner, state, created, default_branch, updated)
                     VALUES (?, ?, ?, 'active', ?, ?, ?)`, ownInstallation, repo, owner, t, branch, t);
    const added = await one(env, 'SELECT state FROM forks WHERE installation_id = ? AND lower(repo) = lower(?)', ownInstallation, repo);
    if (added) await log(env, 'fork', `${repo} joined (main repo)`);
  } catch { /* non-fatal */ }
}

// The helpers that the /admin routes (admin.mjs) use.
const H = { gh, appJwt, installationToken, ownToken, checkFork, finish, log, rows, one, exec, iso, now, json, schedule,
  getSettings, setSetting, campaignUrls, getJson, CAMPAIGN_ID_RE, LIVE, alert, forkCurrent, syncFork, collectInputs, maxAssignmentWus,
  estimateAssignmentWus, MAX_DEADLINE_HOURS, DEFAULT_INTERVAL_MIN, DEFAULT_TARGET_RUN_MIN, MAX_TARGET_RUN_MIN,
  DEFAULT_MAX_PARTS_PER_RUN, HARD_MAX_PARTS_PER_RUN };

// --- entry points -------------------------------------------------------------------------------------------

const CORS = { 'Access-Control-Allow-Origin': '*', 'Access-Control-Allow-Methods': 'GET, OPTIONS', 'Access-Control-Allow-Headers': 'Content-Type' };

export default {
  async fetch(request, env, ctx) {
    const { pathname } = new URL(request.url);
    try {
      if (request.method === 'OPTIONS') return new Response(null, { status: 204, headers: CORS });
      if (pathname === '/admin' || pathname.startsWith('/admin/')) {
        await ensureIndexes(env);
        return await admin(request, env, H);
      }
      if (pathname === '/status' && request.method === 'GET') {
        return await cachedStatus(request, env, ctx);
      }
      const b = /^\/badge\/([A-Za-z0-9-]{1,39})\.svg$/.exec(pathname);
      if (b && request.method === 'GET') return await badge(env, b[1]);
      if (request.method !== 'POST') return json({ error: 'not found' }, 404);
      if (pathname === '/webhook') { await ensureIndexes(env); return await webhook(request, env, ctx); }
      if (pathname === '/progress') return await progress(request, env);
      if (pathname === '/collected') return await collected(request, env, ctx);
      return json({ error: 'not found' }, 404);
    } catch (e) {
      console.error('controller error:', e && e.message);   // the message never holds a token
      return json({ error: 'internal error' }, 500);
    }
  },
  async scheduled(_event, env, ctx) {
    ctx.waitUntil((async () => {
      await ensureIndexes(env);
      try { await prune(env); } catch (e) { console.error('prune failed:', e && e.message); }
      await schedule(env, { cron: true });
    })());
  },
};
