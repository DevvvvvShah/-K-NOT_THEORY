// GitHub App JWT, installation tokens, API client, and fork/run operations (Layer 2).

import { REPO_RE, bytesToB64url, enc, iso, now } from '../lib/util.mjs';
import { collectable } from '../lib/alloc.mjs';
import { exec, log, one } from './db.mjs';
import { request } from './net.mjs';

export const API = 'https://api.github.com';
export const WORKFLOW_PATH = '.github/workflows/vol-run.yml';
const TOKEN_MARGIN_MS = 5 * 60 * 1000;

let keyCache = { pem: '', key: null };
let tokenCache = new Map();
let ownInstallation = null;

export function resetGithubCaches() {
  keyCache = { pem: '', key: null };
  tokenCache = new Map();
  ownInstallation = null;
}

function derLen(n) {
  if (n < 128) return [n];
  const bytes = [];
  for (let x = n; x > 0; x = Math.floor(x / 256)) bytes.unshift(x % 256);
  return [0x80 | bytes.length, ...bytes];
}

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

export async function appJwt(env) {
  const t = Math.floor(now(env) / 1000);
  const head = bytesToB64url(enc.encode(JSON.stringify({ alg: 'RS256', typ: 'JWT' })));
  const body = bytesToB64url(enc.encode(JSON.stringify({ iat: t - 60, exp: t + 540, iss: String(env.APP_ID) })));
  const sig = await crypto.subtle.sign('RSASSA-PKCS1-v1_5', await privateKey(env), enc.encode(`${head}.${body}`));
  return `${head}.${body}.${bytesToB64url(new Uint8Array(sig))}`;
}

export async function gh(env, method, path, token, body) {
  const r = await request(env, API + path, {
    method,
    headers: {
      Accept: 'application/vnd.github+json',
      Authorization: `Bearer ${token}`,
      'User-Agent': 'pandmonium-controller',
      'X-GitHub-Api-Version': '2022-11-28',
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

export async function installationToken(env, id) {
  const hit = tokenCache.get(id);
  if (hit && hit.exp - TOKEN_MARGIN_MS > now(env)) return hit.token;
  const r = await gh(env, 'POST', `/app/installations/${id}/access_tokens`, await appJwt(env));
  if (r.status !== 201 || !r.data?.token) throw new Error(`installation token for ${id}: status ${r.status}`);
  tokenCache.set(id, { token: r.data.token, exp: Date.parse(r.data.expires_at) });
  return r.data.token;
}

export async function ownToken(env) {
  if (ownInstallation === null) {
    const r = await gh(env, 'GET', `/repos/${env.REPO}/installation`, await appJwt(env));
    if (r.status !== 200 || !r.data?.id) throw new Error(`the App is not installed on ${env.REPO}: status ${r.status}`);
    ownInstallation = r.data.id;
  }
  return installationToken(env, ownInstallation);
}

export async function getJson(url, env) {
  if (env && env.APP_ID && env.APP_PRIVATE_KEY && env.REPO) {
    const m = /^https:\/\/raw\.githubusercontent\.com\/([^/]+)\/([^/]+)\/(vol\/ledger|[^/]+)\/(.+)$/.exec(String(url));
    if (m) {
      const [, owner, repo, ref, path] = m;
      try {
        const tok = await ownToken(env);
        const r = await request(env, `https://api.github.com/repos/${owner}/${repo}/contents/${path}?ref=${encodeURIComponent(ref)}`, {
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
  const r = await request(env, url, { headers: { 'User-Agent': 'pandmonium-controller' } });
  if (!r.ok) throw new Error(`${url}: status ${r.status}`);
  return r.json();
}

export async function checkFork(env, installationId, fullName) {
  if (!REPO_RE.test(fullName || '')) return { ok: false, why: 'bad repository name' };
  const r = await gh(env, 'GET', `/repos/${fullName}`, await installationToken(env, installationId));
  if (r.status !== 200 || !r.data) return { ok: false, why: `cannot read it (status ${r.status})` };
  const d = r.data;
  const isMainRepo = String(d.full_name).toLowerCase() === String(env.REPO).toLowerCase();
  if (!isMainRepo) {
    if (d.fork !== true) return { ok: false, why: 'not a fork' };
    if (!d.parent || String(d.parent.full_name).toLowerCase() !== String(env.REPO).toLowerCase()) {
      return { ok: false, why: 'not a fork of ' + env.REPO };
    }
  }
  if (d.private !== false) return { ok: false, why: 'not public' };
  return { ok: true, info: { repo: d.full_name, owner: d.owner?.login || d.full_name.split('/')[0], branch: d.default_branch || 'main' } };
}

export async function forkCurrent(env, f, minCommit) {
  if (!/^[0-9a-f]{40}$/.test(minCommit || '')) return true;
  try {
    const branch = encodeURIComponent(f.default_branch || 'main');
    const r = await gh(env, 'GET', `/repos/${f.repo}/compare/${minCommit}...${branch}`, await installationToken(env, f.installation_id));
    if (r.status !== 200) return null;
    if (!(r.data?.status === 'ahead' || r.data?.status === 'identical')) return false;
    if (String(f.repo).toLowerCase() === String(env.REPO).toLowerCase()) return true;
    const owner = f.repo.split('/')[0];
    const m = await gh(env, 'GET', `/repos/${env.REPO}/compare/main...${encodeURIComponent(owner)}:${branch}`, await ownToken(env));
    if (m.status !== 200) return true;
    return m.data?.status === 'behind' || m.data?.status === 'identical' ? true : 'own';
  } catch { return null; }
}

export async function ownerPaused(env, f) {
  try {
    const r = await gh(env, 'GET', `/repos/${f.repo}/actions/workflows/vol-run.yml`, await installationToken(env, f.installation_id));
    if (r.status !== 200) return null;
    return r.data?.state === 'disabled_manually';
  } catch { return null; }
}

export async function syncFork(env, f) {
  if (!f?.repo || String(f.repo).toLowerCase() === String(env.REPO || '').toLowerCase()) {
    return { ok: true, skipped: true };
  }
  try {
    const r = await gh(env, 'POST', `/repos/${f.repo}/merge-upstream`, await installationToken(env, f.installation_id),
      { branch: f.default_branch || 'main' });
    return { ok: r.status === 200, status: r.status, message: String(r.data?.message || '') };
  } catch (e) {
    return { ok: false, status: 0, message: String(e?.message || e) };
  }
}

export async function cancelRun(env, a) {
  if (!a.run_id) return;
  try {
    const f = await one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', a.repo);
    if (f) await gh(env, 'POST', `/repos/${a.repo}/actions/runs/${a.run_id}/cancel`, await installationToken(env, f.installation_id));
  } catch { /* run may be gone already */ }
}

export async function ensureOwnFork(env) {
  if (!env.REPO) return;
  try {
    const existing = await one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', env.REPO);
    if (existing) return;
    if (ownInstallation === null) {
      const ir = await gh(env, 'GET', `/repos/${env.REPO}/installation`, await appJwt(env));
      if (ir.status !== 200 || !ir.data?.id) return;
      ownInstallation = ir.data.id;
    }
    const tok = await installationToken(env, ownInstallation);
    const rr = await gh(env, 'GET', `/repos/${env.REPO}`, tok);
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

/** The inputs of vol-collect.  Of a range assignment only what was handed to its VMs may be accepted. */
export function collectInputs(a, runId) {
  const wus = JSON.parse(a.wus);
  const given = wus.some(x => typeof x === 'string' && x.includes(':')) ? collectable(a) : wus;
  return { fork: a.repo, run_id: String(runId), assignment: a.id, campaign: a.campaign, wus: given.join(',') };
}

export async function dispatchCollect(env, a, runId) {
  try {
    const r = await gh(env, 'POST', `/repos/${env.REPO}/actions/workflows/vol-collect.yml/dispatches`, await ownToken(env),
      { ref: 'main', inputs: collectInputs(a, runId) });
    return r.status;
  } catch { return 0; }
}
