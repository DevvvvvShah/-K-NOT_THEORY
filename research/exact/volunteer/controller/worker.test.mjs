// node --test research/exact/volunteer/controller/worker.test.mjs
// GitHub is a fake fetch, D1 is a real SQLite database (node:sqlite) behind the D1 interface,
// and the OIDC tokens are signed with a key generated here and published in a fake JWKS.
import { test, beforeEach } from 'node:test';
import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs';
import { DatabaseSync } from 'node:sqlite';
// BUNDLE=1 runs the same tests against the one-file bundle that is pasted into Cloudflare.
const mod = await import(process.env.BUNDLE ? './dist/pandmonium-worker.mjs' : './worker.mjs');
const { default: worker, resetCaches, schedule, pkcs1ToPkcs8, campaignUrls, alert, orderHint, parseRanges } = mod;
const { resetAdminCaches } = process.env.BUNDLE ? mod : await import('./admin/index.mjs');

const SCHEMA = fs.readFileSync(new URL('./schema.sql', import.meta.url), 'utf8');
const T0 = Date.parse('2026-12-02T12:00:00Z');
const REPO = 'chai314/-K-NOT_THEORY';
const CONTROLLER = 'https://pandmonium-controller.example.workers.dev';

// --- fake D1 -------------------------------------------------------------------------------------

class Stmt {
  constructor(db, sql, args = []) { this.db = db; this.sql = sql; this.args = args; }
  bind(...args) { return new Stmt(this.db, this.sql, args); }
  async first() { const r = this.db.prepare(this.sql).get(...this.args); return r ? { ...r } : null; }
  async all() { return { results: this.db.prepare(this.sql).all(...this.args).map(r => ({ ...r })) }; }
  async run() { const r = this.db.prepare(this.sql).run(...this.args); return { success: true, meta: { changes: r.changes } }; }
}
function fakeD1() {
  const db = new DatabaseSync(':memory:');
  db.exec(SCHEMA);
  return {
    raw: db,
    prepare: sql => new Stmt(db, sql),
    async batch(stmts) {   // one transaction: all or nothing, as in D1
      db.exec('BEGIN');
      try {
        const out = stmts.map(s => (/^\s*SELECT/i.test(s.sql)
          ? { results: s.db.prepare(s.sql).all(...s.args).map(r => ({ ...r })), meta: { changes: 0 } }
          : { results: [], meta: { changes: Number(s.db.prepare(s.sql).run(...s.args).changes) } }));
        db.exec('COMMIT');
        return out;
      }
      catch (e) { db.exec('ROLLBACK'); throw e; }
    },
  };
}

// --- keys ----------------------------------------------------------------------------------------

const subtle = globalThis.crypto.subtle;
const RSA = { name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256', modulusLength: 2048, publicExponent: new Uint8Array([1, 0, 1]) };
const genKey = () => subtle.generateKey(RSA, true, ['sign', 'verify']);
const appKey = await genKey();       // the App's key: the controller signs its App JWT with it
const oidcKey = await genKey();      // the key GitHub's OIDC service would sign with; its public half is the fake JWKS
const otherKey = await genKey();     // a key that is not in the JWKS
const KID = 'test-kid-1';
const jwks = { keys: [{ ...(await subtle.exportKey('jwk', oidcKey.publicKey)), kid: KID, use: 'sig', alg: 'RS256' }] };
const b64u = b => Buffer.from(b).toString('base64url');
const pkcs8Pem = async key => {
  const b64 = Buffer.from(await subtle.exportKey('pkcs8', key)).toString('base64').match(/.{1,64}/g).join('\n');
  return `-----BEGIN PRIVATE KEY-----\n${b64}\n-----END PRIVATE KEY-----\n`;
};
const APP_PEM = await pkcs8Pem(appKey.privateKey);

async function oidc(over = {}, key = oidcKey.privateKey) {
  const t = Math.floor(T0 / 1000);
  const claims = {
    iss: 'https://token.actions.githubusercontent.com', aud: 'knot-controller', iat: t - 10, exp: t + 600,
    repository: 'alice/-K-NOT_THEORY', workflow_ref: 'alice/-K-NOT_THEORY/.github/workflows/vol-run.yml@refs/heads/main',
    runner_environment: 'github-hosted', ...over,
  };
  const head = b64u(JSON.stringify({ alg: 'RS256', typ: 'JWT', kid: KID }));
  const body = b64u(JSON.stringify(claims));
  const sig = await subtle.sign('RSASSA-PKCS1-v1_5', key, Buffer.from(`${head}.${body}`));
  return `${head}.${body}.${b64u(new Uint8Array(sig))}`;
}

// --- fake GitHub -----------------------------------------------------------------------------------

const CAMPAIGN = { id: 'C', M: 256, wu_size: 8, runner: { source_commit: 'a'.repeat(40), max_jobs: 20, assignment_wus: 3, deadline_hours: 6 } };
const STATUS = { campaign: 'C', n_wus: 32, accepted: 0, need0: Array.from({ length: 32 }, (_, i) => i), need1: [], disputed: [], credit: {} };

function repoInfo(name, over = {}) {
  return { full_name: name, owner: { login: name.split('/')[0] }, fork: true, private: false, parent: { full_name: REPO }, default_branch: 'main', ...over };
}

let env, gh;
function makeGitHub() {
  const g = {
    calls: [], repos: {}, dispatchStatus: 204, dispatchSeq: [], collectStatus: 204, runs: {}, status: structuredClone(STATUS), campaign: structuredClone(CAMPAIGN), jwksCalls: 0,
  };
  globalThis.fetch = async (url, init = {}) => {
    const u = String(url);
    const method = init.method || 'GET';
    const body = init.body ? JSON.parse(init.body) : undefined;
    g.calls.push({ method, url: u, body, auth: init.headers?.Authorization });
    const reply = (obj, status = 200) => new Response(obj === null ? null : JSON.stringify(obj), { status });
    if (u === env.CAMPAIGN_URL) return reply(g.campaign);
    if (u === env.STATUS_URL) return reply(g.status);
    if (u === 'https://token.actions.githubusercontent.com/.well-known/jwks') { g.jwksCalls++; return reply(jwks); }
    let m;
    if ((m = /\/app\/installations\/(\d+)\/access_tokens$/.exec(u))) return reply({ token: `ghs_token_${m[1]}`, expires_at: new Date(T0 + 3600e3).toISOString() }, 201);
    if (u === `https://api.github.com/repos/${REPO}/installation`) return reply({ id: 1 });
    if (/\/dispatches$/.test(u) && /vol-collect/.test(u)) return g.collectStatus === 204 ? reply(null, 204) : reply({ message: 'no' }, g.collectStatus);
    if (/\/dispatches$/.test(u)) {
      const st = g.dispatchSeq.length ? g.dispatchSeq.shift() : g.dispatchStatus;   // dispatchSeq: answers to use first, one per call
      return st === 204 ? reply(null, 204) : reply({ message: 'Actions are disabled' }, st);
    }
    if ((m = /^https:\/\/api\.github\.com\/repos\/([^/]+\/[^/]+)\/actions\/runs\/(\d+)$/.exec(u))) {
      const r = g.runs[`${m[1]}#${m[2]}`];
      return r ? reply(r) : reply({ message: 'Not Found' }, 404);
    }
    if (/\/cancel$/.test(u)) return reply({}, 202);
    if (/\/artifacts\?name=result/.test(u)) return reply({ total_count: 0, artifacts: [] });
    if ((m = /^https:\/\/api\.github\.com\/repos\/([^/]+\/[^/]+)$/.exec(u))) {
      const r = g.repos[m[1]];
      return r ? reply(r) : reply({ message: 'Not Found' }, 404);
    }
    return reply({ message: 'unexpected ' + u }, 500);
  };
  return g;
}

beforeEach(() => {
  resetCaches();
  const db = fakeD1();
  // Legacy unit tests expect fixed CAMPAIGN.runner.assignment_wus (3); dynamic 5h sizing is tested explicitly below.
  db.raw.prepare(`INSERT INTO settings (k, v) VALUES ('target_run_minutes', '0')`).run();
  env = {
    DB: db, REPO, CAMPAIGN_URL: 'https://raw.example/campaign.json', STATUS_URL: 'https://raw.example/status.json',
    CONTROLLER_URL: CONTROLLER, APP_ID: '12345', WEBHOOK_SECRET: 'whsec', COLLECTOR_TOKEN: 'collector-secret',
    APP_PRIVATE_KEY: APP_PEM, CLOCK: () => T0,
  };
  gh = makeGitHub();
});

// --- helpers -----------------------------------------------------------------------------------------

const sign = body => 'sha256=' + crypto.createHmac('sha256', env.WEBHOOK_SECRET).update(body).digest('hex');
function hook(event, payload, { signature, raw } = {}) {
  const body = raw ?? JSON.stringify(payload);
  const headers = { 'X-GitHub-Event': event, 'Content-Type': 'application/json' };
  if (signature !== null) headers['X-Hub-Signature-256'] = signature ?? sign(body);
  return worker.fetch(new Request('https://c.example/webhook', { method: 'POST', headers, body }), env, undefined);
}
const installed = (id, names, action = 'created') => ({ action, installation: { id }, repositories: names.map(full_name => ({ full_name })) });
const all = sql => env.DB.raw.prepare(sql).all().map(r => ({ ...r }));
const forks = () => all('SELECT installation_id, repo, state, suspended_reason FROM forks ORDER BY installation_id');
async function addFork(id, name) {
  gh.repos[name] = repoInfo(name);
  const r = await hook('installation', installed(id, [name]));
  assert.equal(r.status, 200);
}
const events = () => all('SELECT kind, detail FROM events ORDER BY rowid');

// --- webhook signature ---------------------------------------------------------------------------------

test('webhook: a good signature is accepted', async () => {
  assert.equal((await hook('ping', { zen: 'x' })).status, 200);
});

test('webhook: a bad signature is refused and nothing is parsed or stored', async () => {
  gh.repos['alice/-K-NOT_THEORY'] = repoInfo('alice/-K-NOT_THEORY');
  const bad = 'sha256=' + '0'.repeat(64);
  assert.equal((await hook('installation', installed(7, ['alice/-K-NOT_THEORY']), { signature: bad })).status, 401);
  assert.equal(forks().length, 0);
  assert.equal(gh.calls.length, 0);
});

test('webhook: a missing or malformed signature is refused, also with a body that is not JSON', async () => {
  assert.equal((await hook('ping', {}, { signature: null })).status, 401);
  assert.equal((await hook('ping', {}, { signature: 'sha256=zz' })).status, 401);
  assert.equal((await hook('ping', {}, { signature: 'abc' })).status, 401);
  assert.equal((await hook('ping', null, { raw: '{not json', signature: 'sha256=' + '1'.repeat(64) })).status, 401);
  assert.equal((await hook('ping', null, { raw: '{not json' })).status, 400);   // signed, so it is parsed
});

// --- fork acceptance -----------------------------------------------------------------------------------

test('a public fork of our repository is accepted', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.deepEqual(forks(), [{ installation_id: 7, repo: 'alice/-K-NOT_THEORY', state: 'active', suspended_reason: null }]);
  assert.equal(all('SELECT owner FROM forks')[0].owner, 'alice');
});

test('a repository that is not a fork is ignored', async () => {
  gh.repos['bob/stuff'] = repoInfo('bob/stuff', { fork: false, parent: undefined });
  await hook('installation', installed(8, ['bob/stuff']));
  assert.equal(forks().length, 0);
  assert.match(events().at(-1).detail, /not a fork/);
});

test('a fork of another repository is ignored', async () => {
  gh.repos['bob/other'] = repoInfo('bob/other', { parent: { full_name: 'someone/else' } });
  await hook('installation', installed(8, ['bob/other']));
  assert.equal(forks().length, 0);
});

test('a private fork is ignored', async () => {
  gh.repos['bob/-K-NOT_THEORY'] = repoInfo('bob/-K-NOT_THEORY', { private: true });
  await hook('installation', installed(8, ['bob/-K-NOT_THEORY']));
  assert.equal(forks().length, 0);
  assert.match(events().at(-1).detail, /not public/);
});

test('an installation with several repositories uses the first fork and lists the others as ignored', async () => {
  gh.repos['bob/notes'] = repoInfo('bob/notes', { fork: false });
  gh.repos['bob/-K-NOT_THEORY'] = repoInfo('bob/-K-NOT_THEORY');
  gh.repos['bob/second'] = repoInfo('bob/second');
  await hook('installation', installed(9, ['bob/notes', 'bob/-K-NOT_THEORY', 'bob/second']));
  assert.deepEqual(forks().map(f => f.repo), ['bob/-K-NOT_THEORY']);
  assert.ok(events().some(e => e.kind === 'ignored' && /bob\/second/.test(e.detail)));
  assert.ok(events().some(e => e.kind === 'ignored' && /bob\/notes/.test(e.detail)));
});

test('removing the installation marks the fork removed and its live assignment fails', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  assert.equal(all(`SELECT * FROM assignments WHERE state = 'dispatched'`).length, 1);
  await hook('installation', installed(7, [], 'deleted'));
  assert.equal(forks()[0].state, 'removed');
  assert.equal(all(`SELECT * FROM assignments WHERE state = 'failed'`).length, 1);
  assert.equal(all('SELECT * FROM live_wus').length, 0);
});

test('a reinstall does not lift a suspension', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  env.DB.raw.exec(`UPDATE forks SET state = 'suspended'`);
  await hook('installation', installed(7, [], 'deleted'));
  await addFork(8, 'alice/-K-NOT_THEORY');
  assert.equal(forks().find(f => f.installation_id === 8).state, 'suspended');
});

// --- scheduling -------------------------------------------------------------------------------------------

test('dispatch: the workflow is started on the fork with the right inputs', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  const r = await schedule(env);
  assert.equal(r.assigned, 1);
  const d = gh.calls.find(c => /alice\/-K-NOT_THEORY\/actions\/workflows\/vol-run.yml\/dispatches/.test(c.url));
  assert.equal(d.body.ref, 'main');
  assert.deepEqual(d.body.inputs.wus, '0,1,2');
  assert.equal(d.body.inputs.campaign, 'C');
  assert.equal(d.body.inputs.controller, CONTROLLER);
  assert.match(d.body.inputs.assignment, /^[0-9a-f]{32}$/);
  assert.equal(d.auth, 'Bearer ghs_token_7');
  assert.equal(all('SELECT * FROM progress').length, 0);    // progress rows are upserted lazily (no pending pre-insert bomb)
});

test('a PKCS#1 key (as GitHub gives it) is accepted: it is wrapped as PKCS#8', async () => {
  const { privateKey } = crypto.generateKeyPairSync('rsa', { modulusLength: 2048 });
  const pkcs1 = privateKey.export({ type: 'pkcs1', format: 'der' });
  const pkcs8 = privateKey.export({ type: 'pkcs8', format: 'der' });
  assert.deepEqual(Buffer.from(pkcs1ToPkcs8(pkcs1)), Buffer.from(pkcs8));   // byte for byte what openssl pkcs8 -topk8 gives
  env.APP_PRIVATE_KEY = privateKey.export({ type: 'pkcs1', format: 'pem' });
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.equal(forks().length, 1);
});

test('the App JWT is RS256, verifies with the public key, has iss = APP_ID and a 10 minute window', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  const call = gh.calls.find(c => /access_tokens$/.test(c.url));
  const [h, b, s] = call.auth.replace('Bearer ', '').split('.');
  assert.equal(JSON.parse(Buffer.from(h, 'base64url')).alg, 'RS256');
  assert.ok(await subtle.verify('RSASSA-PKCS1-v1_5', appKey.publicKey, Buffer.from(s, 'base64url'), Buffer.from(`${h}.${b}`)));
  assert.ok(!(await subtle.verify('RSASSA-PKCS1-v1_5', otherKey.publicKey, Buffer.from(s, 'base64url'), Buffer.from(`${h}.${b}`))));
  const claims = JSON.parse(Buffer.from(b, 'base64url'));
  assert.equal(claims.iss, '12345');
  assert.equal(claims.iat, T0 / 1000 - 60);
  assert.equal(claims.exp, T0 / 1000 + 540);
});

test('two cron runs at the same time give disjoint work units', async () => {
  for (let i = 1; i <= 6; i++) await addFork(i, `u${i}/-K-NOT_THEORY`);
  await Promise.all([schedule(env), schedule(env)]);
  const as = all(`SELECT repo, wus FROM assignments`);
  const wus = as.flatMap(a => JSON.parse(a.wus));
  assert.equal(new Set(wus).size, wus.length, 'a work unit is in two assignments');
  assert.equal(new Set(as.map(a => a.repo)).size, as.length, 'a fork has two assignments');
  assert.equal(as.length, 6);
  assert.equal(all('SELECT * FROM live_wus').length, wus.length);
});

test('queue: each pass serves the first campaign with open tasks', async () => {
  const at = id => ({ c: env.CAMPAIGN_URL.replace('/x/campaigns/C/', `/x/campaigns/${id}/`), s: env.STATUS_URL.replace('/x/ledger/C/', `/x/ledger/${id}/`) });
  env.CAMPAIGN_URL = 'https://raw.example/x/campaigns/C/campaign.json';
  env.STATUS_URL = 'https://raw.example/x/ledger/C/status.json';
  const left = { A: [], B: [[0, 100]], D: [[0, 100]] };
  const inner = globalThis.fetch;
  globalThis.fetch = async (url, init) => {
    for (const id of Object.keys(left)) {
      if (String(url) === at(id).c) return new Response(JSON.stringify({ ...CAMPAIGN, id, mode: 'range', total_tasks: 100 }));
      if (String(url) === at(id).s) return new Response(JSON.stringify({ campaign: id, mode: 'range', total_tasks: 100, remaining: left[id], need0: [] }));
    }
    return inner(url, init);
  };
  env.DB.raw.prepare(`INSERT INTO settings (k, v) VALUES ('queue', 'A,B,D'), ('campaign', 'A')`).run();
  await addFork(1, 'u1/-K-NOT_THEORY');
  await schedule(env);
  assert.deepEqual(all('SELECT campaign FROM assignments'), [{ campaign: 'B' }]);   // A is finished
  assert.equal(all(`SELECT v FROM settings WHERE k = 'campaign'`)[0].v, 'B');
  // when every task of B is held by a run that has not started, a second fork gets the next length
  env.DB.raw.prepare(`UPDATE assignments SET wus = '["0:100"]'`).run();
  await addFork(2, 'u2/-K-NOT_THEORY');
  await schedule(env);
  assert.deepEqual(all('SELECT campaign FROM assignments ORDER BY campaign'), [{ campaign: 'B' }, { campaign: 'D' }]);
});

// A fake D1 whose reads give way to other tasks, so that two passes read the same state before either writes.
function interleave() {
  const slow = () => new Promise(r => setImmediate(r));
  const orig = env.DB.prepare;
  env.DB.prepare = sql => {
    const s = orig(sql);
    const all_ = s.all.bind(s);
    s.bind = (...args) => { const b = Stmt.prototype.bind.call(s, ...args); b.all = async () => { await slow(); return Stmt.prototype.all.call(b); }; return b; };
    return s;
  };
}

test('interleaved passes: both read the same free work units, the second batch fails as a whole and is skipped or retried', async () => {
  gh.status.need0 = [0, 1, 2, 3, 4, 5];
  gh.campaign.runner.assignment_wus = 3;
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  interleave();
  await Promise.all([schedule(env), schedule(env)]);
  const as = all('SELECT repo, wus FROM assignments');
  const wus = as.flatMap(a => JSON.parse(a.wus)).sort();
  assert.deepEqual(wus, [0, 1, 2, 3, 4, 5]);               // no work unit twice, none lost
  assert.equal(new Set(as.map(a => a.repo)).size, as.length);
  assert.equal(all('SELECT * FROM live_wus').length, 6);
  // a batch with one duplicate work unit inserts nothing at all
  const before = all('SELECT * FROM assignments').length;
  await assert.rejects(env.DB.batch([
    env.DB.prepare(`INSERT INTO assignments (id, campaign, repo, wus, state) VALUES ('z', 'C', 'carol/x', '[]', 'dispatched')`),
    env.DB.prepare(`INSERT INTO live_wus (campaign, wu, assignment) VALUES ('C', 99, 'z')`),
    env.DB.prepare(`INSERT INTO live_wus (campaign, wu, assignment) VALUES ('C', 0, 'z')`),
  ]));
  assert.equal(all('SELECT * FROM assignments').length, before);
  assert.equal(all('SELECT * FROM live_wus WHERE wu = 99').length, 0);
});

test('a webhook-triggered pass and the cron pass at the same time do not share work units', async () => {
  gh.status.need0 = [0, 1, 2, 3, 4, 5, 6, 7, 8];
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  await addFork(9, 'carol/-K-NOT_THEORY');
  await schedule(env);                                           // alice, bob and carol hold work units 0-8
  const id = all(`SELECT id FROM assignments WHERE repo = 'alice/-K-NOT_THEORY'`)[0].id;
  gh.status.need0 = [0, 1, 2, 9, 10, 11, 12, 13, 14];          // alice's units are free again once her run ends
  interleave();
  const waiting = [];
  const body = JSON.stringify(runEvent('completed', id, { conclusion: 'cancelled' }));
  const webhookPass = worker.fetch(new Request('https://c.example/webhook', {
    method: 'POST', body, headers: { 'X-Hub-Signature-256': sign(body), 'X-GitHub-Event': 'workflow_run' } }), env, { waitUntil: p => waiting.push(p) });
  await Promise.all([webhookPass, schedule(env)]);
  await Promise.all(waiting);
  const wus = all(`SELECT wus FROM assignments WHERE state IN ('dispatched','running','collecting')`).flatMap(a => JSON.parse(a.wus));
  assert.equal(new Set(wus).size, wus.length, 'a work unit is in two live assignments');
  assert.equal(all('SELECT * FROM live_wus').length, wus.length);
});

test('the database itself refuses a work unit in two live assignments and a second live assignment of a fork', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  assert.throws(() => env.DB.raw.exec(`INSERT INTO live_wus (campaign, wu, assignment) VALUES ('C', 0, 'x')`));
  assert.throws(() => env.DB.raw.exec(`INSERT INTO assignments (id, campaign, repo, wus, state) VALUES ('y', 'C', 'alice/-K-NOT_THEORY', '[]', 'running')`));
});

test('work units are taken lowest first and settled ones are never given out', async () => {
  gh.status.need0 = [5, 9, 3, 12, 20];
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  assert.deepEqual(JSON.parse(all('SELECT wus FROM assignments')[0].wus), [3, 5, 9]);
});

test('need1 and disputed work units are not assigned', async () => {
  gh.status.need0 = [];
  gh.status.need1 = [[4, 'bob']];
  gh.status.disputed = [6];
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.equal((await schedule(env)).assigned, 0);
  assert.equal(all('SELECT * FROM assignments').length, 0);
});

test('a fork with a live assignment gets no second one, and there is no daily budget cap', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  assert.equal((await schedule(env)).assigned, 0);
  env.DB.raw.exec(`UPDATE assignments SET state = 'done'`);
  env.DB.raw.exec(`UPDATE forks SET budget_runs_per_day = 1`);
  assert.equal((await schedule(env)).assigned, 1);
});

test('the fork served least recently comes first', async () => {
  gh.status.need0 = [0, 1, 2];
  gh.campaign.runner.assignment_wus = 3;
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  env.DB.raw.exec(`INSERT INTO assignments (id, campaign, repo, wus, state, created, deadline) VALUES ('old', 'C', 'alice/-K-NOT_THEORY', '[]', 'done', '2026-12-02T08:00:00Z', 'x')`);
  await schedule(env);
  const created = all(`SELECT repo, wus FROM assignments WHERE id != 'old'`);
  assert.deepEqual(created.map(a => a.repo), ['bob/-K-NOT_THEORY', 'alice/-K-NOT_THEORY']);
  assert.deepEqual(JSON.parse(created[0].wus), [0, 2]);
  assert.deepEqual(JSON.parse(created[1].wus), [1]);
});

test('deadline expiry: the assignment expires, its run is cancelled and its work units return', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  env.DB.raw.exec(`UPDATE assignments SET run_id = 555, state = 'running'`);
  gh.runs['alice/-K-NOT_THEORY#555'] = { id: 555, status: 'in_progress' };
  env.CLOCK = () => T0 + 7 * 3600e3;   // deadline_hours is 6
  gh.calls.length = 0;
  await schedule(env);
  const as = all('SELECT state, wus FROM assignments ORDER BY created');
  assert.equal(as[0].state, 'expired');
  assert.ok(gh.calls.some(c => c.method === 'POST' && /alice\/-K-NOT_THEORY\/actions\/runs\/555\/cancel$/.test(c.url)));
  assert.equal(as.length, 2);                    // the fork got a new assignment in the same run of the scheduler
  assert.deepEqual(JSON.parse(as[1].wus), [0, 1, 2]);   // the same work units again
});

test('a dispatch error pauses the fork and the work units return to the pool', async () => {
  gh.dispatchStatus = 422;
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  const f = forks()[0];
  assert.equal(f.state, 'paused');
  assert.match(f.suspended_reason, /422/);
  assert.equal(all('SELECT * FROM live_wus').length, 0);
  assert.equal(all('SELECT state FROM assignments')[0].state, 'failed');
  await addFork(8, 'bob/-K-NOT_THEORY');
  gh.dispatchStatus = 204;
  await schedule(env);
  assert.deepEqual(JSON.parse(all(`SELECT wus FROM assignments WHERE repo = 'bob/-K-NOT_THEORY'`)[0].wus), [0, 1, 2]);
});

test('a paused fork is tried again after six hours', async () => {
  gh.dispatchStatus = 422;
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  gh.dispatchStatus = 204;
  env.CLOCK = () => T0 + 7 * 3600e3;
  await schedule(env);
  assert.equal(forks()[0].state, 'active');
  assert.equal(all(`SELECT * FROM assignments WHERE state = 'dispatched'`).length, 1);
});

test('the scheduler stops with a log line when the campaign has no runner block', async () => {
  delete gh.campaign.runner;
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.equal((await schedule(env)).assigned, 0);
  assert.match(events().at(-1).detail, /no runner block/);
});

// --- workflow_run, progress, collected -------------------------------------------------------------------------

function runEvent(action, id, over = {}) {
  return {
    action, repository: { full_name: 'alice/-K-NOT_THEORY' },
    workflow_run: { id: 4242, path: '.github/workflows/vol-run.yml', display_title: `knot ${id}`, conclusion: action === 'completed' ? 'success' : null, ...over },
  };
}

async function oneAssignment() {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  return all('SELECT id FROM assignments')[0].id;
}

test('workflow_run: requested, in_progress and completed move the assignment and start vol-collect', async () => {
  const id = await oneAssignment();
  await hook('workflow_run', runEvent('requested', id));
  assert.equal(all('SELECT run_id, state FROM assignments')[0].run_id, 4242);
  await hook('workflow_run', runEvent('in_progress', id));
  assert.equal(all('SELECT state FROM assignments')[0].state, 'running');
  gh.calls.length = 0;
  await hook('workflow_run', runEvent('completed', id));
  assert.equal(all('SELECT state FROM assignments')[0].state, 'collecting');
  const d = gh.calls.find(c => /vol-collect.yml\/dispatches$/.test(c.url));
  assert.ok(d.url.includes(`/repos/${REPO}/`));
  assert.deepEqual(d.body, { ref: 'main', inputs: { fork: 'alice/-K-NOT_THEORY', run_id: '4242', assignment: id, campaign: 'C', wus: '0,1,2' } });
});

test('workflow_run: a run of another workflow, another repository or a bad name is ignored', async () => {
  const id = await oneAssignment();
  await hook('workflow_run', runEvent('completed', id, { path: '.github/workflows/other.yml' }));
  await hook('workflow_run', { ...runEvent('completed', id), repository: { full_name: 'mallory/-K-NOT_THEORY' } });
  await hook('workflow_run', runEvent('completed', id, { display_title: 'knot ' + 'f'.repeat(32) }));
  assert.equal(all('SELECT state FROM assignments')[0].state, 'dispatched');
  assert.equal(gh.calls.filter(c => /vol-collect/.test(c.url)).length, 0);
});

test('workflow_run: a cancelled run fails the assignment without collecting', async () => {
  const id = await oneAssignment();
  await hook('workflow_run', runEvent('completed', id, { conclusion: 'cancelled' }));
  assert.equal(all('SELECT state FROM assignments')[0].state, 'failed');
  assert.equal(gh.calls.filter(c => /vol-collect/.test(c.url)).length, 0);
});

test('workflow_job webhook is a fast 200 no-op (zero D1 writes to jobs)', async () => {
  const id = await oneAssignment();
  await hook('workflow_run', runEvent('requested', id));
  const job = (job_id, status) => ({ repository: { full_name: 'alice/-K-NOT_THEORY' }, workflow_job: { id: job_id, run_id: 4242, status } });
  const r1 = await hook('workflow_job', job(1, 'queued'));
  assert.equal(r1.status, 200);
  await hook('workflow_job', job(2, 'queued'));
  await hook('workflow_job', job(1, 'in_progress'));
  assert.equal(all('SELECT * FROM jobs').length, 0);
});

function progressReq(token, body) {
  return worker.fetch(new Request('https://c.example/progress', {
    method: 'POST', headers: { Authorization: `Bearer ${token}`, 'Content-Type': 'application/json' }, body: JSON.stringify(body),
  }), env);
}

test('workflow_job: never writes to jobs table even when run_id matches', async () => {
  const id = await oneAssignment();
  const job = (job_id, run_id) => ({ repository: { full_name: 'alice/-K-NOT_THEORY' }, workflow_job: { id: job_id, run_id, status: 'queued' } });
  await hook('workflow_job', job(1, 4242));
  assert.equal(all('SELECT * FROM jobs').length, 0);
  await hook('workflow_run', runEvent('requested', id));
  await hook('workflow_job', job(3, 4242));
  assert.equal(all('SELECT * FROM jobs').length, 0);
});

test('progress: a good token updates the part', async () => {
  const id = await oneAssignment();
  assert.equal((await progressReq(await oidc(), { assignment: id, event: 'started', R: 1 })).status, 200);
  assert.equal(all('SELECT state FROM progress WHERE R = 1')[0].state, 'running');
  assert.equal((await progressReq(await oidc(), { assignment: id, event: 'done', R: 1, seconds: 12.5, nodes: 99 })).status, 200);
  assert.deepEqual(all('SELECT state, seconds, nodes FROM progress WHERE R = 1')[0], { state: 'done', seconds: 12.5, nodes: 99 });
  assert.equal((await progressReq(await oidc(), { assignment: id, event: 'built' })).status, 200);
  assert.equal(all('SELECT state FROM assignments')[0].state, 'running');
  assert.equal((await progressReq(await oidc(), { assignment: id, event: 'done', R: 9999, seconds: 1 })).status, 200);   // lazy upsert creates the row
  assert.equal(all('SELECT * FROM progress').length, 2);
});

test('progress: the JWKS is cached for an hour and refetched for an unknown key', async () => {
  const id = await oneAssignment();
  await progressReq(await oidc(), { assignment: id, event: 'built' });
  await progressReq(await oidc(), { assignment: id, event: 'built' });
  assert.equal(gh.jwksCalls, 1);
});

async function oidcWithKid(kid) {   // a token that names a key id that is not in the JWKS (nobody needs to log in to send one)
  const t = Math.floor(T0 / 1000);
  const head = b64u(JSON.stringify({ alg: 'RS256', typ: 'JWT', kid }));
  const body = b64u(JSON.stringify({ iss: 'https://token.actions.githubusercontent.com', aud: 'knot-controller', exp: t + 600 }));
  const sig = await subtle.sign('RSASSA-PKCS1-v1_5', otherKey.privateKey, Buffer.from(`${head}.${body}`));
  return `${head}.${body}.${b64u(new Uint8Array(sig))}`;
}

test('progress: an unknown key id forces a JWKS refetch at most once a minute', async () => {
  const id = await oneAssignment();
  await progressReq(await oidc(), { assignment: id, event: 'built' });     // fetch 1
  assert.equal(gh.jwksCalls, 1);
  for (let i = 0; i < 5; i++) assert.equal((await progressReq(await oidcWithKid('nope-' + i), { assignment: id, event: 'built' })).status, 401);
  assert.equal(gh.jwksCalls, 1, 'five unknown key ids in the first minute cost no fetch');
  env.CLOCK = () => T0 + 61e3;
  for (let i = 0; i < 5; i++) await progressReq(await oidcWithKid('nope-' + i), { assignment: id, event: 'built' });
  assert.equal(gh.jwksCalls, 2, 'after a minute, one forced fetch');
  // a real rotation is still found: the next key set holds a new key id
  env.CLOCK = () => T0 + 130e3;
  jwks.keys.push({ ...jwks.keys[0], kid: 'rotated' });
  const t = Math.floor(T0 / 1000);
  const head = b64u(JSON.stringify({ alg: 'RS256', typ: 'JWT', kid: 'rotated' }));
  const body = b64u(JSON.stringify({ iss: 'https://token.actions.githubusercontent.com', aud: 'knot-controller', iat: t, exp: t + 3600,
    repository: 'alice/-K-NOT_THEORY', workflow_ref: 'alice/-K-NOT_THEORY/.github/workflows/vol-run.yml@refs/heads/main', runner_environment: 'github-hosted' }));
  const sig = await subtle.sign('RSASSA-PKCS1-v1_5', oidcKey.privateKey, Buffer.from(`${head}.${body}`));
  assert.equal((await progressReq(`${head}.${body}.${b64u(new Uint8Array(sig))}`, { assignment: id, event: 'built' })).status, 200);
  jwks.keys.pop();
});

test('progress: wrong audience, wrong repository, wrong workflow, self-hosted runner, expired token, wrong signature, wrong issuer', async () => {
  const id = await oneAssignment();
  const t = Math.floor(T0 / 1000);
  const cases = {
    'wrong aud': await oidc({ aud: 'something-else' }),
    'wrong repo': await oidc({ repository: 'mallory/-K-NOT_THEORY', workflow_ref: 'mallory/-K-NOT_THEORY/.github/workflows/vol-run.yml@refs/heads/main' }),
    'wrong workflow': await oidc({ workflow_ref: 'alice/-K-NOT_THEORY/.github/workflows/other.yml@refs/heads/main' }),
    'workflow of another repo': await oidc({ workflow_ref: 'mallory/x/.github/workflows/vol-run.yml@refs/heads/main' }),
    'self-hosted': await oidc({ runner_environment: 'self-hosted' }),
    'expired': await oidc({ exp: t - 1 }),
    'wrong issuer': await oidc({ iss: 'https://evil.example' }),
    'wrong key': await await oidc({}, otherKey.privateKey),
  };
  for (const [name, token] of Object.entries(cases)) {
    const r = await progressReq(token, { assignment: id, event: 'started', R: 0 });
    assert.ok([401, 403].includes(r.status), `${name}: status ${r.status}`);
  }
  assert.equal(all(`SELECT * FROM progress WHERE state != 'pending'`).length, 0);
  assert.equal((await worker.fetch(new Request('https://c.example/progress', { method: 'POST', body: '{}' }), env)).status, 401);
  assert.equal((await progressReq('a.b.c', {})).status, 401);
});

test('progress: 5000 requests per assignment, then 429', async () => {
  const id = await oneAssignment();
  env.DB.raw.exec(`UPDATE assignments SET requests = 4999`);
  assert.equal((await progressReq(await oidc(), { assignment: id, event: 'started', R: 0 })).status, 200);
  assert.equal((await progressReq(await oidc(), { assignment: id, event: 'started', R: 0 })).status, 429);
});

function collectedReq(body, token = 'collector-secret') {
  return worker.fetch(new Request('https://c.example/collected', {
    method: 'POST', headers: { Authorization: `Bearer ${token}` }, body: JSON.stringify(body),
  }), env);
}

test('collected: needs the shared secret', async () => {
  const id = await oneAssignment();
  assert.equal((await collectedReq({ assignment: id, status: 'accepted' }, 'wrong')).status, 401);
  assert.equal((await worker.fetch(new Request('https://c.example/collected', { method: 'POST', body: '{}' }), env)).status, 401);
});

test('collected: accepted work units are held until status.json stops listing them; unfinished ones are free again', async () => {
  const id = await oneAssignment();
  assert.equal((await collectedReq({ assignment: id, status: 'accepted', wus_accepted: [0, 1], wus_unfinished: [2] })).status, 200);
  assert.equal(all('SELECT state FROM assignments')[0].state, 'done');
  assert.equal(all('SELECT * FROM live_wus').length, 0);
  assert.deepEqual(all('SELECT campaign, wu FROM accepted ORDER BY wu'), [{ campaign: 'C', wu: 0 }, { campaign: 'C', wu: 1 }]);   // not 2
  await schedule(env);
  // status.json is stale and still lists 0 and 1 as open: they are held, however late the answer comes.
  // Work unit 2 was not accepted, so it is given out again.
  assert.deepEqual(JSON.parse(all(`SELECT wus FROM assignments WHERE state != 'done'`)[0].wus), [2, 3, 4]);
  env.CLOCK = () => T0 + 3 * 3600e3;   // hours later: the old DONE_GRACE would be long over, the hold is not
  env.DB.raw.exec(`UPDATE assignments SET state = 'done' WHERE state != 'done'`);
  env.DB.raw.exec('DELETE FROM live_wus');
  await schedule(env);
  assert.ok(!JSON.parse(all(`SELECT wus FROM assignments WHERE state = 'dispatched'`)[0].wus).some(w => w < 2));
  // status.json catches up (0 and 1 are no longer open): the hold is dropped
  gh.status.need0 = gh.status.need0.filter(w => w > 1);
  await schedule(env);
  assert.equal(all('SELECT * FROM accepted').length, 0);
});

test('collected: only work units of the assignment are held', async () => {
  const id = await oneAssignment();
  await collectedReq({ assignment: id, status: 'accepted', wus_accepted: [0, 31] });
  assert.deepEqual(all('SELECT wu FROM accepted'), [{ wu: 0 }]);
});

test('collected: a fork that is out of date (kind stale) is held as needs_sync, not suspended', async () => {
  const id = await oneAssignment();
  await collectedReq({ assignment: id, status: 'error', kind: 'stale', reason: 'commit x is not an ancestor of our main' });
  assert.equal(forks()[0].state, 'needs_sync');
  assert.match(forks()[0].suspended_reason, /Sync fork/);
  assert.equal(all('SELECT state FROM assignments')[0].state, 'failed');
  assert.equal(all('SELECT * FROM live_wus').length, 0);
  assert.equal(all('SELECT * FROM accepted').length, 0);
  assert.ok(events().some(e => e.kind === 'needs_sync'));
  const st = await (await worker.fetch(new Request('https://c.example/status'), env)).json();
  assert.equal(st.forks[0].need, 'sync');
  // an error without kind stale, and a refusal, keep their old meaning
});

test('collected: a refused result still suspends the fork', async () => {
  const id = await oneAssignment();
  await collectedReq({ assignment: id, status: 'refused', kind: '', reason: 'the attestation did not verify' });
  assert.equal(forks()[0].state, 'suspended');
});

test('collected: refused suspends the fork and its work units return', async () => {
  const id = await oneAssignment();
  await collectedReq({ assignment: id, status: 'refused', reason: 'part 3 is not in the work units' });
  assert.equal(forks()[0].state, 'suspended');
  assert.match(forks()[0].suspended_reason, /part 3/);
  assert.equal(all('SELECT * FROM live_wus').length, 0);
  assert.equal(all('SELECT state FROM assignments')[0].state, 'failed');
  await schedule(env);
  assert.equal(all('SELECT * FROM assignments').length, 1);   // a suspended fork gets nothing more
});

test('collected: our own error does not suspend the fork', async () => {
  const id = await oneAssignment();
  await collectedReq({ assignment: id, status: 'error', reason: 'the compare call to GitHub failed' });
  assert.equal(forks()[0].state, 'active');
  assert.equal(all('SELECT state FROM assignments')[0].state, 'failed');
});

// --- status ---------------------------------------------------------------------------------------------------

test('/status is public, cached, and holds no secrets or installation ids', async () => {
  const id = await oneAssignment();
  await progressReq(await oidc(), { assignment: id, event: 'started', R: 2 });
  const r = await worker.fetch(new Request('https://c.example/status'), env);
  assert.equal(r.status, 200);
  assert.equal(r.headers.get('Access-Control-Allow-Origin'), '*');
  assert.match(r.headers.get('Cache-Control'), /max-age=60/);
  const text = await r.text();
  const s = JSON.parse(text);
  assert.equal(s.campaign, 'C');
  assert.deepEqual(s.forks, [{ owner: 'alice', repo: 'alice/-K-NOT_THEORY', state: 'active', need: null }]);
  assert.equal(s.assignments[0].owner, 'alice');
  assert.deepEqual(s.assignments[0].wus, [0, 1, 2]);
  assert.equal(s.assignments[0].parts['2'].state, 'running');
  for (const secret of ['whsec', 'collector-secret', 'ghs_token', 'BEGIN PRIVATE KEY', 'installation', '12345']) {
    assert.ok(!text.includes(secret), `status contains ${secret}`);
  }
  assert.equal((await worker.fetch(new Request('https://c.example/status', { method: 'OPTIONS' }), env)).status, 204);
});

test('events never hold a token', async () => {
  await oneAssignment();
  assert.ok(!JSON.stringify(events()).includes('ghs_'));
});

test('unknown paths and methods are refused', async () => {
  assert.equal((await worker.fetch(new Request('https://c.example/nope', { method: 'POST' }), env)).status, 404);
  assert.equal((await worker.fetch(new Request('https://c.example/webhook'), env)).status, 404);
});

// --- the /admin control panel ----------------------------------------------------------------------------

const accessKey = await genKey();
const ACCESS_KID = 'access-kid-1';
const accessJwks = { keys: [{ ...(await subtle.exportKey('jwk', accessKey.publicKey)), kid: ACCESS_KID, alg: 'RS256' }] };
async function accessToken(over = {}, key = accessKey.privateKey) {
  const t = Math.floor(T0 / 1000);
  const claims = { iss: 'https://team.cloudflareaccess.com', aud: ['aud-tag'], email: 'op@example.org', iat: t - 10, exp: t + 600, ...over };
  const head = b64u(JSON.stringify({ alg: 'RS256', kid: ACCESS_KID }));
  const body = b64u(JSON.stringify(claims));
  const sig = await subtle.sign('RSASSA-PKCS1-v1_5', key, Buffer.from(`${head}.${body}`));
  return `${head}.${body}.${b64u(new Uint8Array(sig))}`;
}
function withAdmin() {
  resetAdminCaches();
  Object.assign(env, { ACCESS_TEAM: 'team', ACCESS_AUD: 'aud-tag', ADMIN_EMAILS: 'op@example.org' });
  const inner = globalThis.fetch;
  globalThis.fetch = async (url, init) => {
    const u = String(url);
    const reply = (obj, status = 200) => new Response(JSON.stringify(obj), { status });
    if (u === 'https://team.cloudflareaccess.com/cdn-cgi/access/certs') return reply(accessJwks);
    if (u === 'https://api.github.com/app') return reply({ name: 'PanDMONium', slug: 'pandmonium', permissions: { actions: 'write', metadata: 'read' }, events: ['workflow_run', 'workflow_job'] });
    if (u === 'https://api.github.com/app/hook/config') return reply({ url: `${CONTROLLER}/webhook`, content_type: 'json', secret: '********' });
    if (u.startsWith('https://api.github.com/app/hook/deliveries')) return reply([{ delivered_at: '2026-12-02T11:59:00Z', event: 'ping', status_code: 200, status: 'OK' }]);
    if (u.endsWith('/actions/workflows/vol-collect.yml') || u.endsWith('/actions/workflows/vol-run.yml')) return reply({ state: 'active' });
    if (u.endsWith('/actions/variables/VOL_APP_ID')) return reply({ value: '12345' });
    if (u.endsWith('/actions/variables/VOL_CONTROLLER_URL')) return reply({ value: CONTROLLER });
    return inner(url, init);
  };
}
async function adminReq(path, { token, method = 'GET', body, xadmin = true } = {}) {
  const headers = {};
  if (token !== null) headers['Cf-Access-Jwt-Assertion'] = token ?? await accessToken();
  if (xadmin) headers['X-Admin'] = '1';
  if (body) headers['Content-Type'] = 'application/json';
  return worker.fetch(new Request(CONTROLLER + path, { method, headers, body: body ? JSON.stringify(body) : undefined }), env, undefined);
}

test('admin: off without the Access settings', async () => {
  const r = await adminReq('/admin');
  assert.equal(r.status, 503);
});

test('admin: refused without a token, with a forged token, a wrong audience, an expired token, or an e-mail not on the list', async () => {
  withAdmin();
  assert.equal((await adminReq('/admin', { token: null })).status, 403);
  assert.equal((await adminReq('/admin', { token: await accessToken({}, otherKey.privateKey) })).status, 403);
  assert.equal((await adminReq('/admin', { token: await accessToken({ aud: ['other'] }) })).status, 403);
  assert.equal((await adminReq('/admin', { token: await accessToken({ exp: Math.floor(T0 / 1000) - 1 }) })).status, 403);
  assert.equal((await adminReq('/admin', { token: await accessToken({ email: 'eve@example.org' }) })).status, 403);
  assert.equal((await adminReq('/admin', { token: await accessToken({ iss: 'https://evil.cloudflareaccess.com' }) })).status, 403);
  const ok = await adminReq('/admin');
  assert.equal(ok.status, 200);
  assert.match(await ok.text(), /PanDMONium control/);
});

test('admin: the API needs the X-Admin header (no cross-site requests)', async () => {
  withAdmin();
  assert.equal((await adminReq('/admin/api/state', { xadmin: false })).status, 400);
  assert.equal((await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'schedule' }, xadmin: false })).status, 400);
});

test('admin: the self-check passes on a complete setup and names what is missing otherwise', async () => {
  withAdmin();
  gh.campaign.runner.min_commit = 'b'.repeat(40);
  await schedule(env, {});
  let { checks } = await (await adminReq('/admin/api/check')).json();
  const failed = checks.filter(c => c.ok === false).map(c => c.name);
  assert.deepEqual(failed, []);
  delete env.WEBHOOK_SECRET;
  env.DB.raw.exec('DROP TABLE jobs');
  ({ checks } = await (await adminReq('/admin/api/check')).json());
  assert.deepEqual(checks.filter(c => c.ok === false).map(c => c.name), ['Worker secrets', 'Database tables']);
  assert.match(checks.find(c => c.name === 'Database tables').detail, /jobs/);
});

test('admin: the self-check says whether check42 is built once (pinned) or built in each fork', async () => {
  withAdmin();
  let { checks } = await (await adminReq('/admin/api/check')).json();
  let line = checks.find(c => c.name === 'check42 built once');
  assert.equal(line.ok, null);
  assert.match(line.fix, /vol-build/);
  gh.campaign.runner.check42 = { url: 'https://github.com/o/r/releases/download/t/f', sha256: 'a'.repeat(64) };
  ({ checks } = await (await adminReq('/admin/api/check')).json());
  line = checks.find(c => c.name === 'check42 built once');
  assert.equal(line.ok, true);
  assert.match(line.detail, /pinned aaaaaaaaaaaa/);
  assert.match(line.detail, /4 parts per job/);
});

test('admin: settings pause the cron, set its interval, and override the assignment size', async () => {
  withAdmin();
  await addFork(7, 'alice/-K-NOT_THEORY');
  let r = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'settings', settings: { paused: true } } })).json();
  assert.equal(r.ok, true);
  assert.equal((await schedule(env, { cron: true })).skipped, 'paused');
  await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'settings', settings: { paused: false, interval_min: 60, assignment_wus: 2 } } });
  assert.equal((await schedule(env, { cron: true })).assigned, 1);
  assert.deepEqual(JSON.parse(all('SELECT wus FROM assignments')[0].wus), [0, 1]);
  assert.equal((await schedule(env, { cron: true })).skipped, 'interval');   // less than 60 minutes later
  r = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'settings', settings: { interval_min: 2 } } })).json();
  assert.match(r.error, /interval/);
  assert.ok(events().some(e => e.kind === 'operator' && /op@example.org/.test(e.detail)));
});

test('admin: a manual dispatch serves one fork with the named open work units, past its budget', async () => {
  withAdmin();
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  env.DB.raw.exec("UPDATE forks SET budget_runs_per_day = 0 WHERE repo = 'bob/-K-NOT_THEORY'");
  const r = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'dispatch', repo: 'bob/-K-NOT_THEORY', wus: '9,10' } })).json();
  assert.equal(r.assigned, 1);
  assert.deepEqual(all('SELECT repo, wus FROM assignments'), [{ repo: 'bob/-K-NOT_THEORY', wus: '[9,10]' }]);
  const again = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'dispatch', repo: 'bob/-K-NOT_THEORY' } })).json();
  assert.match(again.error, /nothing sent/);   // bob already has a live assignment
});

test('admin: cancel frees the work units; fork pause, resume and budget', async () => {
  withAdmin();
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  const id = all('SELECT id FROM assignments')[0].id;
  await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'assignment', id, action: 'cancel' } });
  assert.equal(all('SELECT state FROM assignments')[0].state, 'failed');
  assert.equal(all('SELECT * FROM live_wus').length, 0);
  await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'fork', repo: 'alice/-K-NOT_THEORY', action: 'pause' } });
  assert.equal(forks()[0].state, 'paused');
  await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'fork', repo: 'alice/-K-NOT_THEORY', action: 'resume' } });
  await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'fork', repo: 'alice/-K-NOT_THEORY', action: 'budget', budget: 3 } });
  assert.deepEqual(all('SELECT state, budget_runs_per_day FROM forks'), [{ state: 'active', budget_runs_per_day: 3 }]);
});

test('the campaign setting swaps the campaign id in both URLs', () => {
  const e = { CAMPAIGN_URL: 'https://raw.x/b/campaigns/N36-pilot/campaign.json', STATUS_URL: 'https://raw.x/b/ledger/N36-pilot/status.json' };
  assert.deepEqual(campaignUrls(e, { campaign: 'N38' }), { campaignUrl: 'https://raw.x/b/campaigns/N38/campaign.json', statusUrl: 'https://raw.x/b/ledger/N38/status.json' });
  assert.deepEqual(campaignUrls(e, { campaign: '../x' }), { campaignUrl: e.CAMPAIGN_URL, statusUrl: e.STATUS_URL });
});

// --- volunteer and operator comforts ------------------------------------------------------------------------

function extraRoutes(routes) {
  const inner = globalThis.fetch;
  globalThis.fetch = async (url, init) => {
    for (const [re, f] of routes) { const m = re.exec(String(url)); if (m) return f(m, init); }
    return inner(url, init);
  };
}
const reply = (obj, status = 200) => new Response(JSON.stringify(obj), { status });

test('a fork older than min_commit gets no work and is marked needs_sync; after a sync it is active again', async () => {
  gh.campaign.runner.min_commit = 'c'.repeat(40);
  let cmp = 'behind';
  extraRoutes([[/\/compare\/main\.\.\./, () => reply({ status: 'behind' })], [/\/compare\//, () => reply({ status: cmp })]]);
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.equal((await schedule(env, {})).assigned, 0);
  assert.equal(forks()[0].state, 'needs_sync');
  const st = await (await worker.fetch(new Request('https://c.example/status'), env)).json();
  assert.equal(st.forks[0].need, 'sync');
  assert.equal(events().filter(e => e.kind === 'needs_sync').length, 1);
  await schedule(env, {});
  assert.equal(events().filter(e => e.kind === 'needs_sync').length, 1);   // said once, not at every pass
  cmp = 'ahead';
  assert.equal((await schedule(env, {})).assigned, 1);
  assert.equal(forks()[0].state, 'active');
});

test('a fork with commits of its own is held as needs_sync (need = own) until they are discarded', async () => {
  gh.campaign.runner.min_commit = 'c'.repeat(40);
  let mainCmp = 'diverged';
  const seen = [];
  extraRoutes([[/\/repos\/([^/]+\/[^/]+)\/compare\/main\.\.\.(.*)$/, m => { seen.push([m[1], m[2]]); return reply({ status: mainCmp }); }],
    [/\/compare\//, () => reply({ status: 'ahead' })]]);
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.equal((await schedule(env, {})).assigned, 0);
  assert.equal(forks()[0].state, 'needs_sync');
  assert.deepEqual(seen[0], [env.REPO, 'alice:main']);
  const st = await (await worker.fetch(new Request('https://c.example/status'), env)).json();
  assert.equal(st.forks[0].need, 'own');
  assert.ok(events().some(e => e.kind === 'needs_sync' && /commits of its own/.test(e.detail)));
  mainCmp = 'behind';
  assert.equal((await schedule(env, {})).assigned, 1);
  assert.equal(forks()[0].state, 'active');
});

test('a volunteer pauses the fork by disabling vol-run, and resumes by enabling it', async () => {
  let wfState = 'disabled_manually';
  extraRoutes([[/\/actions\/workflows\/vol-run\.yml$/, () => reply({ state: wfState })]]);
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.equal((await schedule(env, {})).assigned, 0);
  assert.equal(forks()[0].state, 'owner_paused');
  await schedule(env, {});
  assert.equal(events().filter(e => /paused by its owner/.test(e.detail)).length, 1);
  wfState = 'active';
  assert.equal((await schedule(env, {})).assigned, 1);
  assert.equal(forks()[0].state, 'active');
  assert.ok(events().some(e => /resumed by its owner/.test(e.detail)));
});

test('a dispatch refused because Actions are off is shown to the owner as need = actions', async () => {
  gh.dispatchStatus = 403;
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  assert.match(forks()[0].suspended_reason, /Actions are off/);
  const st = await (await worker.fetch(new Request('https://c.example/status'), env)).json();
  assert.equal(st.forks[0].need, 'actions');
});

test('a dispatch refused with 422 for disabled Actions keeps GitHub\'s message and retries on the 15-minute cron', async () => {
  let t = T0;
  let actionsEnabled = false;
  env.CLOCK = () => t;
  extraRoutes([[/\/dispatches$/, () => actionsEnabled
    ? new Response(null, { status: 204 })
    : new Response(JSON.stringify({ message: 'Actions has been disabled for this user.' }), { status: 422 })]]);
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  assert.match(forks()[0].suspended_reason, /status 422.*GitHub: Actions has been disabled for this user/);
  // Still paused within the 14-minute retry window
  t += 5 * 60 * 1000;
  await schedule(env, {});
  assert.equal(forks()[0].state, 'paused');
  // Once Actions are re-enabled, the next 15-minute cron pass resumes and dispatches automatically
  actionsEnabled = true;
  t += 15 * 60 * 1000;
  await schedule(env, {});
  assert.equal(forks()[0].state, 'active');
  assert.equal(forks()[0].suspended_reason, null);
});

test('alerts: posted to ALERT_WEBHOOK, at most one per kind in 15 minutes, the next one counts the held ones', async () => {
  const sent = [];
  env.ALERT_WEBHOOK = 'https://discord.example/hook';
  extraRoutes([[/^https:\/\/discord\.example\//, (m, init) => { sent.push(JSON.parse(init.body)); return new Response(null, { status: 204 }); }]]);
  let t = T0;
  env.CLOCK = () => t;
  gh.dispatchStatus = 403;
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  await schedule(env, {});                          // two forks paused: one alert, one held
  assert.equal(sent.length, 1);
  assert.match(sent[0].content, /^PanDMONium paused: /);
  assert.equal(sent[0].text, sent[0].content);
  t += 16 * 60 * 1000;
  await alert(env, 'paused', 'carol/-K-NOT_THEORY: test');
  assert.equal(sent.length, 2);
  assert.match(sent[1].content, /and 1 more paused/);
  delete env.ALERT_WEBHOOK;
  assert.equal(await alert(env, 'error', 'x'), false);
});

test('pace: work units accepted in the last day and the hours left', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  env.DB.raw.exec(`UPDATE assignments SET state = 'done', finished = '${new Date(T0 - 3600e3).toISOString()}'`);
  gh.status.accepted = 8;
  const st = await (await worker.fetch(new Request('https://c.example/status'), env)).json();
  assert.equal(st.totals.wus_per_day, 3);
  assert.equal(st.totals.eta_hours, Math.round(((32 - 8) / 3) * 24 * 10) / 10);
});

test('admin: fork health, pace, test alert, webhook deliveries and redelivery', async () => {
  withAdmin();
  const sent = [];
  env.ALERT_WEBHOOK = 'https://discord.example/hook';
  extraRoutes([
    [/^https:\/\/discord\.example\//, (m, init) => { sent.push(JSON.parse(init.body)); return new Response(null, { status: 204 }); }],
    [/\/app\/hook\/deliveries\?per_page=50$/, () => reply([{ id: 11, delivered_at: 'x', event: 'workflow_run', action: 'completed', status_code: 401, redelivery: false }])],
    [/\/app\/hook\/deliveries\/11\/attempts$/, () => reply({}, 202)],
  ]);
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  env.DB.raw.exec(`UPDATE assignments SET state = 'done', finished = '${new Date(T0).toISOString()}', created = '${new Date(T0 - 1800e3).toISOString()}'`);
  const s = await (await adminReq('/admin/api/state')).json();
  assert.equal(s.forks[0].done7, 1);
  assert.equal(Math.round(s.forks[0].minutes7), 30);
  assert.equal(s.pace.wus_per_day, 3);
  const t = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'test-alert' } })).json();
  assert.equal(t.ok, true);
  assert.match(sent[0].content, /test alert from op@example.org/);
  const d = await (await adminReq('/admin/api/deliveries')).json();
  assert.equal(d.deliveries[0].code, 401);
  const r = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'redeliver', id: 11 } })).json();
  assert.equal(r.ok, true);
  assert.match((await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'redeliver', id: '1/../x' } })).json()).error, /bad delivery/);
});

// --- accepted work units, stuck states, and the cheaper /status ----------------------------------------------------

const dispatchesTo = re => gh.calls.filter(c => c.method === 'POST' && re.test(c.url));
const collectCalls = () => dispatchesTo(/vol-collect\.yml\/dispatches$/);

test('collecting: after 20 minutes vol-collect is started again, at most twice, then the assignment fails and its work units are free', async () => {
  const id = await oneAssignment();
  await hook('workflow_run', runEvent('completed', id));
  assert.equal(collectCalls().length, 1);
  assert.equal(all('SELECT dispatches FROM collecting')[0].dispatches, 1);
  env.CLOCK = () => T0 + 19 * 60e3;
  await schedule(env, {});
  assert.equal(collectCalls().length, 1, 'not before 20 minutes');
  env.CLOCK = () => T0 + 21 * 60e3;
  await schedule(env, {});
  assert.equal(collectCalls().length, 2);
  assert.deepEqual(collectCalls()[1].body.inputs, { fork: 'alice/-K-NOT_THEORY', run_id: '4242', assignment: id, campaign: 'C', wus: '0,1,2' });
  env.CLOCK = () => T0 + 43 * 60e3;
  await schedule(env, {});
  assert.equal(collectCalls().length, 3);
  assert.equal(all('SELECT state FROM assignments')[0].state, 'collecting');
  env.CLOCK = () => T0 + 65 * 60e3;
  await schedule(env, {});
  assert.equal(collectCalls().length, 3, 'no fourth start');
  const a = all('SELECT state, outcome FROM assignments ORDER BY created')[0];
  assert.equal(a.state, 'failed');
  assert.equal(JSON.parse(a.outcome).reason, 'collect did not finish');
  assert.equal(all('SELECT * FROM collecting').length, 0);
});

test('collecting: an answer from the collector ends the retries', async () => {
  const id = await oneAssignment();
  await hook('workflow_run', runEvent('completed', id));
  await collectedReq({ assignment: id, status: 'accepted', wus_accepted: [0, 1, 2] });
  assert.equal(all('SELECT * FROM collecting').length, 0);
  env.CLOCK = () => T0 + 25 * 60e3;
  await schedule(env, {});
  assert.equal(collectCalls().length, 1);
});

test('dispatched: a run that has not started after 30 minutes expires and the fork is paused', async () => {
  await oneAssignment();
  env.CLOCK = () => T0 + 29 * 60e3;
  await schedule(env, {});
  assert.equal(all('SELECT state FROM assignments')[0].state, 'dispatched');
  env.CLOCK = () => T0 + 31 * 60e3;
  await schedule(env, {});
  const a = all('SELECT state, outcome FROM assignments')[0];
  assert.equal(a.state, 'expired');
  assert.equal(JSON.parse(a.outcome).reason, 'the run did not start');
  assert.equal(forks()[0].state, 'paused');
  assert.equal(forks()[0].suspended_reason, 'the run did not start');
  assert.equal(all('SELECT * FROM live_wus').length, 0);
  assert.equal(all('SELECT id FROM assignments').length, 1, 'a paused fork gets no new assignment');
});

test('running: after 30 minutes the run is asked about once per pass; a completed run goes on as the webhook would', async () => {
  const id = await oneAssignment();
  await hook('workflow_run', runEvent('in_progress', id));
  gh.runs['alice/-K-NOT_THEORY#4242'] = { id: 4242, status: 'in_progress', conclusion: null };
  const polls = () => gh.calls.filter(c => c.method === 'GET' && /actions\/runs\/4242$/.test(c.url)).length;
  env.CLOCK = () => T0 + 29 * 60e3;
  await schedule(env, {});
  assert.equal(polls(), 0, 'young runs are not polled');
  env.CLOCK = () => T0 + 31 * 60e3;
  await schedule(env, {});
  assert.equal(polls(), 1);
  assert.equal(all('SELECT state FROM assignments')[0].state, 'running');
  env.CLOCK = () => T0 + 36 * 60e3;
  await schedule(env, {});
  assert.equal(polls(), 2, 'once per pass');
  gh.runs['alice/-K-NOT_THEORY#4242'] = { id: 4242, status: 'completed', conclusion: 'success' };
  env.CLOCK = () => T0 + 41 * 60e3;
  await schedule(env, {});
  assert.equal(all('SELECT state FROM assignments')[0].state, 'collecting');
  assert.equal(collectCalls().length, 1);
  assert.equal(collectCalls()[0].body.inputs.wus, '0,1,2');
});

test('running: a cancelled run fails the assignment; a run that is gone fails it too', async () => {
  const id = await oneAssignment();
  await hook('workflow_run', runEvent('in_progress', id));
  gh.runs['alice/-K-NOT_THEORY#4242'] = { id: 4242, status: 'completed', conclusion: 'cancelled' };
  env.CLOCK = () => T0 + 31 * 60e3;
  await schedule(env, {});
  assert.equal(all(`SELECT state FROM assignments WHERE id = '${id}'`)[0].state, 'failed');
  assert.equal(collectCalls().length, 0);
  env.DB.raw.exec(`UPDATE assignments SET state = 'failed' WHERE id != '${id}'`);
  env.DB.raw.exec('DELETE FROM live_wus');
  env.DB.raw.exec(`UPDATE assignments SET state = 'running', run_id = 777 WHERE id = '${id}'`);
  await schedule(env, {});
  assert.ok(all(`SELECT outcome FROM assignments WHERE id = '${id}'`)[0].outcome.includes('the run is gone'));
});

test('dispatch: a 5xx answer is tried once more; two in a row back off without pausing the fork', async () => {
  gh.dispatchSeq = [503, 204];
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.equal((await schedule(env, {})).assigned, 1);
  assert.equal(dispatchesTo(/vol-run\.yml\/dispatches$/).length, 2);
  assert.equal(forks()[0].state, 'active');
  env.DB.raw.exec(`UPDATE assignments SET state = 'failed'`);
  env.DB.raw.exec('DELETE FROM live_wus');
  gh.dispatchSeq = [502, 500];
  gh.calls.length = 0;
  assert.equal((await schedule(env, { only: 'alice/-K-NOT_THEORY' })).assigned, 0);
  assert.equal(dispatchesTo(/vol-run\.yml\/dispatches$/).length, 2);
  assert.equal(forks()[0].state, 'active');
  assert.equal(all(`SELECT v FROM settings WHERE k = 'backoff:alice/-K-NOT_THEORY'`).length, 1);
  gh.dispatchSeq = [422, 204];
  gh.calls.length = 0;
  await schedule(env, { only: 'alice/-K-NOT_THEORY' });
  assert.equal(dispatchesTo(/vol-run\.yml\/dispatches$/).length, 1, 'a 4xx is not retried');
  assert.equal(forks()[0].state, 'paused');
});

test('webhook: last_webhook is written at most once a minute', async () => {
  const stored = () => env.DB.raw.prepare(`SELECT v FROM settings WHERE k = 'last_webhook'`).get()?.v;
  let n = 0;
  const orig = env.DB.prepare;
  env.DB.prepare = sql => { if (/INSERT INTO settings/.test(sql)) n++; return orig(sql); };
  await hook('ping', {});
  assert.equal(n, 1);
  assert.equal(stored(), '2026-12-02T12:00:00Z ping');
  env.CLOCK = () => T0 + 30e3;
  await hook('push', {});
  await hook('push', {});
  assert.equal(n, 1);
  env.CLOCK = () => T0 + 61e3;
  await hook('push', {});
  assert.equal(n, 2);
  assert.equal(stored(), '2026-12-02T12:01:01Z push');
});

test('a new fork is served at once, without waiting for the next tick; a paused scheduler is respected', async () => {
  const waiting = [];
  const reg = (id, name) => {
    gh.repos[name] = repoInfo(name);
    const body = JSON.stringify(installed(id, [name]));
    return worker.fetch(new Request('https://c.example/webhook', { method: 'POST', body,
      headers: { 'X-Hub-Signature-256': sign(body), 'X-GitHub-Event': 'installation' } }), env, { waitUntil: p => waiting.push(p) });
  };
  await reg(7, 'alice/-K-NOT_THEORY');
  await Promise.all(waiting);
  assert.equal(all('SELECT repo FROM assignments').length, 1);
  assert.equal(dispatchesTo(/vol-run\.yml\/dispatches$/).length, 1);
  await env.DB.prepare(`INSERT INTO settings (k, v) VALUES ('paused', '1')`).run();
  waiting.length = 0;
  await reg(8, 'bob/-K-NOT_THEORY');
  await Promise.all(waiting);
  assert.equal(all('SELECT repo FROM assignments').length, 1, 'paused: bob waits');
});

test('the default interval is 5 minutes', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.equal((await schedule(env, { cron: true })).assigned, 1);
  env.CLOCK = () => T0 + 4 * 60e3;
  assert.equal((await schedule(env, { cron: true })).skipped, 'interval');
  env.CLOCK = () => T0 + 5 * 60e3;
  assert.equal((await schedule(env, { cron: true })).skipped, undefined);
  const st = await (await worker.fetch(new Request('https://c.example/status'), env)).json();
  assert.equal(st.totals.every_min, 5);
});

test('schedule: the taken and accepted work units are read once per pass, not once per fork', async () => {
  for (let i = 1; i <= 6; i++) await addFork(i, `u${i}/-K-NOT_THEORY`);
  let taken = 0, held = 0;
  const orig = env.DB.prepare;
  env.DB.prepare = sql => { if (/SELECT wu FROM live_wus/.test(sql)) taken++; if (/SELECT wu FROM accepted/.test(sql)) held++; return orig(sql); };
  assert.equal((await schedule(env)).assigned, 6);
  assert.equal(taken, 1);
  assert.equal(held, 1);
});

test('/status: all live assignments and the 20 latest finished ones, in few database reads', async () => {
  const pad = n => String(n).padStart(32, '0');
  const ins = (id, repo, state, created) => env.DB.raw.exec(`INSERT INTO assignments (id, campaign, repo, wus, state, created, deadline, finished) VALUES
    ('${id}', 'C', '${repo}', '[1]', '${state}', '${created}', 'x', '${created}')`);
  for (let i = 0; i < 50; i++) ins(pad(i), `old${i}/x`, 'done', new Date(T0 - (100 + i) * 3600e3).toISOString());
  // live ones, older than every finished one: the old LIMIT 40 by date would have hidden them
  for (let i = 0; i < 3; i++) ins(pad(100 + i), `live${i}/x`, ['dispatched', 'running', 'collecting'][i], new Date(T0 - (1000 + i) * 3600e3).toISOString());
  for (let i = 0; i < 40; i++) {
    env.DB.raw.exec(`INSERT INTO progress (assignment, R, state) VALUES ('${pad(i)}', 1, 'done'), ('${pad(i)}', 2, 'pending')`);
    env.DB.raw.exec(`INSERT INTO jobs (assignment, job_id, status) VALUES ('${pad(i)}', 1, 'completed')`);
  }
  env.DB.raw.exec(`INSERT INTO progress (assignment, R, state) VALUES ('${pad(101)}', 5, 'running')`);
  let reads = 0;
  const orig = env.DB.prepare;
  env.DB.prepare = sql => { reads++; return orig(sql); };
  const st = await (await worker.fetch(new Request('https://c.example/status'), env)).json();
  assert.ok(reads <= 8, `${reads} database calls`);
  assert.equal(st.assignments.filter(a => ['dispatched', 'running', 'collecting'].includes(a.state)).length, 3);
  assert.equal(st.assignments.length, 23);
  assert.equal(st.assignments.filter(a => a.state === 'done').length, 20);
  assert.deepEqual(st.assignments.find(a => a.id === pad(101)).parts, { 5: { state: 'running', seconds: null, nodes: null, since: null } });
  const done0 = st.assignments.find(a => a.id === pad(0));
  assert.deepEqual(done0.parts, {}, 'finished assignments skip reading progress rows on /status');
  assert.deepEqual(done0.jobs, { queued: 0, in_progress: 0, completed: 0 });
  assert.equal(st.assignments.find(a => a.id === pad(30)), undefined, 'older finished ones are not shown');
});

test('/status: kept for 60 seconds in the isolate and in caches.default', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  const store = new Map();
  globalThis.caches = { default: {
    match: async req => { const r = store.get(req.url); return r ? r.clone() : undefined; },
    put: async (req, res) => { store.set(req.url, res); },
  } };
  let reads = 0;
  const orig = env.DB.prepare;
  env.DB.prepare = sql => { reads++; return orig(sql); };
  const get = () => worker.fetch(new Request('https://c.example/status'), env, { waitUntil: () => {} });
  try {
    const first = await (await get()).json();
    const n = reads;
    assert.ok(n > 0);
    assert.equal(store.size, 1);
    await get();
    assert.equal(reads, n, 'the second answer comes from the cache');
    resetCaches();                       // another isolate: no memory, but the data centre cache answers
    assert.deepEqual(await (await get()).json(), first);
    assert.equal(reads, n);
  } finally { delete globalThis.caches; }
  // without caches (workers.dev) the isolate memory still holds it for 15 seconds
  resetCaches();
  reads = 0;
  await get();
  const n = reads;
  await get();
  assert.equal(reads, n);
  env.CLOCK = () => T0 + 61e3;
  await get();
  assert.ok(reads > n);
});

test('prune: progress and jobs of assignments that ended more than 6 hours ago are deleted, every 6 hours', async () => {
  const { prune } = mod;
  const hr = 3600e3;
  const ins = (id, state, ago) => {
    env.DB.raw.exec(`INSERT INTO assignments (id, campaign, repo, wus, state, created, finished) VALUES ('${id}', 'C', 'r/${id}', '[1]', '${state}', 'x', '${new Date(T0 - ago).toISOString()}')`);
    env.DB.raw.exec(`INSERT INTO progress (assignment, R, state) VALUES ('${id}', 1, 'done')`);
    env.DB.raw.exec(`INSERT INTO jobs (assignment, job_id, status) VALUES ('${id}', 1, 'completed')`);
  };
  ins('old', 'done', 8 * hr);
  ins('oldfail', 'failed', 30 * 24 * hr);
  ins('recent', 'done', 2 * hr);
  ins('live', 'running', 30 * 24 * hr);       // live: never pruned
  assert.deepEqual(await prune(env), { skipped: false });
  assert.deepEqual(all('SELECT DISTINCT assignment FROM progress ORDER BY 1').map(r => r.assignment), ['live', 'recent']);
  assert.deepEqual(all('SELECT DISTINCT assignment FROM jobs ORDER BY 1').map(r => r.assignment), ['live', 'recent']);
  assert.equal(all('SELECT * FROM assignments').length, 4, 'the assignments themselves stay');
  ins('x', 'done', 1 * hr);                     // newer than watermark, aged out after next 6h window
  assert.deepEqual(await prune(env), { skipped: true });
  assert.equal(all(`SELECT * FROM progress WHERE assignment = 'x'`).length, 1);
  env.CLOCK = () => T0 + 6 * hr + 1000;
  assert.deepEqual(await prune(env), { skipped: false });
  assert.equal(all(`SELECT * FROM progress WHERE assignment = 'x'`).length, 0);
  assert.deepEqual(all('SELECT DISTINCT assignment FROM progress ORDER BY 1').map(r => r.assignment), ['live']);
  assert.equal(all(`SELECT v FROM settings WHERE k = 'last_pruned_finished'`).length, 1);
});

test('the cron entry runs the prune and then the scheduler', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  const waiting = [];
  await worker.scheduled({}, env, { waitUntil: p => waiting.push(p) });
  await Promise.all(waiting);
  assert.equal(all(`SELECT v FROM settings WHERE k = 'last_prune'`).length, 1);
  assert.equal(all('SELECT * FROM assignments').length, 1);
});

test('admin: work units per assignment are limited by the campaign (min(2048 / wu_size, 512)); the deadline is at most 24 hours', async () => {
  withAdmin();
  const set = async settings => (await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'settings', settings } })).json());
  assert.equal((await set({ assignment_wus: 256 })).ok, true);            // wu_size 8: 2048 / 8 = 256
  assert.match((await set({ assignment_wus: 257 })).error, /1 to 256/);
  gh.campaign.wu_size = 2;                                               // min(2048 / 2, 512) = 512
  assert.equal((await set({ assignment_wus: 512 })).ok, true);
  assert.match((await set({ assignment_wus: 513 })).error, /1 to 512/);
  gh.campaign.wu_size = 64;                                              // 2048 / 64 = 32
  assert.match((await set({ assignment_wus: 33 })).error, /1 to 32/);
  assert.equal((await set({ assignment_wus: 32 })).ok, true);
  assert.equal((await set({ assignment_wus: '' })).ok, true);
  assert.equal((await set({ deadline_hours: 24 })).ok, true);
  assert.match((await set({ deadline_hours: 25 })).error, /1 to 24/);
  assert.match((await set({ deadline_hours: 72 })).error, /1 to 24/);
  // a stored value that is too large for the campaign is cut by the scheduler
  await addFork(7, 'alice/-K-NOT_THEORY');
  gh.campaign.wu_size = 8;
  env.DB.raw.exec(`DELETE FROM settings`);
  env.DB.raw.exec(`INSERT INTO settings (k, v) VALUES ('target_run_minutes', '0'), ('assignment_wus', '400'), ('deadline_hours', '72')`);
  gh.status.need0 = Array.from({ length: 400 }, (_, i) => i);
  await schedule(env, {});
  const a = all('SELECT wus, deadline FROM assignments')[0];
  assert.equal(JSON.parse(a.wus).length, 256);
  assert.equal(Date.parse(a.deadline), T0 + 24 * 3600e3);
});

test('admin: the campaign of the same call is used for the work unit limit', async () => {
  withAdmin();
  const other = structuredClone(CAMPAIGN);
  other.wu_size = 64;
  extraRoutes([[/campaigns\/OTHER\/campaign\.json$/, () => reply(other)]]);
  env.CAMPAIGN_URL = 'https://raw.example/campaigns/C/campaign.json';
  env.STATUS_URL = 'https://raw.example/ledger/C/status.json';
  const r = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'settings', settings: { campaign: 'OTHER', assignment_wus: 33 } } })).json();
  assert.match(r.error, /1 to 32/);
});

test('admin: an unknown Access key id forces a refetch of the keys at most once a minute', async () => {
  withAdmin();
  let certs = 0;
  extraRoutes([[/cloudflareaccess\.com\/cdn-cgi\/access\/certs$/, () => { certs++; return reply(accessJwks); }]]);
  const badKid = () => {
    const t = Math.floor(T0 / 1000);
    const head = b64u(JSON.stringify({ alg: 'RS256', kid: 'unknown' }));
    const body = b64u(JSON.stringify({ iss: 'https://team.cloudflareaccess.com', aud: ['aud-tag'], email: 'op@example.org', exp: t + 600 }));
    return `${head}.${body}.${b64u(new Uint8Array(256))}`;
  };
  await adminReq('/admin');
  const before = certs;
  for (let i = 0; i < 5; i++) assert.equal((await adminReq('/admin', { token: badKid() })).status, 403);
  assert.equal(certs, before, 'no fetch for unknown key ids in the first minute');
  env.CLOCK = () => T0 + 61e3;
  for (let i = 0; i < 5; i++) await adminReq('/admin', { token: badKid() });
  assert.equal(certs, before + 1);
});

test('admin: recollect passes the work units of the assignment', async () => {
  withAdmin();
  const id = await oneAssignment();
  env.DB.raw.exec(`UPDATE assignments SET run_id = 4242`);
  gh.calls.length = 0;
  const r = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'assignment', id, action: 'recollect' } })).json();
  assert.equal(r.ok, true);
  assert.equal(collectCalls()[0].body.inputs.wus, '0,1,2');
});

test('orderHint: costliest first by the nearest finished part; nothing without enough data', () => {
  assert.equal(orderHint([8, 9, 10], [[0, 5]]), '');
  const costs = [[0, 100], [1, 90], [6, 1], [7, 2], [20, 50]];
  assert.equal(orderHint([2, 5, 8, 19], costs), '2,19,8,5');   // 2 ~ R1 (90), 19 ~ R20 (50), 8 ~ R7 (2), 5 ~ R6 (1)
});

test('admin: a dry run sends work unit 0 of the test campaign to one fork, even when it is done', async () => {
  withAdmin();
  await addFork(7, 'alice/-K-NOT_THEORY');
  gh.status.need0 = [5];
  const r = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'dryrun', repo: 'alice/-K-NOT_THEORY' } })).json();
  assert.equal(r.assigned, 1, JSON.stringify(r));
  const d = gh.calls.find(c => /alice\/-K-NOT_THEORY\/actions\/workflows\/vol-run.yml\/dispatches/.test(c.url));
  assert.equal(d.body.inputs.wus, '0');
  assert.ok(events().some(e => /dry run/.test(e.detail)));
});

test('admin: campaign commands start vol-campaign with the spec; "main" becomes the commit of main', async () => {
  withAdmin();
  extraRoutes([[/\/repos\/[^/]+\/[^/]+\/commits\/main$/, () => reply({ sha: 'f'.repeat(40) })]]);
  let r = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'campaign', spec: { action: 'update', id: 'N36-pilot', min_commit: 'main' } } })).json();
  assert.equal(r.ok, true, JSON.stringify(r));
  const d = gh.calls.find(c => /vol-campaign.yml\/dispatches$/.test(c.url));
  assert.deepEqual(JSON.parse(d.body.inputs.spec), { action: 'update', id: 'N36-pilot', min_commit: 'f'.repeat(40) });
  r = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'campaign', spec: { action: 'drop', id: 'x' } } })).json();
  assert.match(r.error, /spec/);
});

test('/status tells the page what a part is (N, the knots tested) and when a running part started', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  const st = await (await worker.fetch(new Request('https://c.example/status'), env)).json();
  assert.equal(st.info.N, gh.campaign.N);
  assert.ok(Array.isArray(st.info.targets));
  const a = st.assignments[0];
  assert.equal(a.repo, 'alice/-K-NOT_THEORY');
  assert.ok(Object.values(a.parts).every(p => typeof p.since === 'string'));
});

test('/badge/<owner>.svg shows the work units recorded for the account', async () => {
  gh.status.credit = { Alice: 3 };
  const r = await worker.fetch(new Request('https://c.example/badge/alice.svg'), env);
  assert.equal(r.status, 200);
  assert.equal(r.headers.get('Content-Type'), 'image/svg+xml');
  assert.match(await r.text(), /3 work units/);
  assert.match(await (await worker.fetch(new Request('https://c.example/badge/nobody.svg'), env)).text(), /0 work units/);
  assert.equal((await worker.fetch(new Request('https://c.example/badge/a%3Cb.svg'), env)).status, 404);
});

test('/admin: ADMIN_TOKEN login form, cookie session, bearer auth, wrong token, and logout', async () => {
  const tokenEnv = { ...env, ADMIN_TOKEN: 'super-secret-admin-token', ACCESS_TEAM: '', ACCESS_AUD: '', ADMIN_EMAILS: '' };
  // Unauthenticated GET /admin shows login form
  const form = await worker.fetch(new Request('https://c.example/admin'), tokenEnv);
  assert.equal(form.status, 401);
  assert.match(await form.text(), /name="token"/);
  // Unauthenticated API call is refused
  assert.equal((await worker.fetch(new Request('https://c.example/admin/api/state', { headers: { 'X-Admin': '1' } }), tokenEnv)).status, 403);
  // Wrong token is refused
  const bad = await worker.fetch(new Request('https://c.example/admin/login', {
    method: 'POST', headers: { 'Content-Type': 'application/x-www-form-urlencoded' }, body: 'token=wrong',
  }), tokenEnv);
  assert.equal(bad.status, 403);
  // Correct token sets HttpOnly SameSite=Strict cookie and redirects
  const ok = await worker.fetch(new Request('https://c.example/admin/login', {
    method: 'POST', headers: { 'Content-Type': 'application/x-www-form-urlencoded' }, body: 'token=super-secret-admin-token',
  }), tokenEnv);
  assert.equal(ok.status, 303);
  const setCookie = ok.headers.get('Set-Cookie') || '';
  assert.match(setCookie, /pandmonium_admin=[0-9a-f]{64}/);
  assert.match(setCookie, /HttpOnly/);
  assert.match(setCookie, /SameSite=Strict/);
  const cookiePair = setCookie.split(';')[0];
  // Cookie grants access to /admin and /admin/api/state (with X-Admin: 1)
  const page = await worker.fetch(new Request('https://c.example/admin', { headers: { Cookie: cookiePair } }), tokenEnv);
  assert.equal(page.status, 200);
  const st = await worker.fetch(new Request('https://c.example/admin/api/state', { headers: { Cookie: cookiePair, 'X-Admin': '1' } }), tokenEnv);
  assert.equal(st.status, 200);
  assert.equal((await st.json()).who, 'admin');
  // Bearer header also works
  const bearer = await worker.fetch(new Request('https://c.example/admin/api/state', {
    headers: { Authorization: 'Bearer super-secret-admin-token', 'X-Admin': '1' },
  }), tokenEnv);
  assert.equal(bearer.status, 200);
  // Logout clears cookie
  const out = await worker.fetch(new Request('https://c.example/admin/logout'), tokenEnv);
  assert.equal(out.status, 303);
  assert.match(out.headers.get('Set-Cookie') || '', /Max-Age=0/);
});

test('start-search: dispatches vol-build when campaign is missing/unpinned, schedules immediately when pinned', async () => {
  withAdmin();
  await addFork(7, 'alice/-K-NOT_THEORY');
  // Case 1: unpinned/new campaign -> dispatches vol-build.yml with create_spec
  gh.calls.length = 0;
  let r = await (await adminReq('/admin/api/command', {
    method: 'POST', body: { cmd: 'start-search', id: 'N42', N: 42, P: 0, wu_size: 16, assignment_wus: 8 },
  })).json();
  assert.equal(r.ok, true, JSON.stringify(r));
  assert.equal(r.fast, false);
  const buildCall = gh.calls.find(c => /vol-build\.yml\/dispatches$/.test(c.url));
  assert.ok(buildCall, 'expected vol-build.yml dispatch');
  const spec = JSON.parse(buildCall.body.inputs.create_spec);
  assert.deepEqual(spec, { id: 'N42', N: 42, P: 0, wu_size: 16, assignment_wus: 8, mode: 'range' });
  assert.equal(all(`SELECT v FROM settings WHERE k = 'campaign'`)[0].v, 'N42');
  assert.equal(all(`SELECT v FROM settings WHERE k = 'paused'`)[0]?.v || '', '');

  // Case 2: campaign already exists, open=true, pinned check42 -> fast path schedules immediately
  const pinnedCamp = {
    open: true,
    runner: {
      min_commit: 'a'.repeat(40),
      source_commit: 'a'.repeat(40),
      check42: { url: `https://github.com/${REPO}/releases/download/check42-aaaaaaaaaaaa/check42-aaaaaaaaaaaa`, sha256: 'b'.repeat(64) },
    },
  };
  extraRoutes([[/\/contents\/research\/exact\/volunteer\/campaigns\/N36-pilot\/campaign\.json/, () =>
    reply({ content: Buffer.from(JSON.stringify(pinnedCamp)).toString('base64') })]]);
  gh.calls.length = 0;
  r = await (await adminReq('/admin/api/command', {
    method: 'POST', body: { cmd: 'start-search', id: 'N36-pilot', N: 36, P: 0, wu_size: 16, assignment_wus: 8 },
  })).json();
  assert.equal(r.ok, true, JSON.stringify(r));
  assert.equal(r.fast, true);
  assert.equal(r.assigned, 1);
  assert.equal(gh.calls.filter(c => /vol-build\.yml\/dispatches$/.test(c.url)).length, 0);
});

test('webhook: successful vol-build.yml completion triggers schedule immediately', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  const waiting = [];
  const body = JSON.stringify({
    action: 'completed',
    repository: { full_name: REPO },
    workflow_run: { id: 999, path: '.github/workflows/vol-build.yml', conclusion: 'success' },
  });
  const res = await worker.fetch(new Request('https://c.example/webhook', {
    method: 'POST', body, headers: { 'X-Hub-Signature-256': sign(body), 'X-GitHub-Event': 'workflow_run' },
  }), env, { waitUntil: p => waiting.push(p) });
  assert.equal(res.status, 200);
  await Promise.all(waiting);
  assert.equal(all('SELECT repo FROM assignments').length, 1);
  assert.ok(dispatchesTo(/vol-run\.yml\/dispatches$/).length >= 1);
});

test('main repo (env.REPO): accepted as a contributing fork, auto-registered, dispatched vol-run, and collected', async () => {
  // 1. Auto-registration on schedule() when env.REPO is already installed (with fork: false)
  gh.repos[REPO] = repoInfo(REPO, { fork: false, parent: undefined, private: false, default_branch: 'main' });
  const r = await schedule(env, {});
  assert.equal(r.assigned, 1);
  assert.deepEqual(forks().map(f => ({ repo: f.repo, state: f.state })), [{ repo: REPO, state: 'active' }]);
  assert.equal(dispatchesTo(/chai314\/-K-NOT_THEORY\/actions\/workflows\/vol-run\.yml\/dispatches$/).length, 1);

  // 2. vol-run.yml completion on env.REPO dispatches vol-collect.yml (not ignored!)
  const a = all('SELECT * FROM assignments')[0];
  gh.calls.length = 0;
  const runBody = JSON.stringify({
    action: 'completed',
    repository: { full_name: REPO },
    workflow_run: {
      id: 777,
      path: '.github/workflows/vol-run.yml',
      display_title: `knot ${a.id}`,
      conclusion: 'success',
    },
  });
  const res = await worker.fetch(new Request('https://c.example/webhook', {
    method: 'POST', body: runBody, headers: { 'X-Hub-Signature-256': sign(runBody), 'X-GitHub-Event': 'workflow_run' },
  }), env, { waitUntil: () => {} });
  assert.equal(res.status, 200);
  assert.equal(gh.calls.filter(c => /vol-collect\.yml\/dispatches$/.test(c.url)).length, 1);

  // 3. Explicit admin pause on env.REPO is NOT overwritten by ensureOwnFork on subsequent schedule()
  env.DB.raw.exec(`UPDATE forks SET state = 'paused', suspended_reason = 'manual' WHERE repo = '${REPO}'`);
  await schedule(env, {});
  assert.equal(forks().find(f => f.repo === REPO).state, 'paused');
});

test('budget: 0 means unlimited (default), positive value caps runs_today; /admin/api/state includes live_progress', async () => {
  withAdmin();
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.equal(all('SELECT budget_runs_per_day FROM forks')[0].budget_runs_per_day, 0);
  // Seed 8 finished runs today; unlimited (0) still dispatches!
  for (let i = 0; i < 8; i++) {
    const id = String(i + 1).padStart(32, '0');
    env.DB.raw.exec(`INSERT INTO assignments (id, campaign, repo, wus, state, created, finished)
      VALUES ('${id}', 'C', 'alice/-K-NOT_THEORY', '[${i}]', 'done', '${new Date(T0 - 60e3).toISOString()}', '${new Date(T0 - 30e3).toISOString()}')`);
  }
  assert.equal((await schedule(env, {})).assigned, 1);
  // Check live_progress is returned by /admin/api/state (computed from wus * wu_size even with lazy progress rows)
  const live = all(`SELECT id FROM assignments WHERE state = 'dispatched'`)[0];
  env.DB.raw.prepare(`INSERT INTO progress (assignment, R, state, seconds, nodes, updated) VALUES (?, 0, 'done', 12, 100, ?)`).run(live.id, new Date(T0).toISOString());
  const st = await (await adminReq('/admin/api/state')).json();
  assert.ok(st.live_progress && st.live_progress[live.id]);
  assert.equal(st.live_progress[live.id].done_parts, 1);
  assert.equal(st.live_progress[live.id].total_parts, 24);
  const alice = st.forks.find(f => f.repo === 'alice/-K-NOT_THEORY');
  assert.equal(alice.recent_bad, 0);
  assert.equal(alice.last_state, 'done');
  // Finish that assignment; even with legacy budget_runs_per_day = 6 in D1, no cap is enforced
  env.DB.raw.exec(`UPDATE assignments SET state = 'done', finished = '${new Date(T0).toISOString()}' WHERE id = '${live.id}'`);
  env.DB.raw.exec(`DELETE FROM live_wus WHERE assignment = '${live.id}'`);
  await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'fork', repo: 'alice/-K-NOT_THEORY', action: 'budget', budget: 6 } });
  assert.equal((await schedule(env, {})).assigned, 1);
});

test('/admin/api/state: ci_runs shows live step progress and pending_ci persists until run appears', async () => {
  withAdmin();
  // 1. start-search dispatches vol-build -> pending_ci saved in D1
  const r = await (await adminReq('/admin/api/command', {
    method: 'POST', body: { cmd: 'start-search', id: 'N42', N: 42, P: 0, wu_size: 16, assignment_wus: 8 },
  })).json();
  assert.equal(r.ok, true);
  assert.equal(r.fast, false);
  const rawPending = all(`SELECT v FROM settings WHERE k = 'pending_ci'`)[0]?.v;
  assert.ok(rawPending, 'expected pending_ci in settings');
  assert.equal(JSON.parse(rawPending).workflow, 'vol-build');

  // 2. Before GitHub lists the run, /admin/api/state exposes pending_ci
  extraRoutes([[/\/actions\/runs\?per_page=15$/, () => reply({ workflow_runs: [] })]]);
  let st = await (await adminReq('/admin/api/state')).json();
  assert.equal(st.pending_ci?.workflow, 'vol-build');
  assert.deepEqual(st.ci_runs, []);

  // 3. Once GitHub lists the in_progress vol-build.yml run, ci_runs has live step progress and pending_ci clears
  const createdAt = new Date(T0 + 1000).toISOString();
  extraRoutes([
    [/\/actions\/runs\?per_page=15$/, () => reply({ workflow_runs: [
      { id: 555, path: '.github/workflows/vol-build.yml', display_title: 'vol-build', status: 'in_progress', conclusion: null, created_at: createdAt, updated_at: createdAt, html_url: `https://github.com/${REPO}/actions/runs/555` },
      { id: 554, path: '.github/workflows/pages.yml', display_title: 'pages', status: 'completed', conclusion: 'success', created_at: createdAt, updated_at: createdAt, html_url: `https://github.com/${REPO}/actions/runs/554` },
    ] })],
    [/\/actions\/runs\/555\/jobs\?per_page=10$/, () => reply({ jobs: [{
      name: 'build', status: 'in_progress',
      steps: [
        { number: 1, name: 'resolve commit', status: 'completed' },
        { number: 2, name: 'build check42', status: 'in_progress' },
        { number: 3, name: 'publish release', status: 'queued' },
      ],
    }] })],
  ]);
  st = await (await adminReq('/admin/api/state')).json();
  assert.equal(st.pending_ci, null, 'pending_ci should clear once matching run appears');
  assert.equal(st.ci_runs.length, 1, 'non-vol-* workflows should be filtered out');
  assert.equal(st.ci_runs[0].workflow, 'vol-build');
  assert.equal(st.ci_runs[0].current_step, 'build check42');
  assert.equal(st.ci_runs[0].step_num, 2);
  assert.equal(st.ci_runs[0].step_total, 3);
});

test('admin: rejects wu_size * assignment_wus > 2048; cancel-all pauses scheduler and cancels active runs', async () => {
  withAdmin();
  // 1. start-search rejects > 2048 parts per run
  let r = await (await adminReq('/admin/api/command', {
    method: 'POST', body: { cmd: 'start-search', id: 'N48', N: 48, P: 0, wu_size: 64, assignment_wus: 33 },
  })).json();
  assert.match(r.error, /2048/);
  // campaign also rejects > 2048 parts per run
  r = await (await adminReq('/admin/api/command', {
    method: 'POST', body: { cmd: 'campaign', spec: { action: 'new', id: 'N48', N: 48, P: 0, wu_size: 64, assignment_wus: 33 } },
  })).json();
  assert.match(r.error, /2048/);

  // 2. cancel-all pauses scheduler and cancels all live assignments
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  assert.equal((await schedule(env, {})).assigned, 2);
  r = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'cancel-all' } })).json();
  assert.equal(r.ok, true);
  assert.equal(r.cancelled, 2);
  assert.equal(all(`SELECT v FROM settings WHERE k = 'paused'`)[0].v, '1');
  assert.equal(all(`SELECT * FROM assignments WHERE state IN ('dispatched','running','collecting')`).length, 0);
  assert.equal(all('SELECT * FROM live_wus').length, 0);
});

test('/collected respects paused = 1; admin-paused fork stays paused past retry window', async () => {
  withAdmin();
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  // Dispatch 1 assignment to alice, then pause scheduler
  assert.equal((await schedule(env, { only: 'alice/-K-NOT_THEORY' })).assigned, 1);
  const a = all('SELECT * FROM assignments')[0];
  env.DB.raw.exec(`INSERT OR REPLACE INTO settings (k, v) VALUES ('paused', '1')`);
  const waiting = [];
  const res = await worker.fetch(new Request('https://c.example/collected', {
    method: 'POST',
    headers: { Authorization: `Bearer ${env.COLLECTOR_TOKEN}`, 'Content-Type': 'application/json' },
    body: JSON.stringify({ assignment: a.id, accepted: true, error: false, reason: '', wus_accepted: JSON.parse(a.wus), wus_unfinished: [], wus_disputed: [] }),
  }), env, { waitUntil: p => waiting.push(p) });
  assert.equal(res.status, 200);
  await Promise.all(waiting);
  assert.equal(all(`SELECT * FROM assignments WHERE state IN ('dispatched','running','collecting')`).length, 0, 'paused scheduler must not dispatch on /collected');

  // Admin-paused fork stays paused past 6h; system-paused fork auto-resumes
  env.DB.raw.exec(`DELETE FROM settings WHERE k = 'paused'`);
  await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'fork', repo: 'alice/-K-NOT_THEORY', action: 'pause' } });
  const old = new Date(T0 - 8 * 3600e3).toISOString();
  env.DB.raw.exec(`UPDATE forks SET updated = '${old}' WHERE repo = 'alice/-K-NOT_THEORY'`);
  env.DB.raw.exec(`UPDATE forks SET state = 'paused', suspended_reason = 'dispatch failed (status 403)', updated = '${old}' WHERE repo = 'bob/-K-NOT_THEORY'`);
  await schedule(env, {});
  assert.equal(forks().find(f => f.repo === 'alice/-K-NOT_THEORY').state, 'paused', 'admin-paused fork must stay paused');
  assert.equal(forks().find(f => f.repo === 'bob/-K-NOT_THEORY').state, 'active', 'system-paused fork should auto-resume');
});

test('auto-sync: behind fork is synced via merge-upstream and dispatched in the same schedule() pass', async () => {
  const MIN = 'b'.repeat(40);
  gh.campaign.runner.min_commit = MIN;
  await addFork(7, 'alice/-K-NOT_THEORY');
  env.DB.raw.exec(`UPDATE forks SET state = 'needs_sync', suspended_reason = 'older than min_commit' WHERE repo = 'alice/-K-NOT_THEORY'`);
  const baseFetch = globalThis.fetch;
  globalThis.fetch = async (url, init = {}) => {
    const u = String(url);
    if (u.includes(`/repos/alice/-K-NOT_THEORY/compare/${MIN}...main`)) {
      gh.calls.push({ method: init.method || 'GET', url: u });
      return new Response(JSON.stringify({ status: 'behind' }), { status: 200 });
    }
    if (u.endsWith('/repos/alice/-K-NOT_THEORY/merge-upstream')) {
      gh.calls.push({ method: init.method || 'GET', url: u, body: init.body ? JSON.parse(init.body) : undefined });
      return new Response(JSON.stringify({ message: 'Successfully fetched and fast-forwarded from upstream.' }), { status: 200 });
    }
    return baseFetch(url, init);
  };
  const r = await schedule(env, {});
  assert.equal(r.assigned, 1, 'synced fork should receive work in the same pass');
  const syncCall = gh.calls.find(c => c.method === 'POST' && c.url.endsWith('/repos/alice/-K-NOT_THEORY/merge-upstream'));
  assert.ok(syncCall, 'expected POST merge-upstream');
  assert.equal(syncCall.body?.branch, 'main');
  const f = forks().find(x => x.repo === 'alice/-K-NOT_THEORY');
  assert.equal(f.state, 'active');
  assert.equal(f.suspended_reason, null);
});

test('auto-sync: 403 and 409 from merge-upstream fall back to needs_sync with descriptive reason', async () => {
  const MIN = 'b'.repeat(40);
  gh.campaign.runner.min_commit = MIN;
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  const baseFetch = globalThis.fetch;
  globalThis.fetch = async (url, init = {}) => {
    const u = String(url);
    if (u.includes(`/compare/${MIN}...main`)) {
      return new Response(JSON.stringify({ status: 'behind' }), { status: 200 });
    }
    if (u.endsWith('/repos/alice/-K-NOT_THEORY/merge-upstream')) {
      return new Response(JSON.stringify({ message: 'Resource not accessible by integration' }), { status: 403 });
    }
    if (u.endsWith('/repos/bob/-K-NOT_THEORY/merge-upstream')) {
      return new Response(JSON.stringify({ message: 'Conflict' }), { status: 409 });
    }
    return baseFetch(url, init);
  };
  const r = await schedule(env, {});
  assert.equal(r.assigned, 0);
  const alice = forks().find(x => x.repo === 'alice/-K-NOT_THEORY');
  const bob = forks().find(x => x.repo === 'bob/-K-NOT_THEORY');
  assert.equal(alice.state, 'needs_sync');
  assert.match(alice.suspended_reason, /403|Contents\+Workflows/);
  assert.equal(bob.state, 'needs_sync');
  assert.match(bob.suspended_reason, /conflict|Discard commits/i);
});

test('auto-sync: push webhook on main proactively calls merge-upstream on installed forks', async () => {
  await addFork(1, REPO);
  await addFork(7, 'alice/-K-NOT_THEORY');
  const baseFetch = globalThis.fetch;
  globalThis.fetch = async (url, init = {}) => {
    const u = String(url);
    if (u.endsWith('/merge-upstream')) {
      gh.calls.push({ method: init.method || 'GET', url: u, body: init.body ? JSON.parse(init.body) : undefined });
      return new Response(JSON.stringify({ message: 'ok' }), { status: 200 });
    }
    return baseFetch(url, init);
  };
  const waiting = [];
  const raw = JSON.stringify({ ref: 'refs/heads/main', repository: { full_name: REPO } });
  const res = await worker.fetch(new Request('https://c.example/webhook', {
    method: 'POST',
    headers: { 'X-GitHub-Event': 'push', 'X-Hub-Signature-256': sign(raw), 'Content-Type': 'application/json' },
    body: raw,
  }), env, { waitUntil: p => waiting.push(p) });
  assert.equal(res.status, 200);
  await Promise.all(waiting);
  const syncCalls = gh.calls.filter(c => c.method === 'POST' && c.url.endsWith('/merge-upstream'));
  assert.equal(syncCalls.length, 1, 'should sync external fork and skip env.REPO');
  assert.match(syncCalls[0].url, /\/repos\/alice\/-K-NOT_THEORY\/merge-upstream$/);
});

test('strided WU dealing: interleaves open WUs evenly across multiple idle forks', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  gh.campaign.runner.assignment_wus = 4;
  gh.status.need0 = Array.from({ length: 8 }, (_, i) => i);
  const r = await schedule(env, {});
  assert.equal(r.assigned, 2);
  const asgs = all('SELECT repo, wus FROM assignments ORDER BY repo');
  const aliceWus = JSON.parse(asgs.find(a => a.repo === 'alice/-K-NOT_THEORY').wus);
  const bobWus = JSON.parse(asgs.find(a => a.repo === 'bob/-K-NOT_THEORY').wus);
  assert.deepEqual(aliceWus, [0, 2, 4, 6]);
  assert.deepEqual(bobWus, [1, 3, 5, 7]);
});

test('cancelled run: collects when a non-expired result artifact exists, fails immediately otherwise', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  assert.equal((await schedule(env, {})).assigned, 2);
  const asgs = all('SELECT * FROM assignments ORDER BY repo');
  const alice = asgs.find(a => a.repo === 'alice/-K-NOT_THEORY');
  const bob = asgs.find(a => a.repo === 'bob/-K-NOT_THEORY');
  const baseFetch = globalThis.fetch;
  globalThis.fetch = async (url, init = {}) => {
    const u = String(url);
    if (u.includes('/repos/alice/-K-NOT_THEORY/actions/runs/101/artifacts')) {
      return new Response(JSON.stringify({ artifacts: [{ name: 'result', expired: false }] }), { status: 200 });
    }
    if (u.includes('/repos/bob/-K-NOT_THEORY/actions/runs/102/artifacts')) {
      return new Response(JSON.stringify({ artifacts: [] }), { status: 200 });
    }
    return baseFetch(url, init);
  };
  const sendCompleted = (repo, runId, assignmentId) => {
    const raw = JSON.stringify({
      action: 'completed',
      repository: { full_name: repo },
      workflow_run: { id: runId, path: '.github/workflows/vol-run.yml', conclusion: 'cancelled', display_title: `knot ${assignmentId}` },
    });
    return worker.fetch(new Request('https://c.example/webhook', {
      method: 'POST',
      headers: { 'X-GitHub-Event': 'workflow_run', 'X-Hub-Signature-256': sign(raw), 'Content-Type': 'application/json' },
      body: raw,
    }), env, { waitUntil: () => {} });
  };
  await sendCompleted('alice/-K-NOT_THEORY', 101, alice.id);
  await sendCompleted('bob/-K-NOT_THEORY', 102, bob.id);
  const aliceAfter = all('SELECT id, state FROM assignments').find(x => x.id === alice.id);
  const bobAfter = all('SELECT id, state, outcome FROM assignments').find(x => x.id === bob.id);
  assert.equal(aliceAfter.state, 'collecting', 'cancelled run with result artifact should trigger vol-collect');
  assert.equal(bobAfter.state, 'failed', 'cancelled run without result artifact should fail immediately');
  assert.equal(JSON.parse(bobAfter.outcome).reason, 'run cancelled');
});

test('getJson: prefers GitHub Contents API for raw.githubusercontent.com URLs and falls back on non-200', async () => {
  const rawUrl = `https://raw.githubusercontent.com/${REPO}/vol/ledger/research/exact/volunteer/ledger/N36/status.json`;
  const fresh = { campaign: 'N36', n_wus: 32, accepted: 5, need0: [5, 6, 7], need1: [], disputed: [], credit: {} };
  const stale = { campaign: 'N36', n_wus: 32, accepted: 1, need0: [1, 2, 3], need1: [], disputed: [], credit: {} };
  env.CAMPAIGN_URL = `https://raw.githubusercontent.com/${REPO}/vol/ledger/research/exact/volunteer/campaigns/N36/campaign.json`;
  env.STATUS_URL = rawUrl;
  let contentsStatus = 200;
  const baseFetch = globalThis.fetch;
  globalThis.fetch = async (url, init = {}) => {
    const u = String(url);
    if (u.startsWith(`https://api.github.com/repos/${REPO}/contents/research/exact/volunteer/ledger/N36/status.json`)) {
      assert.equal(init.headers?.Accept, 'application/vnd.github.raw+json');
      assert.match(u, /ref=vol%2Fledger/);
      return contentsStatus === 200
        ? new Response(JSON.stringify(fresh), { status: 200 })
        : new Response(JSON.stringify({ message: 'Not Found' }), { status: contentsStatus });
    }
    if (u === rawUrl) {
      return new Response(JSON.stringify(stale), { status: 200 });
    }
    if (u.startsWith(`https://api.github.com/repos/${REPO}/contents/research/exact/volunteer/campaigns/N36/campaign.json`)) {
      return new Response(JSON.stringify({ ...gh.campaign, id: 'N36' }), { status: 200 });
    }
    return baseFetch(url, init);
  };
  await addFork(7, 'alice/-K-NOT_THEORY');
  // 1. Contents API returns 200 -> uses fresh WUs ([5,6,7])
  await schedule(env, {});
  let asg = all('SELECT wus FROM assignments')[0];
  assert.deepEqual(JSON.parse(asg.wus), [5, 6, 7]);
  // 2. Contents API returns 404 -> falls back cleanly to raw.githubusercontent.com ([1,2,3])
  contentsStatus = 404;
  env.DB.raw.exec('DELETE FROM live_wus; DELETE FROM progress; DELETE FROM assignments;');
  await schedule(env, {});
  asg = all('SELECT wus FROM assignments')[0];
  assert.deepEqual(JSON.parse(asg.wus), [1, 2, 3]);
});

test('dynamic sizing: auto-sizes fast/slow parts, respects cold-start fair-share, manual mode, and tail cap', async () => {
  withAdmin();
  env.DB.raw.prepare(`DELETE FROM settings WHERE k = 'target_run_minutes'`).run();
  const seedDoneParts = (secsList) => {
    env.DB.raw.prepare(`INSERT INTO assignments (id, campaign, repo, wus, state, created, deadline, attempts, requests, finished)
      VALUES ('aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa', ?, 'seed/-K-NOT_THEORY', '[0]', 'done', '2026-12-01T00:00:00Z', '2026-12-01T06:00:00Z', 1, 0, '2026-12-01T01:00:00Z')`).run(gh.campaign.id);
    const ins = env.DB.raw.prepare(`INSERT INTO progress (assignment, R, state, seconds, nodes, updated) VALUES (?, ?, 'done', ?, 100, '2026-12-01T01:00:00Z')`);
    secsList.forEach((s, i) => ins.run('aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa', i, s));
  };
  gh.campaign.wu_size = 8;
  gh.campaign.runner.assignment_wus = 8;
  gh.status.need0 = Array.from({ length: 1000 }, (_, i) => i);
  await addFork(7, 'alice/-K-NOT_THEORY');

  // 1. Cold start (< 4 samples): fair-share ceil(1000 / 1) clamped to 2048 parts = 256 WUs
  seedDoneParts([10, 10, 10]);
  let st = await (await adminReq('/admin/api/state')).json();
  assert.equal(st.sizing.mode, 'cold-start');
  assert.equal(st.sizing.target_run_minutes, 300);
  assert.equal(st.sizing.computed_wus, 256);

  // 2. Fast parts (10s median, 300 min target => clamped to default 2048 parts/fork = 256 WUs)
  env.DB.raw.exec(`DELETE FROM progress; DELETE FROM assignments;`);
  seedDoneParts([10, 10, 10, 10, 10]);
  st = await (await adminReq('/admin/api/state')).json();
  assert.equal(st.sizing.mode, 'auto');
  assert.equal(st.sizing.med_sec, 10);
  assert.equal(st.sizing.max_parts, 2048);
  assert.equal(st.sizing.computed_wus, 256);
  assert.equal(st.sizing.computed_parts, 2048);

  // 3. Slow parts (3600s median, 300 min target => 400 parts => 50 WUs)
  env.DB.raw.exec(`DELETE FROM progress; DELETE FROM assignments;`);
  seedDoneParts([3600, 3600, 3600, 3600]);
  st = await (await adminReq('/admin/api/state')).json();
  assert.equal(st.sizing.mode, 'auto');
  assert.equal(st.sizing.computed_wus, 50);
  assert.equal(st.sizing.computed_parts, 400);

  // 4. Lowered max_parts_per_run=320 (600s median => 2400 parts => clamped to 320 parts = 40 WUs)
  await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'settings', settings: { max_parts_per_run: 320 } } });
  env.DB.raw.exec(`DELETE FROM progress; DELETE FROM assignments;`);
  seedDoneParts([600, 600, 600, 600]);
  st = await (await adminReq('/admin/api/state')).json();
  assert.equal(st.sizing.mode, 'auto');
  assert.equal(st.sizing.max_parts, 320);
  assert.equal(st.sizing.computed_wus, 40);
  assert.equal(st.sizing.computed_parts, 320);

  // 5. Fair-share tail cap: 2 active forks and only 25 open WUs => ceil(25/2) = 13 WUs each
  await addFork(8, 'bob/-K-NOT_THEORY');
  gh.status.need0 = Array.from({ length: 25 }, (_, i) => i);
  st = await (await adminReq('/admin/api/state')).json();
  assert.equal(st.sizing.computed_wus, 13);
  await schedule(env, {});
  const dispatched = all(`SELECT repo, wus FROM assignments WHERE state = 'dispatched' ORDER BY repo`);
  assert.equal(dispatched.length, 2);
  assert.equal(JSON.parse(dispatched[0].wus).length, 13);
  assert.equal(JSON.parse(dispatched[1].wus).length, 12);

  // 5b. Fair-share tail cap counts ALL active forks (busy + idle), not just idle ones
  env.DB.raw.exec(`DELETE FROM live_wus; DELETE FROM assignments WHERE repo != 'seed/-K-NOT_THEORY';`);
  await addFork(9, 'carol/-K-NOT_THEORY');
  env.DB.raw.exec(`INSERT INTO assignments (id, campaign, repo, wus, state, created, deadline, attempts, requests)
    VALUES ('bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb', '${gh.campaign.id}', 'alice/-K-NOT_THEORY', '[0]', 'running', '2026-12-01T00:00:00Z', '2026-12-01T06:00:00Z', 1, 0),
           ('cccccccccccccccccccccccccccccccc', '${gh.campaign.id}', 'bob/-K-NOT_THEORY', '[1]', 'running', '2026-12-01T00:00:00Z', '2026-12-01T06:00:00Z', 1, 0)`);
  env.DB.raw.exec(`INSERT INTO live_wus (campaign, wu, assignment) VALUES ('${gh.campaign.id}', 0, 'bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb'), ('${gh.campaign.id}', 1, 'cccccccccccccccccccccccccccccccc')`);
  gh.status.need0 = Array.from({ length: 27 }, (_, i) => i); // 25 free open WUs, 3 total active forks (only carol idle) => ceil(25/3) = 9
  await schedule(env, {});
  const carolAsg = all(`SELECT wus FROM assignments WHERE repo = 'carol/-K-NOT_THEORY' AND state = 'dispatched'`)[0];
  assert.equal(JSON.parse(carolAsg.wus).length, 9);

  // 6. Manual mode (target_run_minutes = 0): uses manual fixed assignment_wus
  const sr = await (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'settings', settings: { target_run_minutes: 0, assignment_wus: 16 } } })).json();
  assert.equal(sr.ok, true);
  gh.status.need0 = Array.from({ length: 100 }, (_, i) => i);
  st = await (await adminReq('/admin/api/state')).json();
  assert.equal(st.sizing.mode, 'manual');
  assert.equal(st.sizing.computed_wus, 16);
  assert.equal(st.sizing.computed_parts, 128);
});

test('progress: bin_done batches multiple done and failed parts in one request', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  const id = all('SELECT id FROM assignments')[0].id;
  const r = await progressReq(await oidc(), {
    assignment: id,
    event: 'bin_done',
    done: [[0, 12, 1000], [1, 15, 2000], [2, 18, 3000]],
    failed: [[3, 5]],
  });
  assert.equal(r.status, 200);
  const rowsP = all(`SELECT R, state, seconds, nodes FROM progress WHERE assignment = '${id}' ORDER BY R`);
  assert.equal(rowsP.length, 4);
  assert.deepEqual(rowsP.map(x => [x.R, x.state, x.seconds, x.nodes]), [
    [0, 'done', 12, 1000],
    [1, 'done', 15, 2000],
    [2, 'done', 18, 3000],
    [3, 'failed', 5, null],
  ]);
  assert.equal(all(`SELECT requests FROM assignments WHERE id = '${id}'`)[0].requests, 1);
});

test('range mode: each fork gets a part of the free tasks, some stay free, and collect banks partial ranges on collect', async () => {
  gh.campaign.mode = 'range';
  gh.campaign.total_tasks = 1000;
  gh.status = {
    campaign: 'C', mode: 'range', total_tasks: 1000, covered_tasks: 0,
    remaining: [[0, 1000]], n_wus: 1000, accepted: 0, need0: [], need1: [], disputed: [], credit: {},
  };
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  await addFork(9, 'carol/-K-NOT_THEORY');
  const sr = await schedule(env, {});
  assert.equal(sr.assigned, 3);
  const asgs = all(`SELECT id, repo, wus FROM assignments WHERE state = 'dispatched' ORDER BY repo`);
  assert.equal(asgs.length, 3);
  // one task for each lane; the rest is claimed
  assert.deepEqual(JSON.parse(asgs[0].wus), ['0:80']);
  assert.deepEqual(JSON.parse(asgs[1].wus), ['80:160']);
  assert.deepEqual(JSON.parse(asgs[2].wus), ['160:240']);
  // Alice finishes [0, 60) and returns with telemetry; status.json updates to remaining [[120, 1000]].
  gh.status.covered_tasks = 60;
  gh.status.remaining = [[60, 1000]];
  const colRes = await worker.fetch(new Request('https://c.example/collected', {
    method: 'POST',
    headers: { Authorization: 'Bearer collector-secret', 'Content-Type': 'application/json' },
    body: JSON.stringify({
      assignment: asgs[0].id, status: 'accepted', kind: '', reason: '',
      wus_accepted: [], wus_unfinished: [], wus_disputed: [],
      tasks_accepted: 60, ranges_accepted: [[0, 60]],
      telemetry: { tasks: 60, nodes: 120000000, core_s: 1200, vm_cv: 0.08, mean_eff: 0.94 },
    }),
  }), env);
  assert.equal(colRes.status, 200);
  const aliceFork = all(`SELECT ewma_campaign, ewma_tasks_ch, ewma_mnodes_cs, ewma_samples FROM forks WHERE repo = 'alice/-K-NOT_THEORY'`)[0];
  assert.equal(aliceFork.ewma_campaign, 'C');
  assert.equal(aliceFork.ewma_samples, 1);
  assert.ok(aliceFork.ewma_tasks_ch > 0 && aliceFork.ewma_mnodes_cs > 0);
  // Next schedule gives Alice her uncovered tail and free tasks, without overlapping bob or carol.
  const sr2 = await schedule(env, {});
  assert.equal(sr2.assigned, 1);
  const aliceNext = all(`SELECT wus FROM assignments WHERE repo = 'alice/-K-NOT_THEORY' AND state = 'dispatched'`)[0];
  assert.deepEqual(JSON.parse(aliceNext.wus), ['60:80', '240:300']);
});

test('collected: witness status auto-pauses controller and fires alert without suspending fork', async () => {
  const sent = [];
  env.ALERT_WEBHOOK = 'https://discord.example/hook';
  extraRoutes([[/^https:\/\/discord\.example\//, (m, init) => { sent.push(JSON.parse(init.body)); return new Response(null, { status: 204 }); }]]);
  const id = await oneAssignment();
  const r = await collectedReq({ assignment: id, status: 'witness', kind: 'witness', reason: 'counterexample witness for 5_2' });
  assert.equal(r.status, 200);
  assert.equal(all(`SELECT v FROM settings WHERE k = 'paused'`)[0].v, '1');
  assert.equal(forks()[0].state, 'active');
  assert.equal(all(`SELECT state FROM assignments WHERE id = '${id}'`)[0].state, 'done');
  assert.ok(events().some(e => e.kind === 'witness' && /WITNESS QUARANTINED/.test(e.detail)));
  assert.ok(sent.length >= 1 && /witness/i.test(sent[0].content));
  delete env.ALERT_WEBHOOK;
});

test('PR2: accepted_ranges CDN-lag guard, collect cap=2, failure without artifact skips collect', async () => {
  gh.campaign.mode = 'range';
  gh.campaign.total_tasks = 1000;
  gh.status = {
    campaign: 'C', mode: 'range', total_tasks: 1000, covered_tasks: 0,
    remaining: [[0, 1000]], n_wus: 1000, accepted: 0, need0: [], need1: [], disputed: [], credit: {},
  };
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  await addFork(9, 'carol/-K-NOT_THEORY');
  await schedule(env, {});
  const asgs = all(`SELECT id, repo, wus FROM assignments ORDER BY repo`);
  assert.equal(asgs.length, 3);

  // 1. Alice finishes [0, 50) while status.json still lags at [[0, 1000]].
  await collectedReq({ assignment: asgs[0].id, status: 'accepted', tasks_accepted: 50, ranges_accepted: [[0, 50]] });
  const savedAcc = JSON.parse(all(`SELECT v FROM settings WHERE k = 'accepted_ranges:C'`)[0].v);
  assert.deepEqual(savedAcc, [[0, 50]]);
  await schedule(env, {});
  const aliceNext = all(`SELECT wus FROM assignments WHERE repo = 'alice/-K-NOT_THEORY' AND state = 'dispatched'`)[0];
  assert.deepEqual(JSON.parse(aliceNext.wus), ['50:80', '240:290']);

  // Once status.json catches up past 50, accepted_ranges is trimmed automatically.
  gh.status.remaining = [[50, 1000]];
  await schedule(env, {});
  assert.equal(all(`SELECT v FROM settings WHERE k = 'accepted_ranges:C'`).length, 0);

  // 2. Collect concurrency cap = 2: 3rd completed run queues with dispatches = 0, dequeues on /collected.
  gh.calls.length = 0;
  const aliceId = aliceNext ? all(`SELECT id FROM assignments WHERE repo = 'alice/-K-NOT_THEORY' AND state = 'dispatched'`)[0].id : asgs[0].id;
  await hook('workflow_run', runEvent('completed', aliceId, { id: 1001 }));
  await hook('workflow_run', { ...runEvent('completed', asgs[1].id, { id: 1002 }), repository: { full_name: 'bob/-K-NOT_THEORY' } });
  await hook('workflow_run', { ...runEvent('completed', asgs[2].id, { id: 1003 }), repository: { full_name: 'carol/-K-NOT_THEORY' } });
  assert.equal(collectCalls().length, 2);
  assert.equal(all(`SELECT dispatches FROM collecting WHERE assignment = '${asgs[2].id}'`)[0].dispatches, 0);
  await collectedReq({ assignment: aliceId, status: 'accepted', tasks_accepted: 80, ranges_accepted: [[50, 80], [240, 290]] });
  assert.equal(collectCalls().length, 3);
  assert.equal(all(`SELECT dispatches FROM collecting WHERE assignment = '${asgs[2].id}'`)[0].dispatches, 1);

  // 3. Failure run with total_count: 0 skips vol-collect and fails immediately.
  extraRoutes([[/\/actions\/runs\/2001\/artifacts\?name=result/, () => reply({ total_count: 0, artifacts: [] })]]);
  gh.status.remaining = [[290, 1200]];
  await schedule(env, {});
  const aliceFailId = all(`SELECT id FROM assignments WHERE repo = 'alice/-K-NOT_THEORY' AND state = 'dispatched'`)[0].id;
  const callsBefore = collectCalls().length;
  await hook('workflow_run', runEvent('completed', aliceFailId, { id: 2001, conclusion: 'failure' }));
  assert.equal(collectCalls().length, callsBefore);
  assert.equal(all(`SELECT state, outcome FROM assignments WHERE id = '${aliceFailId}'`)[0].state, 'failed');
});

test('PR3: vm_done atomically updates assignments counters with zero progress rows; /status has SWR cache header', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  const id = all('SELECT id FROM assignments')[0].id;
  const r1 = await progressReq(await oidc(), { assignment: id, event: 'vm_done', tasks: 120, nodes: 50000, secs: 1800, failed_chunks: 0 });
  const r2 = await progressReq(await oidc(), { assignment: id, event: 'vm_done', tasks: 80, nodes: 30000, secs: 1200, failed_chunks: 1 });
  assert.equal(r1.status, 200);
  assert.equal(r2.status, 200);
  assert.equal(all(`SELECT * FROM progress WHERE assignment = '${id}'`).length, 0);
  assert.deepEqual(
    all(`SELECT vms_done, tasks_done, nodes_done, cpu_secs FROM assignments WHERE id = '${id}'`)[0],
    { vms_done: 2, tasks_done: 200, nodes_done: 80000, cpu_secs: 3000 },
  );
  const stRes = await worker.fetch(new Request('https://c.example/status'), env);
  assert.match(stRes.headers.get('Cache-Control'), /stale-while-revalidate=300/);
});

test('PR3: transient 429/5xx triggers exponential backoff without pausing fork; 404/409 give actionable reason', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  gh.dispatchStatus = 500;
  await schedule(env, {});
  assert.equal(forks()[0].state, 'active'); // NOT paused on transient 500
  const bo = JSON.parse(all(`SELECT v FROM settings WHERE k = 'backoff:alice/-K-NOT_THEORY'`)[0].v);
  assert.equal(bo.tries, 1);
  // While backed off, next schedule skips the fork.
  gh.dispatchStatus = 204;
  const rSkip = await schedule(env, {});
  assert.equal(rSkip.assigned, 0);
  assert.ok(rSkip.reasons.some(x => /backoff/.test(x)));
  // After backoff expires, actionable 409 pauses with clear reason.
  env.CLOCK = () => T0 + 10 * 60e3;
  gh.dispatchStatus = 409;
  await schedule(env, {});
  assert.equal(forks()[0].state, 'paused');
  assert.match(forks()[0].suspended_reason, /diverged/i);
});

test('an audit mismatch pauses the scheduler and alerts once; resuming holds until a further one', async () => {
  const sent = [];
  env.ALERT_WEBHOOK = 'https://discord.example/hook';
  extraRoutes([[/^https:\/\/discord\.example\//, (m, init) => { sent.push(JSON.parse(init.body)); return new Response(null, { status: 204 }); }]]);
  gh.status.audit_mismatches = 1;
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.equal((await schedule(env, {})).skipped, 'paused');
  assert.equal(all(`SELECT v FROM settings WHERE k = 'paused'`)[0].v, '1');
  assert.equal(sent.filter(s => /AUDIT MISMATCH/.test(s.content)).length, 1);
  env.DB.raw.exec(`DELETE FROM settings WHERE k = 'paused'`);
  assert.equal((await schedule(env, {})).assigned, 1);
  gh.status.audit_mismatches = 2;
  assert.equal((await schedule(env, {})).skipped, 'paused');
  delete env.ALERT_WEBHOOK;
});

// --- POST /claim -------------------------------------------------------------------------------------------

const ivOf = t => t.split(':').map(Number);
const lenOf = ts => ts.reduce((n, t) => n + ivOf(t)[1] - ivOf(t)[0], 0);
function rangeCampaign(total, remaining = [[0, total]]) {
  gh.campaign.mode = 'range';
  gh.campaign.total_tasks = total;
  gh.status = { ...gh.status, mode: 'range', total_tasks: total, covered_tasks: 0, complete: false, need0: [], remaining };
}
const rowOf = id => all(`SELECT * FROM assignments WHERE id = '${id}'`)[0];
async function claimReq(a, body, ctx) {
  const token = await oidc({ repository: a.repo, workflow_ref: `${a.repo}/.github/workflows/vol-run.yml@refs/heads/main`, run_id: '4242', exp: T0 / 1000 + 86400 });
  const r = await worker.fetch(new Request('https://c.example/claim', {
    method: 'POST', headers: { Authorization: `Bearer ${token}`, 'Content-Type': 'application/json' }, body: JSON.stringify({ assignment: a.id, ...body }),
  }), env, ctx);
  return { status: r.status, ...(await r.json()) };
}
let nonceNo = 0;
const nonce = () => (++nonceNo).toString(16).padStart(16, '0');
const lane = (n, over = {}) => ({ lane: n, nonce: nonce(), lanes: 4, left: 17000, ...over });

test('POST /claim, older vol-run.yml: claims partition the slice, telemetry adds up, then the run drains', async () => {
  rangeCampaign(500, [[10, 40], [100, 150]]);     // 80 tasks: one slice
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  const a = all('SELECT * FROM assignments')[0];
  assert.equal((await (await progressReq(await oidc(), { assignment: a.id, event: 'built' })).json()).claim_v1, true);
  const got = [];
  await Promise.all(Array.from({ length: 12 }, async (_, i) => {
    for (;;) {
      const r = await claimReq(a, { want: 10, done_tasks: i === 0 ? 5 : 0, done_nodes: i === 0 ? 1000 : 0, done_secs: i === 0 ? 60 : 0 });
      assert.equal(r.status, 200, JSON.stringify(r));
      if (r.done) { assert.deepEqual(r.ranges, []); return; }
      got.push(...r.ranges.map(ivOf));
    }
  }));
  assert.equal(got.reduce((n, [lo, hi]) => n + hi - lo, 0), 80, 'a task was given twice or not at all');
  assert.deepEqual(parseRanges(got), [[10, 40], [100, 150]]);
  const row = rowOf(a.id);
  assert.equal(row.claim_cursor, 80);
  assert.equal(row.state, 'draining');
  assert.equal(row.run_id, 4242, 'the run id is taken from the token');
  assert.equal(row.nodes_done % 1000, 0);
  // a run that is being collected, or another repository, gets nothing
  env.DB.raw.exec(`UPDATE assignments SET state = 'collecting' WHERE id = '${a.id}'`);
  assert.equal((await claimReq(a, { want: 10 })).status, 409);
  env.DB.raw.exec(`UPDATE assignments SET state = 'running' WHERE id = '${a.id}'`);
  assert.equal((await claimReq({ id: a.id, repo: 'bob/-K-NOT_THEORY' }, { want: 10 })).status, 403);
});

test('POST /claim: the first claims follow the size of the campaign, not a constant', async () => {
  for (const [total, first] of [[5832, 9], [22442, 35], [326566, 511]]) {
    resetCaches();
    env.DB.raw.exec('DELETE FROM assignments; DELETE FROM jobs; DELETE FROM forks;');
    env.DB.raw.exec(`DELETE FROM settings WHERE k LIKE '%:C'`);
    rangeCampaign(total);
    await addFork(7, 'alice/-K-NOT_THEORY');
    await schedule(env, {});
    const a = all('SELECT * FROM assignments')[0];
    assert.equal(lenOf(JSON.parse(a.wus)), 80);
    env.DB.raw.exec(`UPDATE assignments SET claim_cursor = 80`);      // the first tasks are out
    const r = await claimReq(a, lane(0));
    assert.equal(r.tasks, first);
    assert.equal(r.limit, 600);
  }
});

test('POST /claim: with a measured speed a claim is an hour of work, less when little waits, never less than a minute', async () => {
  rangeCampaign(300000);
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  const a = all('SELECT * FROM assignments')[0];
  await claimReq(a, lane(0));
  // 1000 tasks in 2500 VM-seconds are 0.1 task per second and lane
  let r = await claimReq(a, lane(0, { done_tasks: 1000, done_secs: 2500 }));
  env.DB.raw.exec(`UPDATE assignments SET tasks_done = 1000, cpu_secs = 2500`);
  r = await claimReq(a, lane(1));
  assert.deepEqual([r.tasks, r.limit], [360, 5400]);
  r = await claimReq(a, lane(2, { left: 900 }));
  assert.deepEqual([r.tasks, r.limit], [90, 900]);
  // 1600 tasks wait for 80 lanes: half of 20 tasks each would be 100 s, but the daily limits ask for 130 s
  const cur = rowOf(a.id).claim_cursor;
  env.DB.raw.prepare('UPDATE assignments SET wus = ?').run(JSON.stringify([`0:${cur + 1600}`]));
  env.DB.raw.exec(`UPDATE settings SET v = 'x:0' WHERE k = 'alloc:C'`);
  assert.equal((await claimReq(a, lane(3))).tasks, 13);
  // a VM that claims for its four cores is one claimer of 20
  assert.equal((await claimReq(a, lane(33, { vm: true }))).tasks, 40);
  env.DB.raw.prepare('UPDATE assignments SET wus = ?').run(JSON.stringify([`0:${cur + 53 + 80}`]));
  r = await claimReq(a, lane(4));
  assert.deepEqual([r.tasks, r.limit], [13, 195]);
});

test('POST /claim: a request sent again gets the same tasks and is counted once', async () => {
  rangeCampaign(1000);
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  const a = all('SELECT * FROM assignments')[0];
  const req = lane(3, { done_tasks: 7 });
  const r1 = await claimReq(a, req), cursor = rowOf(a.id).claim_cursor;
  const r2 = await claimReq(a, req);
  assert.deepEqual(r2, r1);
  assert.equal(rowOf(a.id).claim_cursor, cursor);
  assert.equal(rowOf(a.id).tasks_done, 7);
  assert.notDeepEqual((await claimReq(a, lane(3))).ranges, r1.ranges);
});

test('POST /claim: tasks given back wait again, also when the request is repeated; nobody can give back what it does not hold', async () => {
  rangeCampaign(100000);
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  const a = all('SELECT * FROM assignments')[0];
  const r0 = await claimReq(a, lane(0)), r1 = await claimReq(a, lane(1));
  const [lo, hi] = ivOf(r0.ranges[0]);
  const before = rowOf(a.id).claim_cursor;
  // lane 1 names tasks of lane 0: ignored
  await claimReq(a, lane(1, { stop: true, undone: r0.ranges }));
  assert.equal(rowOf(a.id).claim_cursor, before);
  // lane 0 stops with 5 tasks done
  const back = lane(0, { stop: true, undone: [`${lo + 5}:${hi}`], done_tasks: 5 });
  const r = await claimReq(a, back);
  assert.deepEqual([r.done, r.ranges], [true, []]);
  assert.equal(rowOf(a.id).claim_cursor, before - (hi - lo - 5));
  // lane 2 gets them; then the request of lane 0 comes a second time and must not take them away
  const r2 = await claimReq(a, lane(2));
  assert.equal(r2.ranges[0].split(':')[0], String(lo + 5));
  const now2 = rowOf(a.id).claim_cursor;
  await claimReq(a, back);
  assert.equal(rowOf(a.id).claim_cursor, now2);
  // what may be collected is exactly what is out: done or claimed
  await hook('workflow_run', runEvent('completed', a.id));
  const inputs = collectCalls().at(-1).body.inputs.wus.split(',').map(ivOf);
  const given = parseRanges([`${lo}:${lo + 5}`, ...r1.ranges, ...r2.ranges]);
  assert.deepEqual(inputs, given);
});

test('POST /claim: a run that used up its slice takes free tasks, then the far end of another run; no task twice', async () => {
  rangeCampaign(1000);
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  await schedule(env, {});
  const [a, b] = all('SELECT * FROM assignments ORDER BY repo');
  const served = [];
  const take = async (x, body) => {
    const r = await claimReq(x, body);
    for (const t of r.ranges) for (let i = ivOf(t)[0]; i < ivOf(t)[1]; i++) served.push(i);
    return r;
  };
  await take(b, { want: 5 });                   // bob claims, so his waiting tasks may move
  const bobHas = lenOf(JSON.parse(rowOf(b.id).wus));
  let r;
  do r = await take(a, { want: 50 }); while (!r.done && !r.wait);
  assert.equal(r.done, true);
  assert.ok(lenOf(JSON.parse(rowOf(b.id).wus)) < bobHas, 'nothing was taken from bob');
  assert.equal((await take(b, { want: 5 })).done, true);
  assert.equal(served.length, 1000);
  assert.equal(new Set(served).size, 1000);
  assert.equal(lenOf(JSON.parse(rowOf(a.id).wus)) + lenOf(JSON.parse(rowOf(b.id).wus)), 1000);
});

test('POST /claim: a slice of a run that has not claimed yet is left alone, and the lane is told to wait for it', async () => {
  rangeCampaign(200);
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  await schedule(env, {});
  const [a, b] = all('SELECT * FROM assignments ORDER BY repo');
  env.DB.raw.exec(`UPDATE assignments SET wus = '["0:100"]' WHERE id = '${a.id}'; UPDATE assignments SET wus = '["100:200"]' WHERE id = '${b.id}'`);
  let r, n = 0;
  do { r = await claimReq(a, lane(0)); n += r.tasks; } while (r.tasks);
  assert.equal(n, 100);
  assert.deepEqual([r.done, r.wait], [false, 30]);
  assert.equal(rowOf(b.id).wus, '["100:200"]');
  assert.equal(rowOf(a.id).state, 'running');
  env.CLOCK = () => T0 + 11 * 60e3;             // it does not start, or it does not claim
  r = await claimReq(a, lane(0));
  assert.equal(r.done, true);
});

test('a run with nothing left to claim does not keep its fork from the next run, nor does one being collected', async () => {
  rangeCampaign(80);
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  const a = all('SELECT * FROM assignments')[0];
  let r;
  do r = await claimReq(a, { want: 80 }); while (r.tasks);
  assert.equal(rowOf(a.id).state, 'draining');
  gh.status.remaining = [[0, 80], [500, 900]];
  const waiting = [];
  resetCaches();
  await claimReq(a, lane(0), { waitUntil: p => waiting.push(p) });      // takes new tasks although it drains
  await schedule(env, {});
  assert.deepEqual(all(`SELECT state FROM assignments ORDER BY rowid`).map(x => x.state), ['draining', 'dispatched']);
  await hook('workflow_run', runEvent('completed', a.id));
  assert.equal(rowOf(a.id).state, 'collecting');
  assert.equal((await schedule(env, {})).assigned, 0, 'one active run per fork');
});

test('collected: the range audit reports a chunk with another answer: the scheduler pauses', async () => {
  assert.equal((await collectedReq({ audit: { campaign: 'N36-rc', mismatches: 1 } }, 'wrong')).status, 401);
  assert.equal((await collectedReq({ audit: { campaign: 'N36-rc', mismatches: 1 } })).status, 200);
  assert.equal(all(`SELECT v FROM settings WHERE k = 'paused'`)[0].v, '1');
  assert.ok(events().some(e => e.kind === 'audit' && /N36-rc/.test(e.detail)));
});

test('an ending run keeps one of the 20 jobs of the account for its result', async () => {
  rangeCampaign(5000);
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  env.DB.raw.exec(`UPDATE assignments SET state = 'draining'`);
  await schedule(env, {});
  assert.deepEqual(all('SELECT wus FROM assignments ORDER BY rowid').map(x => lenOf(JSON.parse(x.wus))), [80, 76]);
  env.DB.raw.exec(`UPDATE assignments SET state = 'draining'`);
  assert.equal((await schedule(env, {})).assigned, 0, 'no third one');
});

test('collected: an error of the collector is tried again; only the third one gives the run up', async () => {
  const id = await oneAssignment();
  await hook('workflow_run', runEvent('completed', id));
  for (let i = 1; i <= 3; i++) {
    assert.equal(collectCalls().length, i);
    await collectedReq({ assignment: id, status: 'error', reason: 'the collector failed' });
    assert.equal(all(`SELECT state FROM assignments WHERE id = '${id}'`)[0].state, i < 3 ? 'collecting' : 'failed');
    env.CLOCK = () => T0 + i * 6 * 60e3;
    await schedule(env, { event: true });
  }
});

test('collecting: a vol-collect that GitHub does not start stays in the queue', async () => {
  const id = await oneAssignment();
  gh.collectStatus = 502;
  await hook('workflow_run', runEvent('completed', id));
  assert.equal(all(`SELECT state FROM assignments WHERE id = '${id}'`)[0].state, 'collecting');
  gh.collectStatus = 204;
  env.CLOCK = () => T0 + 6 * 60e3;
  await schedule(env, {});
  assert.equal(collectCalls().length, 2);
  assert.equal(all('SELECT dispatches FROM collecting')[0].dispatches, 1);
});

test('a dispatch that fails on the network backs off; it does not pause the fork for hours', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  const inner = globalThis.fetch;
  globalThis.fetch = async (u, init) => { if (/vol-run\.yml\/dispatches$/.test(String(u))) throw new Error('network'); return inner(u, init); };
  assert.equal((await schedule(env, {})).assigned, 0);
  assert.equal(forks()[0].state, 'active');
  assert.equal(all(`SELECT v FROM settings WHERE k = 'backoff:alice/-K-NOT_THEORY'`).length, 1);
});

test('a closed campaign gives no work: its results would be refused', async () => {
  gh.campaign.open = false;
  await addFork(7, 'alice/-K-NOT_THEORY');
  assert.equal((await schedule(env, {})).assigned, 0);
});

test('a status.json older than one already used gives no work', async () => {
  rangeCampaign(1000);
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  const a = all('SELECT * FROM assignments')[0];
  await claimReq(a, { want: 500 });
  await collectedReq({ assignment: a.id, status: 'accepted', tasks_accepted: 3, ranges_accepted: [[0, 3]] });
  const old = gh.status;
  gh.status = { ...old, covered_tasks: 3, remaining: [[3, 1000]] };
  await schedule(env, {});
  env.DB.raw.exec(`UPDATE assignments SET state = 'failed'`);
  gh.status = old;
  resetCaches();
  const r = await schedule(env, {});
  assert.equal(r.assigned, 0);
  assert.match(r.reasons.join(), /older than one already used/);
});

test('an existing database gets the new index once, and the old one goes', async () => {
  env.DB.raw.exec(`DROP INDEX one_active_assignment_per_fork;
    CREATE UNIQUE INDEX one_live_assignment_per_fork ON assignments(repo) WHERE state IN ('dispatched', 'running', 'collecting')`);
  await hook('ping', {});
  const names = () => all(`SELECT name FROM sqlite_master WHERE type = 'index' AND name LIKE 'one_%'`).map(x => x.name);
  assert.deepEqual(names(), ['one_active_assignment_per_fork']);
  resetCaches();
  let writes = 0;
  const batch = env.DB.batch;
  env.DB.batch = (...x) => { writes++; return batch(...x); };
  await hook('ping', {});
  assert.equal(writes, 0, 'a new isolate only reads the version');
});

test('fleet simulation: races, lost answers and dying VMs lose no task, and no result is refused', async () => {
  const { simulate } = await import('./sim.mjs');
  const campaigns = [{ id: 'A', tasks: 400, mean: 30 }, { id: 'B', tasks: 3000, mean: 60 }, { id: 'D', tasks: 700, mean: 200 }];
  for (const [seed, faults] of [[1, {}], [2, { lost: 0.05, die: 0.02 }], [3, { lost: 0.2, die: 0.05 }]]) {
    resetCaches();
    const r = await simulate(worker, { campaigns, forks: [{ speed: 1 }, { speed: 0.3 }, { speed: 1, join: 1200 }], seed, faults, concurrent: true });
    assert.deepEqual(r.errors, []);
    assert.equal(r.refused, 0);
    assert.ok(Object.values(r.finished).every(x => x !== null), `not finished: ${JSON.stringify(r.finished)}`);
    assert.ok(r.wasteH === 0, `run twice: ${r.wasteH} core-h (seed ${seed})`);
  }
});

test('POST /claim rejects non-range (WU) assignment with 400', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  const a = all('SELECT * FROM assignments')[0];
  const r = await worker.fetch(new Request('https://c.example/claim', {
    method: 'POST',
    headers: { Authorization: `Bearer ${await oidc()}`, 'Content-Type': 'application/json' },
    body: JSON.stringify({ assignment: a.id, want: 5 }),
  }), env);
  assert.equal(r.status, 400);
});

test('range mode: concurrent schedule() passes never double-assign ranges and /collected telemetry updates EWMA via CAS', async () => {
  gh.campaign.mode = 'range';
  gh.campaign.total_tasks = 20000;
  gh.status.mode = 'range';
  gh.status.remaining = [[0, 20000]];
  await addFork(7, 'alice/-K-NOT_THEORY');
  await addFork(8, 'bob/-K-NOT_THEORY');
  interleave();
  const [r1, r2] = await Promise.all([schedule(env, {}), schedule(env, {})]);
  assert.equal(r1.assigned + r2.assigned, 2);
  const asgs = all('SELECT id, repo, wus FROM assignments ORDER BY created');
  assert.equal(asgs.length, 2);
  const ivs = asgs.flatMap(a => JSON.parse(a.wus).map(s => s.split(':').map(Number))).sort((a, b) => a[0] - b[0]);
  assert.equal(ivs.length, 2);
  assert.ok(ivs[0][1] <= ivs[1][0], `overlapping ranges assigned: ${JSON.stringify(ivs)}`);

  const postCol = (asg, lo, hi, nodes, core_s) => worker.fetch(new Request('https://c.example/collected', {
    method: 'POST',
    headers: { Authorization: `Bearer ${env.COLLECTOR_TOKEN}`, 'Content-Type': 'application/json' },
    body: JSON.stringify({
      assignment: asg.id, status: 'accepted',
      tasks_accepted: hi - lo, ranges_accepted: [[lo, hi]],
      telemetry: { nodes, core_s },
    }),
  }), env, { waitUntil() {} });
  const [c1, c2] = await Promise.all([
    postCol(asgs[0], ivs[0][0], ivs[0][1], 5e9, 36000),
    postCol(asgs[1], ivs[1][0], ivs[1][1], 6e9, 36000),
  ]);
  assert.equal(c1.status, 200);
  assert.equal(c2.status, 200);
  const accRow = all(`SELECT v FROM settings WHERE k = 'accepted_ranges:${gh.campaign.id}'`)[0];
  assert.deepEqual(JSON.parse(accRow.v), [[ivs[0][0], ivs[1][1]]]);
  const fks = all('SELECT repo, ewma_tasks_ch, ewma_samples FROM forks ORDER BY repo');
  assert.ok(fks.every(f => f.ewma_samples === 1 && f.ewma_tasks_ch > 0), `EWMA not updated from telemetry: ${JSON.stringify(fks)}`);
});

// --- Cloudflare's Free plan: 50 outgoing requests per invocation --------------------------------------------------

const FREE_PLAN_REQUESTS = 50;

test('request limit: 12 forks, a queue of nine campaigns, every fork behind: no invocation needs more than 50', async () => {
  const { simulate } = await import('./sim.mjs');
  const campaigns = Array.from({ length: 9 }, (_, i) => ({ id: `Q${i}`, tasks: 1500, mean: 5 + 10 * i }));
  for (const [seed, concurrent] of [[1, false], [2, true]]) {
    resetCaches();
    const r = await simulate(worker, { campaigns, forks: Array.from({ length: 12 }, () => ({ speed: 1 })), seed, concurrent });
    assert.deepEqual(r.errors, []);
    assert.ok(Object.values(r.finished).every(x => x !== null), 'not finished');
    assert.equal(r.refused, 0);
    for (const [name, n] of Object.entries(r.maxFetches)) assert.ok(n <= FREE_PLAN_REQUESTS, `${name}: ${n} requests`);
    assert.ok(r.allServedS < 120, `the last fork got its first run after ${r.allServedS} s`);
  }
});

/** 12 idle forks that are behind, and everything else that a pass may have to do at the same time. */
async function worstCase() {
  const { counted } = await import('./sim.mjs');
  const c = counted(worker);
  gh.campaign.runner.min_commit = 'b'.repeat(40);
  rangeCampaign(100000);
  env.CAMPAIGN_URL = 'https://raw.example/x/campaigns/C/campaign.json';
  env.STATUS_URL = 'https://raw.example/x/ledger/C/status.json';
  env.ALERT_WEBHOOK = 'https://discord.example/hook';
  const ins = env.DB.raw.prepare(`INSERT INTO forks (installation_id, repo, owner, state, default_branch) VALUES (?, ?, ?, 'active', 'main')`);
  for (let i = 1; i <= 12; i++) ins.run(100 + i, `idle${i}/-K-NOT_THEORY`, `idle${i}`);
  const asg = env.DB.raw.prepare(`INSERT INTO assignments (id, campaign, repo, wus, state, created, deadline, run_id, claim_cursor, requests) VALUES (?, 'Z', ?, '["0:5"]', ?, ?, ?, ?, 5, 0)`);
  const at = h => new Date(T0 + h * 3600e3).toISOString().replace('.000Z', 'Z');
  let n = 0;
  const add = (state, created, deadline, k) => {
    for (let i = 0; i < k; i++) {
      const name = `${state}${++n}`;
      ins.run(1000 + n, `${name}/-K-NOT_THEORY`, name);
      env.DB.raw.exec(`UPDATE forks SET state = 'suspended' WHERE owner = '${name}'`);
      asg.run(String(n).padStart(32, '0'), `${name}/-K-NOT_THEORY`, state, at(created), at(deadline), 5000 + n);
      if (state === 'collecting') env.DB.raw.prepare('INSERT INTO collecting (assignment, since, dispatches) VALUES (?, ?, ?)').run(String(n).padStart(32, '0'), at(-1), i % 3);
    }
  };
  add('running', -9, -1, 12);        // past their deadline
  add('dispatched', -1, 7, 12);      // did not start
  add('running', -2, 6, 12);         // to be asked about
  add('collecting', -6, 2, 12);      // collects that wait or got no answer
  const queue = ['Q1', 'Q2', 'Q3', 'Q4', 'Q5', 'Q6', 'Q7', 'Q8', 'C'];
  env.DB.raw.prepare(`INSERT INTO settings (k, v) VALUES ('queue', ?), ('campaign', 'Q1')`).run(queue.join(','));
  const synced = new Set(), flaky = new Set(), inner = globalThis.fetch;
  globalThis.fetch = async (url, init = {}) => {
    c.count();
    const u = String(url), reply = (o, st = 200) => new Response(o === null ? null : JSON.stringify(o), { status: st });
    const repo = /repos\/([^/]+\/[^/]+)\//.exec(u)?.[1];
    if (u.startsWith('https://discord')) return reply({});
    if (u === env.CAMPAIGN_URL) return reply(gh.campaign);
    if (u === env.STATUS_URL) return reply(gh.status);
    if (/\/ledger\/Q\d\/status/.test(u)) return reply({ mode: 'range', complete: true, remaining: [], need0: [], covered_tasks: 5 });
    if (/\/compare\/main\.\.\./.test(u)) return reply({ status: 'identical' });
    if (/\/compare\//.test(u)) return reply({ status: synced.has(repo) ? 'ahead' : 'behind' });
    if (/merge-upstream$/.test(u)) { synced.add(repo); return reply({}); }
    if (/actions\/runs\/\d+$/.test(u)) return reply({ status: 'in_progress' });
    if (/vol-run\.yml\/dispatches$/.test(u) && !flaky.has(repo)) { flaky.add(repo); return reply({ message: 'later' }, 502); }
    return inner(url, init);
  };
  return c;
}
const idleLeft = () => all(`SELECT repo FROM forks WHERE owner LIKE 'idle%' AND repo NOT IN (SELECT repo FROM assignments)`).length;

test('request limit: the worst pass of the cron stays below 50, and the invocations after it serve all 12 forks', async () => {
  const c = await worstCase();
  const waiting = [];
  const ctx = { waitUntil: p => waiting.push(p) };
  const settle = async () => { while (waiting.length) await waiting.shift(); };
  resetCaches();
  c.worker.scheduled({}, env, ctx);
  await settle();
  assert.ok(c.max.cron > 30 && c.max.cron <= FREE_PLAN_REQUESTS, `${c.max.cron} requests`);
  assert.ok(idleLeft() > 0, 'this pass was to be too big for one invocation');
  // what comes next anyway: GitHub's webhooks for the runs that were started; each comes to an isolate without a cache
  for (let i = 0; i < 12 && idleLeft(); i++) {
    resetCaches();
    const a = all(`SELECT id, repo FROM assignments WHERE repo LIKE 'idle%' ORDER BY rowid DESC LIMIT 1`)[0]
      || all(`SELECT id, repo FROM assignments WHERE state = 'running' LIMIT 1`)[0];
    const raw = JSON.stringify({ action: 'requested', repository: { full_name: a.repo }, workflow_run: { id: 9, path: '.github/workflows/vol-run.yml', display_title: `knot ${a.id}` } });
    const r = await c.worker.fetch(new Request('https://c.example/webhook', {
      method: 'POST', headers: { 'X-GitHub-Event': 'workflow_run', 'X-Hub-Signature-256': sign(raw) }, body: raw }), env, ctx);
    assert.equal(r.status, 200);
    await settle();
  }
  assert.equal(idleLeft(), 0, 'a fork was left out');
  assert.ok(c.max['/webhook'] <= FREE_PLAN_REQUESTS, `${c.max['/webhook']} requests`);
  assert.ok(all(`SELECT state FROM assignments WHERE repo LIKE 'idle%'`).every(x => x.state === 'dispatched'));
});

test('request limit: a push to main, a finished run and a collect with 12 idle forks stay below 50', async () => {
  const c = await worstCase();
  const waiting = [];
  const ctx = { waitUntil: p => waiting.push(p) };
  const send = async (event, payload) => {
    resetCaches();
    const raw = JSON.stringify(payload);
    await c.worker.fetch(new Request('https://c.example/webhook', { method: 'POST', headers: { 'X-GitHub-Event': event, 'X-Hub-Signature-256': sign(raw) }, body: raw }), env, ctx);
    while (waiting.length) await waiting.shift();
  };
  await send('push', { ref: 'refs/heads/main', repository: { full_name: REPO } });
  const a = all(`SELECT id, repo FROM assignments WHERE state = 'running' AND deadline > '${new Date(T0).toISOString()}' LIMIT 1`)[0];
  await send('workflow_run', { action: 'completed', repository: { full_name: a.repo }, workflow_run: { id: 77, path: '.github/workflows/vol-run.yml', conclusion: 'failure', display_title: `knot ${a.id}` } });
  await send('installation', installed(900, Array.from({ length: 200 }, (_, i) => `many/repo${i}`)));
  resetCaches();
  const b = all(`SELECT id FROM assignments WHERE state = 'collecting' LIMIT 1`)[0];
  await c.worker.fetch(new Request('https://c.example/collected', { method: 'POST', headers: { Authorization: 'Bearer collector-secret' }, body: JSON.stringify({ assignment: b.id, status: 'accepted', ranges_accepted: [[0, 5]] }) }), env, ctx);
  while (waiting.length) await waiting.shift();
  for (const [name, n] of Object.entries(c.max)) assert.ok(n <= FREE_PLAN_REQUESTS, `${name}: ${n} requests`);
});

test('two passes at once: the second leaves a note, and a later invocation does it', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  env.DB.raw.prepare(`INSERT INTO settings (k, v) VALUES ('pass_lock', ?)`).run(`${T0 + 60000}:x`);
  assert.match((await schedule(env, { event: true })).skipped, /another pass/);
  assert.equal(all(`SELECT * FROM settings WHERE k = 'pass_again'`).length, 1);
  env.CLOCK = () => T0 + 61e3;        // its invocation died
  assert.equal((await schedule(env, { event: true })).assigned, 1);
  assert.equal(all(`SELECT * FROM settings WHERE k LIKE 'pass_%'`).length, 0);
});

test('admin: cancel-all with more runs than one invocation can cancel says how many are left', async () => {
  withAdmin();
  const ins = env.DB.raw.prepare(`INSERT INTO assignments (id, campaign, repo, wus, state, created, run_id) VALUES (?, 'C', ?, '[1]', 'running', '2026-12-02T11:00:00Z', ?)`);
  for (let i = 0; i < 40; i++) {
    env.DB.raw.prepare(`INSERT INTO forks (installation_id, repo, state) VALUES (?, ?, 'active')`).run(50 + i, `f${i}/k`);
    ins.run(String(i).padStart(32, '0'), `f${i}/k`, i + 1);
  }
  const press = async () => (await adminReq('/admin/api/command', { method: 'POST', body: { cmd: 'cancel-all' } })).json();
  let r = await press();
  assert.ok(r.cancelled > 10 && r.cancelled < 40);
  assert.match(r.detail, /left: press/);
  while (/left: press/.test(r.detail)) r = await press();
  assert.equal(gh.calls.filter(c => /\/cancel$/.test(c.url)).length, 40);
});

// --- the daily limits of Cloudflare's Free plan --------------------------------------------------------------------

const DAY = { w: 100_000, r: 5_000_000, q: 100_000 };
const BIG = [{ id: 'N48', tasks: 324710, mean: 11.1 }, { id: 'N50', tasks: 326566, mean: 42.7 }, { id: 'N52', tasks: 327409, mean: 180 }];
const twelve = Array.from({ length: 12 }, () => ({ speed: 1 }));

test('daily limits: 12 forks for 24 hours and five open pages use less than half of each', async () => {
  const { simulate } = await import('./sim.mjs');
  const r = await simulate(worker, { campaigns: BIG, forks: twelve, seed: 1, maxHours: 23.9, tabs: 5 });
  const used = { ...r.billed, q: Object.values(r.calls).reduce((a, b) => a + b, 0) };
  for (const k of Object.keys(DAY)) assert.ok(used[k] < DAY[k] / 2, `${k}: ${used[k]} of ${DAY[k]}`);
  assert.ok(r.busy / 3600 / (960 * 23.9) > 0.8, 'the cores wait');
  // the Worker's own count, taken from one invocation in twenty, is close
  const own = JSON.parse(r.usage);
  assert.ok(Math.abs(own.w / used.w - 1) < 0.3, `own count ${own.w}, billed ${used.w}`);
});

test('daily limits: at 90% of the written rows, the next 12 hours still fit, and the forks go on', async () => {
  const { simulate } = await import('./sim.mjs');
  const r = await simulate(worker, { campaigns: BIG.slice(2), forks: twelve, seed: 1, maxHours: 12, usage: { w: 90_000, r: 0, q: 0 }, tabs: 5 });
  assert.ok(90_000 + r.billed.w < 0.98 * DAY.w, `${r.billed.w} more rows`);
  assert.ok(r.busy / 3600 / (960 * 12) > 0.7, `cores busy ${r.busy / 3600 / (960 * 12)}`);
  assert.ok(r.calls['/status'] <= 5 * 12 * 5, 'the pages ask less often');
});

test('daily limits: a claim writes no column that has an index, once the run is going', async () => {
  rangeCampaign(100000);
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  const a = all('SELECT * FROM assignments')[0];
  await claimReq(a, lane(0));
  const indexed = new Set(env.DB.raw.prepare(`SELECT i.name AS c FROM pragma_index_list('assignments') l, pragma_index_info(l.name) i`).all().map(x => x.c));
  const seen = [], orig = env.DB.prepare;
  env.DB.prepare = sql => { if (/UPDATE assignments/.test(sql)) seen.push(sql); return orig(sql); };
  for (let i = 0; i < 6; i++) await claimReq(a, lane(0, { vm: true, left: 5 }));
  assert.ok(seen.length >= 6);
  for (const sql of seen) for (const [, c] of /SET([\s\S]*?)WHERE/.exec(sql)[1].matchAll(/(\w+)\s*=/g)) assert.ok(!indexed.has(c), `${c} in ${sql}`);
});

test('POST /claim: the database refuses: 503 with "unchanged", and the VM may keep its tasks', async () => {
  rangeCampaign(100000);
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env, {});
  const a = all('SELECT * FROM assignments')[0];
  const r0 = await claimReq(a, lane(0, { vm: true }));
  const batch = env.DB.batch;
  env.DB.batch = async () => { throw new Error('D1_ERROR: exceeded the maximum account daily write limit'); };
  const r = await claimReq(a, lane(0, { vm: true, undone: r0.ranges }));
  assert.deepEqual([r.status, r.unchanged], [503, true]);
  env.DB.batch = batch;
  assert.equal((await claimReq(a, lane(0, { vm: true, undone: r0.ranges }))).status, 200);
});

test('a run that ended while the database was closed is collected after its deadline', async () => {
  await addFork(7, 'alice/-K-NOT_THEORY');
  await schedule(env);
  env.DB.raw.exec(`UPDATE assignments SET run_id = 556, state = 'running'`);
  gh.runs['alice/-K-NOT_THEORY#556'] = { id: 556, status: 'completed', conclusion: 'success' };
  env.CLOCK = () => T0 + 14 * 3600e3;
  await schedule(env);
  assert.equal(all('SELECT state FROM assignments ORDER BY created')[0].state, 'collecting');
});

