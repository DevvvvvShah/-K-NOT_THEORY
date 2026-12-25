// The real Worker on 127.0.0.1 for the end-to-end test (py/tests/test_end_to_end.py): D1 is SQLite, GitHub is a stub
// that records what is started.  Usage: node devserver.mjs DIR  (campaign.json and status.json are read from DIR).
//   GET /test/token?repo=o/r   an OIDC token as a vol-run job of that fork gets it
//   POST /test/fork?repo=o/r   the fork joins      POST /test/pass   one pass of the scheduler
//   POST /test/down?on=1       the database refuses every query
//   GET /test/state            {assignments, dispatches}
import fs from 'node:fs';
import http from 'node:http';
import path from 'node:path';
import worker from './worker.mjs';
import { fakeD1, testKeys, oidcToken } from './sim.mjs';

const dir = process.argv[2];
const { jwks, pem } = await testKeys();
const env = {
  DB: fakeD1(() => new Promise(r => setImmediate(r))), REPO: 'chai314/-K-NOT_THEORY', APP_ID: '1', APP_PRIVATE_KEY: pem, COLLECTOR_TOKEN: 'c',
  CONTROLLER_URL: 'https://c.example', CAMPAIGN_URL: 'https://led.example/campaign.json', STATUS_URL: 'https://led.example/status.json',
};
// refuses queries like D1 beyond a daily limit
let down = false;
const real = env.DB;
const gate = () => { if (down) throw new Error('D1_ERROR: Your account has exceeded D1\'s maximum account daily limit'); };
const stmt = s => ({ s, bind: (...a) => stmt(s.bind(...a)), first: async () => { gate(); return s.first(); }, all: async () => { gate(); return s.all(); }, run: async () => { gate(); return s.run(); } });
env.DB = { raw: real.raw, prepare: sql => stmt(real.prepare(sql)), batch: async x => { gate(); return real.batch(x.map(y => y.s)); } };
const dispatches = [];
let installs = 1;
globalThis.fetch = async (url, init = {}) => {
  const u = String(url);
  const reply = (o, s = 200) => new Response(o === null ? null : JSON.stringify(o), { status: s });
  if (u.startsWith('https://led.example/')) return reply(JSON.parse(fs.readFileSync(path.join(dir, u.split('/').pop()), 'utf8')));
  if (u.endsWith('/.well-known/jwks')) return reply(jwks);
  if (u.endsWith('/access_tokens')) return reply({ token: 't', expires_at: new Date(Date.now() + 3600e3).toISOString() }, 201);
  if (u.endsWith('/installation')) return reply({ id: 1 });
  if (u.endsWith('/dispatches')) { dispatches.push({ url: u, ...JSON.parse(init.body) }); return reply(null, 204); }
  if (/\/compare\//.test(u)) return reply({ status: 'identical' });
  return reply({ state: 'active' }, u.endsWith('/vol-run.yml') ? 200 : 404);
};
const waiting = [];
const ctx = { waitUntil: p => waiting.push(p) };
http.createServer(async (req, res) => {
  const chunks = [];
  for await (const c of req) chunks.push(c);
  const url = new URL(req.url, 'https://c.example');
  const repo = url.searchParams.get('repo');
  let out;
  if (url.pathname === '/test/token') out = Response.json({ value: await oidcToken(repo, Date.now()) });
  else if (url.pathname === '/test/fork') {
    env.DB.raw.prepare(`INSERT INTO forks (installation_id, repo, owner, state, default_branch) VALUES (?, ?, ?, 'active', 'main')`).run(++installs, repo, repo.split('/')[0]);
    out = Response.json({});
  } else if (url.pathname === '/test/pass') { await worker.scheduled({}, env, ctx); while (waiting.length) await waiting.shift(); out = Response.json({}); }
  else if (url.pathname === '/test/down') { down = url.searchParams.get('on') === '1'; out = Response.json({}); }
  else if (url.pathname === '/test/state') out = Response.json({ assignments: env.DB.raw.prepare('SELECT * FROM assignments').all(), dispatches });
  else out = await worker.fetch(new Request(url, { method: req.method, headers: req.headers, body: req.method === 'GET' ? undefined : Buffer.concat(chunks) }), env, ctx);
  res.writeHead(out.status, Object.fromEntries(out.headers));
  res.end(Buffer.from(await out.arrayBuffer()));
}).listen(0, '127.0.0.1', function () { console.log(this.address().port); });
