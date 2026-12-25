// A discrete-event simulation of a fleet that talks to the real Worker code: GitHub, the runners and vol-collect are
// models, D1 is SQLite, the clock is simulated.  worker.test.mjs runs small fleets for the invariants; by hand:
//   node sim.mjs            (the scenarios below, printed as one line each)
//   node sim.mjs OTHER.mjs  (the same with another build of the Worker, e.g. an older dist/pandmonium-worker.mjs)
//
// What is assumed: task times are lognormal (sigma 1.4, cut at 5400 s; fitted to the chunk times of the 2026-12-24
// N50-prime ledger), independent of each other; a VM is 4 cores, at most 20 VMs of a fork run at once; the start of a run
// and its collection take the times in T; the check42 pass and the upload of artifacts take none.
import fs from 'node:fs';
import crypto from 'node:crypto';
import { AsyncLocalStorage } from 'node:async_hooks';
import { DatabaseSync } from 'node:sqlite';

const SCHEMA = fs.readFileSync(new URL('./schema.sql', import.meta.url), 'utf8');
const REPO = 'main/-K-NOT_THEORY';
const T = { webhook: 5, build: 75, boot: 25, result: 60, collect: 100, claim: 4, call: 1.5 };
const SOFT_S = 297 * 60, HARD_S = 325 * 60, SLOTS = 20, CORES = 4;

const subtle = globalThis.crypto.subtle;
const RSA = { name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256', modulusLength: 2048, publicExponent: new Uint8Array([1, 0, 1]) };
const b64u = b => Buffer.from(b).toString('base64url');
let keys = null;
export async function testKeys() {
  if (keys) return keys;
  const pair = await subtle.generateKey(RSA, true, ['sign', 'verify']);
  const jwks = { keys: [{ ...(await subtle.exportKey('jwk', pair.publicKey)), kid: 'k', alg: 'RS256' }] };
  const pem = `-----BEGIN PRIVATE KEY-----\n${Buffer.from(await subtle.exportKey('pkcs8', pair.privateKey)).toString('base64')}\n-----END PRIVATE KEY-----\n`;
  return (keys = { pair, jwks, pem });
}

/** An OIDC token as a vol-run job of the fork `repo` gets it; valid for a day from `ms`. */
export async function oidcToken(repo, ms) {
  const { pair } = await testKeys();
  const claims = {
    iss: 'https://token.actions.githubusercontent.com', aud: 'knot-controller', exp: Math.floor(ms / 1000) + 86400, repository: repo,
    workflow_ref: `${repo}/.github/workflows/vol-run.yml@refs/heads/main`, runner_environment: 'github-hosted',
  };
  const msg = `${b64u(JSON.stringify({ alg: 'RS256', kid: 'k' }))}.${b64u(JSON.stringify(claims))}`;
  return `${msg}.${b64u(new Uint8Array(await subtle.sign('RSASSA-PKCS1-v1_5', pair.privateKey, Buffer.from(msg))))}`;
}

export function rng(seed) {      // mulberry32
  let a = seed >>> 0;
  return () => { a = (a + 0x6D2B79F5) >>> 0; let t = a; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}

/** What D1 bills for a statement, as measured with workerd (see quota tests).  A changed row counts once, and once more for
 *  each index that has a column of the SET list; an inserted or deleted one once more for each index of its table.  Rows
 *  read are an estimate: the rows returned, a few for each index that is searched, all rows of a table that is scanned. */
function billing(db) {
  const plans = new Map();
  const planOf = sql => {
    if (plans.has(sql)) return plans.get(sql);
    const verb = /^\s*(INSERT|UPDATE|DELETE|SELECT)/i.exec(sql)?.[1].toUpperCase();
    const table = /(?:INTO|UPDATE|FROM)\s+(\w+)/i.exec(sql)?.[1];
    const idx = verb && verb !== 'SELECT' && table
      ? db.prepare(`SELECT name FROM pragma_index_list(?)`).all(table).map(x => db.prepare('SELECT name FROM pragma_index_info(?)').all(x.name).map(c => c.name)) : [];
    const set = new Set([...(/\bSET\b([\s\S]*?)(\bWHERE\b|$)/i.exec(sql)?.[1] || '').matchAll(/(\w+)\s*=/g)].map(x => x[1]));
    let scans = [], searches = 0;
    try {
      for (const { detail } of db.prepare(`EXPLAIN QUERY PLAN ${sql}`).all()) {
        const m = /^SCAN (\w+)/.exec(detail);
        if (m) scans.push({ a: 'assignments', f: 'forks', b: 'assignments', c: 'collecting' }[m[1]] || m[1]); else if (/^SEARCH/.test(detail)) searches++;
      }
    } catch { /* DDL */ }
    scans = scans.filter(t => db.prepare(`SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = ?`).get(t));
    const p = { verb, all: 1 + idx.length, touched: 1 + idx.filter(cols => cols.some(c => set.has(c))).length, scans, searches, ins: (sql.match(/\bIN \(([^)]*)\)/i)?.[1].split(',').length || 0) };
    plans.set(sql, p);
    return p;
  };
  return (sql, changes, results, inserted) => {
    const p = planOf(sql);
    const read = results + p.searches * 2 + p.ins + p.scans.reduce((n, t) => n + db.prepare(`SELECT COUNT(*) AS n FROM ${t}`).get().n, 0);
    const written = !changes ? 0 : p.verb === 'UPDATE' || (p.verb === 'INSERT' && !inserted) ? changes * p.touched : changes * p.all;
    return { rows_read: read, rows_written: written };
  };
}

/** D1 on SQLite.  With `slow`, every statement gives way first, so requests that run at the same time interleave. */
export function fakeD1(slow = null) {
  const db = new DatabaseSync(':memory:');
  db.exec(SCHEMA);
  const bill = billing(db), billed = { r: 0, w: 0 };
  const cache = new Map();
  const prep = sql => { if (!cache.has(sql)) cache.set(sql, db.prepare(sql)); return cache.get(sql); };
  const isRead = sql => /^\s*SELECT/i.test(sql) || /\bRETURNING\b/i.test(sql);
  let queries = 0;
  const lastId = db.prepare('SELECT last_insert_rowid() AS id');
  const note = (sql, changes, results, before) => {
    const m = bill(sql, changes, results, lastId.get().id !== before);
    billed.r += m.rows_read; billed.w += m.rows_written;
    return { changes, ...m };
  };
  class Stmt {
    constructor(sql, args = []) { this.sql = sql; this.args = args; }
    bind(...args) { return new Stmt(this.sql, args); }
    exec1() {
      queries++;
      const before = lastId.get().id;
      if (isRead(this.sql)) {
        const results = prep(this.sql).all(...this.args).map(r => ({ ...r }));
        return { results, meta: note(this.sql, /^\s*SELECT/i.test(this.sql) ? 0 : results.length, results.length, before) };
      }
      return { results: [], meta: note(this.sql, Number(prep(this.sql).run(...this.args).changes), 0, before) };
    }
    async first() { await slow?.(); return this.exec1().results[0] ?? null; }
    async all() { await slow?.(); return this.exec1(); }
    async run() { await slow?.(); return this.exec1(); }
  }
  return {
    raw: db, billed, get queries() { return queries; }, prepare: sql => new Stmt(sql),
    async batch(stmts) {
      await slow?.();
      db.exec('BEGIN');
      try { const out = stmts.map(s => s.exec1()); db.exec('COMMIT'); return out; } catch (e) { db.exec('ROLLBACK'); throw e; }
    },
  };
}

/** The Worker with its outgoing requests counted per invocation, waitUntil included: {worker, max: {path: most}}. */
export function counted(worker) {
  const als = new AsyncLocalStorage(), max = {};
  const calls = {};
  const run = (name, f) => { calls[name] = (calls[name] || 0) + 1; return als.run({ name, n: 0 }, f); };
  return {
    max, calls,
    count() { const s = als.getStore(); if (s) { s.n++; max[s.name] = Math.max(max[s.name] || 0, s.n); } },
    worker: {
      fetch: (req, env, ctx) => run(new URL(req.url).pathname, () => worker.fetch(req, env, ctx)),
      scheduled: (e, env, ctx) => run('cron', () => worker.scheduled(e, env, ctx)),
    },
  };
}

const len = ivs => ivs.reduce((s, [a, b]) => s + b - a, 0);
const toIv = tok => tok.split(':').map(Number);

/**
 * campaigns: [{id, tasks, mean}] served in this order (settings.queue); forks: [{speed, join}] (speed 1 = as measured,
 * join in seconds).  model: 'shared' (this vol-run.yml: a VM claims for its four one-thread lanes), 'lanes' (each lane
 * claims, 2026-12-24) or 'vm' (one 4-thread search per VM, before that).
 * tabs: status pages that stay open.  usage: what the day has used already, {w, r, q}.  faults: {lost: chance that the answer of a claim is lost, die: chance per chunk that the VM dies}.
 */
export async function simulate(plainWorker, { campaigns, forks, model = 'shared', seed = 1, faults = {}, concurrent = false, maxHours = 400, db = null, tabs = 0, usage = null }) {
  const { worker, count, max, calls } = counted(plainWorker);
  const { jwks, pem } = await testKeys();
  const rand = rng(seed);
  const normal = () => Math.sqrt(-2 * Math.log(1 - rand())) * Math.cos(2 * Math.PI * rand());
  let clock = Date.parse('2026-12-24T00:00:00Z');
  const t0 = clock;
  const nowS = () => (clock - t0) / 1000;

  // --- events
  const heap = [];
  let seq = 0;
  const at = (s, fn) => {
    const e = { t: Math.max(s, nowS()), n: seq++, fn };
    heap.push(e);
    let i = heap.length - 1;
    while (i) { const p = (i - 1) >> 1; if (heap[p].t < e.t || (heap[p].t === e.t && heap[p].n < e.n)) break; heap[i] = heap[p]; i = p; }
    heap[i] = e;
  };
  const pop = () => {
    const top = heap[0], e = heap.pop();
    if (heap.length) {
      let i = 0;
      for (;;) {
        let c = 2 * i + 1;
        if (c >= heap.length) break;
        if (c + 1 < heap.length && (heap[c + 1].t < heap[c].t || (heap[c + 1].t === heap[c].t && heap[c + 1].n < heap[c].n))) c++;
        if (e.t < heap[c].t || (e.t === heap[c].t && e.n < heap[c].n)) break;
        heap[i] = heap[c]; i = c;
      }
      heap[i] = e;
    }
    return top;
  };

  // --- campaigns and ledger
  const S = 1.4;
  const camp = new Map(campaigns.map(c => {
    const cost = new Float32Array(c.tasks);
    const mu = Math.log(c.mean) - (S * S) / 2;
    for (let i = 0; i < c.tasks; i++) cost[i] = Math.min(5400, Math.exp(mu + S * normal()));
    return [c.id, { ...c, cost, done: new Uint8Array(c.tasks), covered: 0, runs: new Uint8Array(c.tasks), finishedAt: null, computed: 0, computedAt: null }];
  }));
  const remaining = c => {
    const out = [];
    for (let i = 0; i < c.tasks; i++) if (!c.done[i]) { const s = i; while (i < c.tasks && !c.done[i]) i++; out.push([s, i]); }
    return out;
  };
  const stat = { claims: 0, chunks: 0, refused: 0, busy: 0, waste: 0, runs: 0, errors: [] };

  // --- GitHub
  const fk = forks.map((f, i) => ({ speed: 1, join: 0, ...f, id: i + 2, repo: `u${i + 1}/-K-NOT_THEORY`, free: SLOTS, queue: [], firstRun: null }));
  const byRepo = new Map(fk.map(f => [f.repo, f]));
  const slot = (f, job) => { f.queue.push(job); pump(f); for (let i = 0; i < 3; i++) at(nowS() + 1 + i, () => hook('workflow_job', { action: 'queued' })); };
  const pump = f => { while (f.free > 0 && f.queue.length) { f.free--; const j = f.queue.shift(); at(nowS(), j); } };
  const release = f => { f.free++; pump(f); };
  const runs = new Map();
  let runNo = 1000;
  const slow = concurrent ? () => new Promise(r => setImmediate(r)) : null;
  const env = {
    DB: db || fakeD1(slow), REPO, APP_ID: '1', APP_PRIVATE_KEY: pem, WEBHOOK_SECRET: 's', COLLECTOR_TOKEN: 'c', CONTROLLER_URL: 'https://c.example',
    CAMPAIGN_URL: `https://led.example/campaigns/${campaigns[0].id}/campaign.json`, STATUS_URL: `https://led.example/ledger/${campaigns[0].id}/status.json`,
    CLOCK: () => clock,
  };
  const pending = [];
  const ctx = { waitUntil: p => pending.push(Promise.resolve(p).catch(e => stat.errors.push(String(e?.stack || e)))) };
  const settle = async () => { while (pending.length) await pending.shift(); };

  const oldFetch = globalThis.fetch;
  const reply = (o, s = 200) => new Response(o === null ? null : JSON.stringify(o), { status: s });
  globalThis.fetch = async (url, init = {}) => {
    count();
    const u = String(url);
    let m;
    if ((m = /\/repos\/([^/]+\/[^/]+)\/compare\/([^.]+)\.\.\./.exec(u))) return reply({ status: m[2] === 'main' ? 'identical' : byRepo.get(m[1]).synced ? 'ahead' : 'behind' });
    if ((m = /\/repos\/([^/]+\/[^/]+)\/merge-upstream$/.exec(u))) { byRepo.get(m[1]).synced = true; return reply({}); }
    if ((m = /\/campaigns\/([^/]+)\/campaign\.json$/.exec(u))) {
      const c = camp.get(m[1]);
      return reply({ id: c.id, N: 50, P: 1, M: 16384, wu_size: 4, mode: 'range', total_tasks: c.tasks, open: true, targets: [], runner: { min_commit: 'b'.repeat(40), max_jobs: 20, assignment_wus: 8, deadline_hours: 6 } });
    }
    if ((m = /\/ledger\/([^/]+)\/status\.json$/.exec(u))) {
      const c = camp.get(m[1]);
      return reply({ campaign: c.id, mode: 'range', total_tasks: c.tasks, covered_tasks: c.covered, done: c.covered, accepted: c.covered, n_wus: c.tasks, complete: c.covered === c.tasks, open: true, remaining: remaining(c), need0: [], need1: [], disputed: [], credit: {} });
    }
    if (u.endsWith('/.well-known/jwks')) return reply(jwks);
    if (u.endsWith('/access_tokens')) return reply({ token: 't', expires_at: new Date(clock + 3600e3).toISOString() }, 201);
    if (u.endsWith('/installation')) return reply({ id: 1 });
    if (u.endsWith('/vol-collect.yml/dispatches')) { const inp = JSON.parse(init.body).inputs; at(nowS() + T.collect, () => collect(inp)); return reply(null, 204); }
    if (u.endsWith('/vol-run.yml/dispatches')) { startRun(byRepo.get(/repos\/([^/]+\/[^/]+)\/actions/.exec(u)[1]), JSON.parse(init.body).inputs); return reply(null, 204); }
    if (u.endsWith('/actions/workflows/vol-run.yml')) return reply({ state: 'active' });
    if ((m = /\/actions\/runs\/(\d+)$/.exec(u))) { const r = runs.get(Number(m[1])); return reply({ status: r.over ? 'completed' : 'in_progress', conclusion: r.over ? 'success' : null }); }
    if (u.includes('/artifacts?name=result')) return reply({ total_count: 1, artifacts: [{ name: 'result', expired: false }] });
    if ((m = /^https:\/\/api\.github\.com\/repos\/([^/]+\/[^/]+)$/.exec(u))) return reply({ full_name: m[1], owner: { login: m[1].split('/')[0] }, fork: true, private: false, parent: { full_name: REPO }, default_branch: 'main' });
    return reply({ message: `unexpected ${u}` }, 500);
  };

  const hook = async (event, payload) => {
    const body = JSON.stringify(payload);
    const sig = 'sha256=' + crypto.createHmac('sha256', 's').update(body).digest('hex');
    await worker.fetch(new Request('https://c.example/webhook', { method: 'POST', headers: { 'X-GitHub-Event': event, 'X-Hub-Signature-256': sig }, body }), env, ctx);
  };
  const post = async (path, token, body) => {
    const r = await worker.fetch(new Request(`https://c.example${path}`, { method: 'POST', headers: { Authorization: `Bearer ${token}` }, body: JSON.stringify(body) }), env, ctx);
    return { code: r.status, body: await r.json() };
  };
  const tokenOf = async f => {
    if (f.token && f.tokenExp - nowS() > 60) return f.token;
    f.token = await oidcToken(f.repo, clock);
    f.tokenExp = nowS() + 86400;
    return f.token;
  };

  // --- one run
  function startRun(f, inp) {
    const run = { id: ++runNo, f, asg: inp.assignment, c: camp.get(inp.campaign), ranges: [], over: false, left: 0, tel: { tasks: 0, core_s: 0 } };
    runs.set(run.id, run);
    stat.runs++;
    f.firstRun ??= nowS();
    const ev = action => ({ action, repository: { full_name: f.repo }, workflow_run: { id: run.id, path: '.github/workflows/vol-run.yml', display_title: `knot ${run.asg}`, conclusion: action === 'completed' ? 'success' : null } });
    run.end = () => slot(f, () => at(nowS() + T.result, async () => { run.over = true; release(f); await hook('workflow_run', ev('completed')); }));
    at(nowS() + T.webhook, () => hook('workflow_run', ev('requested')));
    slot(f, () => at(nowS() + T.build, async () => {
      await post('/progress', await tokenOf(f), { assignment: run.asg, event: 'built' });
      release(f);
      const total = len(inp.wus.split(',').map(toIv));
      const vms = Math.min(20, model !== 'vm' ? Math.ceil(total / CORES) : total);
      run.left = vms;
      for (let v = 0; v < vms; v++) slot(f, () => at(nowS() + T.boot, () => startVm(run, v)));
    }));
  }
  function startVm(run, v) {
    const vm = { run, v, speed: run.f.speed * Math.exp(0.1 * normal()), soft: nowS() + SOFT_S, hard: nowS() + HARD_S, jobEnd: nowS() + 340 * 60, lanes: 0 };
    const lanes = model !== 'vm' ? CORES : 1;
    vm.lanes = lanes;
    for (let i = 0; i < lanes; i++) {
      const L = { vm, id: v * 32 + i, open: [], rep: [0, 0], waited: 0, tot: [0, 0] };
      if (model === 'shared') at(nowS() + 3, () => sharedPiece(L));
      else at(nowS() + rand() * 6, () => (model === 'lanes' ? laneClaim(L, false) : vmClaim(L)));
    }
  }
  const laneEnd = L => {
    const { vm } = L;
    if (--vm.lanes) return;
    release(vm.run.f);
    if (--vm.run.left === 0) vm.run.end();
  };
  /** Run the ranges with `threads` searches at once until `limit`; returns {rows, open, end}. */
  function chunk(L, ranges, limitAt, threads, cap) {
    const { run, speed } = L.vm, { c } = run;
    const rows = [], open = [];
    let t = nowS();
    for (const [lo0, hi] of ranges) {
      let lo = lo0;
      while (lo < hi) {
        if (t >= Math.min(limitAt, L.vm.soft)) { open.push([lo, hi]); break; }
        const stopAt = Math.min(limitAt, L.vm.soft, t + cap);
        const busy = new Array(threads).fill(t + T.call);
        let i = lo, core = 0;
        for (;;) {
          let k = 0;
          for (let j = 1; j < threads; j++) if (busy[j] < busy[k]) k = j;
          if (i >= hi || (busy[k] >= stopAt && i > lo)) break;
          const d = c.cost[i] / speed;
          busy[k] += d; core += d; i++;
        }
        const end = Math.max(...busy);
        rows.push({ lo, hi: i, start: t, end, core });
        t = end; lo = i;
      }
    }
    return { rows, open, end: t };
  }
  const bank = (run, rows) => {
    for (const r of rows) {
      run.ranges.push([r.lo, r.hi]);
      stat.chunks++; stat.busy += r.core;
      run.tel.tasks += r.hi - r.lo; run.tel.core_s += (r.end - r.start) * CORES / (model !== 'vm' ? CORES : 1);
      for (let i = r.lo; i < r.hi; i++) { if (run.c.runs[i]) stat.waste += run.c.cost[i]; else run.c.computed++; run.c.runs[i] = 1; }
      if (run.c.computed === run.c.tasks && run.c.computedAt === null) run.c.computedAt = nowS();
    }
  };

  async function laneClaim(L, stop, nonce = crypto.randomBytes(8).toString('hex'), tries = 0) {
    const { vm } = L, { run } = vm;
    stat.claims++;
    const r = await post('/claim', await tokenOf(run.f), {
      assignment: run.asg, lane: L.id, nonce, lanes: CORES, left: vm.soft - nowS(), stop, undone: L.open.map(iv => iv.join(':')),
      done_tasks: L.rep[0], done_nodes: 0, done_secs: L.rep[1] / CORES,
    });
    if (r.code !== 200 || rand() < (faults.lost || 0)) {
      if ((r.code === 200 || r.code === 503) && tries < 10) return at(nowS() + 5 + tries * 2, () => laneClaim(L, stop, nonce, tries + 1));
      return laneEnd(L);
    }
    L.rep = [0, 0]; L.open = [];
    const b = r.body;
    if (!b.tasks) {
      if (b.wait && L.waited < 900) { L.waited += b.wait; return at(nowS() + b.wait, () => laneClaim(L, false)); }
      return laneEnd(L);
    }
    L.waited = 0;
    at(nowS() + T.claim, () => {
      const res = chunk(L, b.ranges.map(toIv), nowS() + b.limit, 1, 3600);
      let { rows, open, end } = res;
      if (end > vm.hard) {     // the lane is stopped in its last chunk
        const cut = rows.pop();
        open = [[cut.lo, cut.hi], ...open];
        end = vm.hard;
      }
      L.open = open;
      if (rand() < (faults.die || 0)) return at(nowS() + (end - nowS()) * rand(), () => laneEnd(L));   // everything of this claim is lost
      return at(end, () => {
        bank(run, rows);
        L.rep = [rows.reduce((s, x) => s + x.hi - x.lo, 0), rows.reduce((s, x) => s + x.end - x.start, 0)];
        return laneClaim(L, nowS() >= vm.soft - 10);
      });
    });
  }

  // the files of the VM in vol-run.yml: queue, end, piece, ask_at, over; its totals not yet reported
  async function sharedAsk(vm, stop, nonce = crypto.randomBytes(8).toString('hex')) {
    const { run } = vm;
    stat.claims++;
    const undone = vm.pendingReq?.undone ?? vm.queue, rep = vm.pendingReq?.rep ?? vm.rep;
    const r = await post('/claim', await tokenOf(run.f), {
      assignment: run.asg, lane: vm.v, nonce, vm: true, lanes: CORES, left: vm.soft - nowS(), stop, vm_done: stop,
      undone: undone.map(iv => iv.join(':')), done_tasks: rep[0], done_nodes: 0, done_secs: rep[1] / CORES,
    });
    if (r.code === 409) { vm.over = true; vm.queue = []; vm.pendingReq = null; return true; }
    if (r.body.unchanged) { vm.askAt = nowS() + 60; vm.end = nowS() + 1800; return false; }
    if (r.code !== 200 || rand() < (faults.lost || 0)) {
      vm.pendingReq = { nonce, stop, undone, rep }; vm.queue = []; vm.askAt = nowS() + 5;
      return false;
    }
    vm.rep = [vm.rep[0] - rep[0], vm.rep[1] - rep[1]];
    vm.pendingReq = null; vm.queue = r.body.ranges.map(toIv);
    if (r.body.tasks) {
      vm.end = nowS() + r.body.limit;
      vm.piece = Math.ceil(r.body.tasks / CORES * Math.min(1, 5400 / r.body.limit));
    } else if (r.body.wait) vm.askAt = nowS() + r.body.wait;
    else vm.over = true;
    return true;
  }
  async function sharedStop(vm, tries = 0) {
    const p = vm.pendingReq;
    const ok = await sharedAsk(vm, p ? p.stop : true, p?.nonce);
    if (tries < 5 && (!ok || (p && !p.stop))) return at(nowS() + 5, () => sharedStop(vm, tries + 1));
    release(vm.run.f);
    if (--vm.run.left === 0) vm.run.end();
  }
  async function sharedPiece(L) {
    const { vm } = L, { run } = vm;
    vm.queue ??= []; vm.rep ??= [0, 0]; vm.end ??= 0; vm.askAt ??= 0;
    vm.queue = [...L.open, ...vm.queue]; L.open = [];
    const over = () => vm.soft - nowS() <= 10 || (!vm.queue.length && vm.over);
    const leave = () => { if (!--vm.lanes) return sharedStop(vm); };
    if (over()) return leave();
    if (!vm.queue.length || nowS() >= vm.end || vm.pendingReq) {
      if (vm.asking || nowS() < vm.askAt) return at(nowS() + 5, () => sharedPiece(L));
      vm.asking = true;
      await sharedAsk(vm, false, vm.pendingReq?.nonce);
      vm.asking = false;
      return at(nowS() + (vm.queue.length ? T.claim : 5), () => sharedPiece(L));
    }
    let n = vm.piece;
    const got = [];
    while (n > 0 && vm.queue.length) {
      const [lo, hi] = vm.queue.shift();
      const mid = Math.min(hi, lo + n);
      if (mid < hi) vm.queue.unshift([mid, hi]);
      got.push([lo, mid]); n -= mid - lo;
    }
    let { rows, open, end } = chunk(L, got, vm.end, 1, 3600);
    if (end > vm.hard) { const cut = rows.pop(); open = [[cut.lo, cut.hi], ...open]; end = vm.hard; }
    if (rand() < (faults.die || 0)) return at(nowS() + (end - nowS()) * rand(), leave);     // the piece is lost
    return at(end, () => {
      bank(run, rows);
      vm.rep[0] += rows.reduce((s, x) => s + x.hi - x.lo, 0); vm.rep[1] += rows.reduce((s, x) => s + x.end - x.start, 0);
      L.open = open;
      return sharedPiece(L);
    });
  }

  async function vmClaim(L, tries = 0) {
    const { vm } = L, { run } = vm;
    stat.claims++;
    const rem = vm.soft - nowS();
    if (rem <= 10) return laneEnd(L);
    const want = L.tot[0] ? Math.max(1, Math.min(20000, Math.round(L.tot[0] / L.tot[1] * Math.min(1800, Math.max(60, rem))))) : 0;
    const r = await post('/claim', await tokenOf(run.f), { assignment: run.asg, want, done_tasks: L.rep[0], done_nodes: 0, done_secs: Math.floor(L.rep[1]) });
    if (r.code !== 200) {
      if (r.code === 503 && tries < 7) return at(nowS() + 2 * (tries + 1) + 4 * rand(), () => vmClaim(L, tries + 1));
      return laneEnd(L);
    }
    if (rand() < (faults.lost || 0)) return at(nowS() + 5, () => vmClaim(L, tries + 1));
    L.rep = [0, 0];
    if (!r.body.tasks) return laneEnd(L);
    at(nowS() + T.claim, () => {
      const { rows, end } = chunk(L, r.body.ranges.map(toIv), Infinity, CORES, 1800);
      if (end > vm.jobEnd) {      // the job is stopped after 340 minutes: its last chunk is lost
        return at(vm.jobEnd, () => { bank(run, rows.filter(x => x.end <= vm.jobEnd)); return laneEnd(L); });
      }
      return at(end, () => {
        bank(run, rows);
        L.rep = [rows.reduce((s, x) => s + x.hi - x.lo, 0), rows.reduce((s, x) => s + x.end - x.start, 0)];
        L.tot[0] += L.rep[0]; L.tot[1] += L.rep[1];
        return vmClaim(L);
      });
    });
  }

  // --- vol-collect
  async function collect(inp) {
    const run = runs.get(Number(inp.run_id)), { c } = run;
    const given = inp.wus.split(',').map(toIv).sort((a, b) => a[0] - b[0]);
    const inside = ([lo, hi]) => { let cur = lo; for (const [a, b] of given) { if (b <= cur) continue; if (a > cur) return false; cur = b; if (cur >= hi) return true; } return false; };
    const sorted = run.ranges.slice().sort((a, b) => a[0] - b[0]);
    const bad = run.ranges.find(iv => !inside(iv)) || sorted.find((iv, i) => i && iv[0] < sorted[i - 1][1]);
    if (bad) { stat.refused++; return post('/collected', 'c', { assignment: inp.assignment, status: 'refused', reason: `range ${bad}` }); }
    for (const [lo, hi] of run.ranges) for (let i = lo; i < hi; i++) if (!c.done[i]) { c.done[i] = 1; c.covered++; }
    if (c.covered === c.tasks && c.finishedAt === null) c.finishedAt = nowS();
    return post('/collected', 'c', { assignment: inp.assignment, status: 'accepted', tasks_accepted: len(run.ranges), ranges_accepted: run.ranges, telemetry: { nodes: 0, core_s: run.tel.core_s } });
  }

  // --- go
  env.DB.raw.prepare('INSERT INTO settings (k, v) VALUES (?, ?), (?, ?)').run('queue', campaigns.map(c => c.id).join(','), 'campaign', campaigns[0].id);
  env.DB.raw.prepare(`INSERT INTO forks (installation_id, repo, owner, state, suspended_reason) VALUES (1, ?, 'main', 'paused', 'paused by admin')`).run(REPO);
  // forks that are there from the start are served together by the first pass; the others join by the webhook
  for (const f of fk.filter(x => !x.join)) env.DB.raw.prepare(`INSERT INTO forks (installation_id, repo, owner, state, default_branch) VALUES (?, ?, ?, 'active', 'main')`).run(f.id, f.repo, f.repo.split('/')[0]);
  for (const f of fk.filter(x => x.join)) at(f.join, () => hook('installation', { action: 'created', installation: { id: f.id }, repositories: [{ full_name: f.repo }] }));
  const all = [...camp.values()];
  const cron = () => {
    worker.scheduled({}, env, ctx);
    if (all.some(c => c.finishedAt === null)) at(nowS() + 900, cron);
  };
  if (usage) env.DB.raw.prepare(`INSERT INTO settings (k, v) VALUES ('usage', ?)`).run(JSON.stringify({ d: '2026-12-24', ...usage }));
  at(1, cron);
  // an open page asks when the controller told it to (web/js/board.js)
  const page = async () => {
    const r = await worker.fetch(new Request('https://c.example/status'), env, ctx);
    at(nowS() + Math.max(60, (await r.json()).poll_s || 0), page);
  };
  for (let i = 0; i < tabs; i++) at(1 + i * 7, page);
  while (heap.length && nowS() < maxHours * 3600) {
    const batch = [pop()];
    // concurrent: requests within one second are served at the same time
    while (concurrent && heap.length && heap[0].t < batch[0].t + 1 && batch.length < 64) batch.push(pop());
    clock = t0 + batch[0].t * 1000;
    await Promise.all(batch.map(e => e.fn()));
    await settle();
    if (all.every(c => c.finishedAt !== null)) break;
  }
  globalThis.fetch = oldFetch;
  const end = Math.max(...all.map(c => c.finishedAt ?? Infinity));
  const start = Math.min(...fk.map(f => f.join));
  const coreH = fk.reduce((s, f) => s + Math.max(0, end - f.join), 0) * SLOTS * CORES / 3600;
  return {
    hours: (end - start) / 3600, use: stat.busy / 3600 / coreH, wasteH: stat.waste / 3600, ...stat, queries: env.DB.queries, maxFetches: max, calls, billed: env.DB.billed, usage: env.DB.raw.prepare(`SELECT v FROM settings WHERE k = 'usage'`).get()?.v, allServedS: Math.max(...fk.map(f => (f.firstRun ?? Infinity) - f.join)),
    finished: Object.fromEntries(all.map(c => [c.id, c.finishedAt === null ? null : c.finishedAt / 3600])),
    computed: Object.fromEntries(all.map(c => [c.id, c.computedAt === null ? null : c.computedAt / 3600])), env,
  };
}

// Tasks as pinned (pins/rcfast.json).  Mean core-seconds per task: N=36 and N=50 measured, between them a factor 4.6 of
// the total per step of N (interpolated).
const PINNED = [['N36', 5832, 341], ['N38', 21435, 1.6e3], ['N40', 21633, 7.3e3], ['N42', 22442, 3.4e4], ['N44', 22542, 1.6e5], ['N46', 22699, 7.3e5], ['N48', 324710, 3.4e6], ['N50', 326566, 1.57e7]]
  .map(([id, tasks, total]) => ({ id, tasks, mean: total / tasks }));
const five = [1, 1, 1, 1, 1].map(speed => ({ speed }));
export const SCENARIOS = {
  'N50 alone, 5 equal forks': { campaigns: PINNED.slice(7), forks: five },
  'N46 alone, 5 equal forks': { campaigns: PINNED.slice(5, 6), forks: five },
  'N36 alone, 5 equal forks': { campaigns: PINNED.slice(0, 1), forks: five },
  'N36..N46 queue, 5 equal forks': { campaigns: PINNED.slice(0, 6), forks: five },
  'N36..N50 queue, 5 equal forks': { campaigns: PINNED, forks: five },
  'N36..N50 queue, 12 equal forks': { campaigns: PINNED, forks: Array.from({ length: 12 }, () => ({ speed: 1 })) },
  'N48, speeds 1 1 .5 .25, one joins after 1 h': { campaigns: PINNED.slice(6, 7), forks: [{ speed: 1 }, { speed: 1 }, { speed: 0.5 }, { speed: 0.25 }, { speed: 1, join: 3600 }] },
};

if (process.argv[1] && import.meta.url === new URL(`file://${fs.realpathSync(process.argv[1])}`).href) {
  const file = process.argv[2] || './worker.mjs';
  const mod = await import(file.startsWith('/') ? `file://${file}` : file);
  const model = process.argv[3] || 'shared';
  const only = process.argv[4];
  for (const [name, sc] of Object.entries(SCENARIOS)) {
    if (only && !name.includes(only)) continue;
    for (const seed of [1, 2, 3]) {
      mod.resetCaches();
      const r = await simulate(mod.default, { ...sc, model, seed });
      console.log(`${name} | seed ${seed} | ${r.hours.toFixed(2)} h | cores busy ${(100 * r.use).toFixed(1)}% | run twice ${r.wasteH.toFixed(1)} core-h | ${r.runs} runs, ${r.chunks} chunks, ${r.claims} claims, ${r.queries} D1 | requests of one invocation at most ${JSON.stringify(r.maxFetches)}, all forks served after ${Math.round(r.allServedS)} s | refused ${r.refused}${r.errors.length ? ` | ERRORS ${r.errors.length}: ${r.errors[0].slice(0, 200)}` : ''}`);
      if (process.env.V) console.log('   ', JSON.stringify(r.computed), JSON.stringify(r.finished));
    }
  }
}
