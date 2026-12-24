// Page test: node web/tests/e2e.cjs   (needs Chromium and Playwright)
//
// Set E2E_CHANNEL=msedge or chrome to use an installed browser instead of Playwright's own Chromium.
//
// Tests range mode (N48, 349,447 tasks, 4 forks) and work-unit mode:
// - the driver list and the paint on the track: measured progress only, one colour per fork
// - the race: cars lap, the director changes shots and cars by itself, subtitles run
// - following one driver, SD and HD, full screen, the first-person view with the live figures and what stands beside the road
// - the join steps with a fork in every state, a second campaign with its own ledger
// - a controller that is down, no runs, reduced motion, and phone viewports.
'use strict';
const { chromium } = require('playwright');
const http = require('node:http');
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');

const WEB = path.resolve(__dirname, '..');
const TYPES = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.woff2': 'font/woff2', '.json': 'application/json' };

const NOW = new Date().toISOString();
const AGO = s => new Date(Date.now() - s * 1000).toISOString();

const CONTROLLER_WU = {
  campaign: 'TEST',
  info: { id: 'TEST', N: 36, P: 0, M: 256, wu_size: 2, mode: 'wu', targets: [{ name: '5_2', L: 36 }, { name: '6_1', L: 40 }] },
  forks: [{ owner: 'alice', repo: 'alice/-K-NOT_THEORY', state: 'active' }, { owner: 'bob', repo: 'bob/-K-NOT_THEORY', state: 'active' },
    { owner: 'dave', repo: 'dave/-K-NOT_THEORY', state: 'paused', need: 'actions' }, { owner: 'erin', repo: 'erin/-K-NOT_THEORY', state: 'needs_sync', need: 'sync' },
    { owner: 'fay', repo: 'fay/-K-NOT_THEORY', state: 'needs_sync', need: 'own' }, { owner: 'gus', repo: 'gus/-K-NOT_THEORY', state: 'owner_paused', need: 'resume' }],
  assignments: [
    { id: 'a'.repeat(32), owner: 'alice', repo: 'alice/-K-NOT_THEORY', campaign: 'TEST', run_id: 4242, wus: [0, 1], state: 'running', created: AGO(300), deadline: AGO(-6 * 3600),
      parts: { 0: { state: 'done', seconds: 60, nodes: 1200000, since: AGO(200) }, 1: { state: 'running', since: AGO(30) }, 2: { state: 'running', since: AGO(45) }, 3: { state: 'pending', since: AGO(300) } },
      jobs: { queued: 0, in_progress: 2, completed: 1 } },
    { id: 'b'.repeat(32), owner: 'bob', repo: 'bob/-K-NOT_THEORY', campaign: 'TEST', run_id: null, wus: [2], state: 'dispatched', created: AGO(20), deadline: AGO(-6 * 3600),
      parts: { 4: { state: 'pending' }, 5: { state: 'failed' } }, jobs: { queued: 2, in_progress: 0, completed: 0 } },
    { id: 'c'.repeat(32), owner: 'carol', repo: 'carol/-K-NOT_THEORY', campaign: 'TEST', run_id: 7, wus: [5], state: 'done', created: AGO(4000), finished: AGO(3000), deadline: NOW,
      parts: { 10: { state: 'done', seconds: 50, nodes: 5 }, 11: { state: 'done', seconds: 70, nodes: 5 } }, jobs: {} },
  ],
  events: [{ t: AGO(20), kind: 'dispatch', detail: 'bob/-K-NOT_THEORY: work units 2' }, { t: AGO(300), kind: 'dispatch', detail: 'alice/-K-NOT_THEORY: work units 0,1' }],
  totals: { forks: 6, active_forks: 2, live_assignments: 2, parts_running: 2, parts_done: 3, campaign: null, wus_per_day: 2, eta_hours: 84, every_min: 5 },
};
const LEDGER_WU = { campaign: 'TEST', generated: NOW, n_wus: 10, accepted: 3, need0: [0, 1, 2, 3, 6], need1: [[4, 'dave']], disputed: [5],
  credit: { alice: 2, bob: 1 } };

// Range mode fixture (mirrors live N48 with 349,447 tasks and 4 active forks)
const CONTROLLER_RANGE = {
  campaign: 'N48',
  info: { id: 'N48', N: 48, P: 0, M: 16384, wu_size: 8, mode: 'range', total_tasks: 349447,
    targets: [{ name: '8_1', L: 50 }, { name: '8_2', L: 50 }, { name: '9_47', L: 50 }] },
  forks: [
    { owner: 'chai314', repo: 'chai314/-K-NOT_THEORY', state: 'active' },
    { owner: 'theoryknot69', repo: 'theoryknot69/-K-NOT_THEORY', state: 'active' },
    { owner: 'Hrishikesh1104', repo: 'Hrishikesh1104/-K-NOT_THEORY', state: 'active' },
    { owner: 'DevvvvvShah', repo: 'DevvvvvShah/-K-NOT_THEORY', state: 'active' },
  ],
  assignments: [
    { id: '1'.repeat(32), owner: 'chai314', repo: 'chai314/-K-NOT_THEORY', campaign: 'N48', run_id: 9001, wus: ['0:10000'], state: 'running', created: AGO(7200), deadline: AGO(-14400),
      vms_done: 14, tasks_done: 6820, nodes_done: 1840000000, cpu_secs: 420, parts: {}, jobs: {} },
    { id: '2'.repeat(32), owner: 'theoryknot69', repo: 'theoryknot69/-K-NOT_THEORY', campaign: 'N48', run_id: 9002, wus: ['10000:20000'], state: 'running', created: AGO(6400), deadline: AGO(-15200),
      vms_done: 10, tasks_done: 4950, nodes_done: 1310000000, cpu_secs: 360, parts: {}, jobs: {} },
    { id: '3'.repeat(32), owner: 'Hrishikesh1104', repo: 'Hrishikesh1104/-K-NOT_THEORY', campaign: 'N48', run_id: 9003, wus: ['20000:30000'], state: 'running', created: AGO(4200), deadline: AGO(-17400),
      vms_done: 5, tasks_done: 2410, nodes_done: 640000000, cpu_secs: 210, parts: {}, jobs: {} },
    { id: '4'.repeat(32), owner: 'DevvvvvShah', repo: 'DevvvvvShah/-K-NOT_THEORY', campaign: 'N48', run_id: 9004, wus: ['30000:40000'], state: 'running', created: AGO(1800), deadline: AGO(-19800),
      vms_done: 0, tasks_done: 0, nodes_done: 0, cpu_secs: 0, parts: {}, jobs: {} },
  ],
  leaderboard: [
    { owner: 'chai314', tasks: 18400, pct: 5.27, nodes: 5120000000, elapsed_s: 1120, mnodes_per_sec: 4.57, live: { vms_done: 14, tasks_done: 6820, nodes_done: 1840000000, cpu_secs: 420 } },
    { owner: 'theoryknot69', tasks: 14200, pct: 4.06, nodes: 3890000000, elapsed_s: 990, mnodes_per_sec: 3.93, live: { vms_done: 10, tasks_done: 4950, nodes_done: 1310000000, cpu_secs: 360 } },
    { owner: 'hrishikesh1104', tasks: 9100, pct: 2.60, nodes: 2410000000, elapsed_s: 680, mnodes_per_sec: 3.54, live: { vms_done: 5, tasks_done: 2410, nodes_done: 640000000, cpu_secs: 210 } },
  ],
  events: [
    { t: AGO(60), kind: 'dispatch', detail: 'DevvvvvShah/-K-NOT_THEORY: range 30000:40000' },
    { t: AGO(180), kind: 'collected', detail: 'chai314/-K-NOT_THEORY: 18,400 tasks recorded' },
  ],
  totals: { forks: 4, active_forks: 4, live_assignments: 4, parts_running: 0, parts_done: 0,
    campaign: { n_wus: 349447, accepted: 41700, mode: 'range', total_tasks: 349447 }, wus_per_day: 41700, eta_hours: 177, every_min: 15 },
};
const LEDGER_RANGE = {
  campaign: 'N48', mode: 'range', generated: NOW, total_tasks: 349447, n_wus: 349447, accepted: 41700,
  remaining: [[41700, 349447]],
  credit: { chai314: 18400, theoryknot69: 14200, hrishikesh1104: 9100 },
  nodes: { chai314: 5120000000, theoryknot69: 3890000000, hrishikesh1104: 2410000000 },
};

const SVG = '<svg xmlns="http://www.w3.org/2000/svg" width="10" height="10"/>';

function serve(routes) {
  const server = http.createServer((req, res) => {
    const url = new URL(req.url, 'http://x');
    if (/\/badge\/[A-Za-z0-9-]+\.svg$/.test(url.pathname)) { res.writeHead(200, { 'Content-Type': 'image/svg+xml' }); res.end(SVG); return; }
    if (routes[url.pathname]) {
      const r = routes[url.pathname];
      if (r === 'down') { res.writeHead(503); res.end('down'); return; }
      res.writeHead(200, { 'Content-Type': 'application/json', 'Access-Control-Allow-Origin': '*' });
      res.end(JSON.stringify(r));
      return;
    }
    const file = path.join(WEB, url.pathname === '/' ? 'index.html' : url.pathname);
    if (!file.startsWith(WEB) || !fs.existsSync(file) || fs.statSync(file).isDirectory()) { res.writeHead(404); res.end('not found'); return; }
    res.writeHead(200, { 'Content-Type': TYPES[path.extname(file)] || 'application/octet-stream' });
    res.end(fs.readFileSync(file));
  });
  return new Promise(resolve => server.listen(0, '127.0.0.1', () => resolve(server)));
}

async function openPage(browser, base, controllerPath, statusPath, { webgl = true, acts = false, ...options } = {}) {
  const context = await browser.newContext({ viewport: { width: 1280, height: 900 }, ...options });
  if (!acts) await context.addInitScript(() => { window.__acts = false; });
  if (!webgl) await context.addInitScript(() => { const get = HTMLCanvasElement.prototype.getContext; HTMLCanvasElement.prototype.getContext = function (kind, ...a) { return kind === 'webgl2' ? null : get.call(this, kind, ...a); }; });
  await context.route('https://github.com/**', r => r.fulfill({ status: 200, contentType: 'image/svg+xml', body: SVG }));
  const page = await context.newPage();
  const errors = [];
  const requests = [];
  page.on('pageerror', e => errors.push(`pageerror: ${e.message}`));
  page.on('console', m => { if (m.type() === 'error' && !/Failed to load resource/.test(m.text())) errors.push(`console: ${m.text()}`); });
  page.on('request', r => requests.push(r.url()));
  const q = new URLSearchParams({ controller: `${base}${controllerPath}`, status: `${base}${statusPath}` });
  await page.goto(`${base}/index.html?${q}`);
  await page.waitForFunction(() => window.__board && window.__board.polled >= 1, null, { timeout: 15000 })
    .catch(e => { throw new Error(`${e.message.split('\n')[0]} ${errors.join('; ')}`); });
  return { context, page, errors, requests };
}
const hud = page => page.textContent('#hud-h');
const row = (page, c) => page.locator(`#board .run[data-assignment="${c.repeat(32)}"]`);

async function main() {
  // A run of another campaign, whose ledger is a file of its own beside the first.
  const two = structuredClone(CONTROLLER_RANGE);
  two.assignments[3] = { ...two.assignments[3], owner: 'chai314', repo: 'chai314/-K-NOT_THEORY', campaign: 'N44', wus: ['0:500'], tasks_done: 125, vms_done: 1 };
  const lone = structuredClone(CONTROLLER_RANGE);
  lone.assignments = []; lone.totals.active_forks = 0;
  const server = await serve({
    '/fixture/wu/status': CONTROLLER_WU,
    '/fixture/wu/ledger.json': LEDGER_WU,
    '/fixture/range/status': CONTROLLER_RANGE,
    '/fixture/range/ledger.json': LEDGER_RANGE,
    '/fixture/two/status': two,
    '/fixture/two/ledger/N48/status.json': LEDGER_RANGE,
    '/fixture/two/ledger/N44/status.json': { ...LEDGER_RANGE, campaign: 'N44', total_tasks: 20000, n_wus: 20000, accepted: 0, remaining: [[0, 20000]], credit: {}, nodes: {} },
    '/fixture/lone/status': lone,
    '/down/status': 'down',
  });
  const base = `http://127.0.0.1:${server.address().port}`;
  const browser = await chromium.launch({ channel: process.env.E2E_CHANNEL || undefined, args: ['--enable-unsafe-swiftshader', '--ignore-gpu-blocklist'] });
  const shot = async (page, name) => { if (process.env.E2E_SHOTS) await page.screenshot({ path: path.join(process.env.E2E_SHOTS, name), fullPage: true }); };
  let step = 'start';
  try {
    step = 'range mode';
    {
      const { context, page, errors } = await openPage(browser, base, '/fixture/range', '/fixture/range/ledger.json');
      assert.equal(await page.textContent('#race-h'), '4 cars on track');
      assert.equal(await page.textContent('#t-forks'), '4', '4 active forks');
      assert.equal(await page.textContent('#t-parts'), '51', '80 - 29 finished = 51 VMs computing');
      assert.equal(await page.textContent('#h-done'), '41,700');
      assert.match(await page.textContent('#h-of'), /of 349,447/);
      assert.equal(await hud(page), 'N48 is 11.9% verified');
      const board = await page.evaluate(() => window.__board);
      assert.equal(board.total, 349447);
      assert.deepEqual(board.cars.map(c => c.share), [.682, .495, .241, 0], 'measured shares, best first');
      assert.equal(new Set(board.cars.map(c => c.color)).size, 4, 'every fork has its own colour');
      assert.match(await row(page, '1').textContent(), /68\.2%/);
      assert.match(await row(page, '4').textContent(), /no report yet/, 'no estimate is shown as progress');
      assert.ok(await page.locator('body *').count() < 600, 'the map is a canvas, not one element per task');

      step = 'the race';
      const show = () => page.evaluate(() => ({ ...window.__show, line: document.getElementById('subtitle').textContent }));
      const s0 = await show(); await page.waitForTimeout(2000); const s1 = await show();
      s0.laps.forEach((l, i) => assert.ok(s1.laps[i] - l > .03 && s1.laps[i] - l < .25, `car ${i} drove ${s1.laps[i] - l} laps in 2 s`));
      const kinds = new Set(), cars = new Set(), lines = new Set();
      for (let i = 0; i < 100; i++) { const s = await show(); kinds.add(s.kind); if (s.car) cars.add(s.car); if (s.line) lines.add(s.line); await page.waitForTimeout(500); }
      assert.ok(['wide', 'chase', 'onboard'].every(k => kinds.has(k)), `the director used ${[...kinds]}`);
      assert.ok(cars.size >= 2, 'the camera goes from car to car');
      assert.ok(lines.size >= 6, `${lines.size} subtitles in 50 s`);
      console.log([...lines].map(l => `  "${l}"`).join('\n'));

      step = 'cameras by hand';
      await row(page, '2').locator('.run-top').click();
      assert.equal(await row(page, '2').locator('.run-top').getAttribute('aria-expanded'), 'true');
      await page.waitForFunction(() => window.__show.car === '2'.repeat(32));
      await page.waitForTimeout(2500);
      assert.equal((await show()).kind, 'chase');
      assert.equal(await hud(page), 'theoryknot69'); assert.match(await page.textContent('#hud-p'), /4,950 of 10,000 tasks reported/);
      await shot(page, 'chase.png');
      const box = await page.locator('#glass').boundingBox();
      await page.mouse.move(box.x + 500, box.y + 420); await page.mouse.down(); await page.mouse.move(box.x + 200, box.y + 300, { steps: 5 }); await page.mouse.up(); await page.mouse.wheel(0, 40);
      const f = await show(); assert.ok(['chase', 'onboard'].includes(f.kind), 'the picture cannot be dragged'); assert.equal(f.car, '2'.repeat(32));

      step = 'onboard';
      await row(page, '2').locator('.ride').click();
      await page.waitForFunction(() => window.__show.inside);
      assert.equal((await show()).webgl, true);
      const kpis = await page.evaluate(() => window.__board.kpis.map(k => `${k.big} ${k.small}`));
      for (const want of ['11.9% of N48 verified', '51 VMs computing right now', '307,747 tasks to go in N48', '41,700 tasks in the last day', '7 days left in N48 at this pace']) assert.ok(kpis.includes(want), `${want} is on the boards: ${kpis}`);
      await page.waitForTimeout(900); await shot(page, 'onboard.png');
      const heard = new Set(); let hits = 0; for (let i = 0; i < 90; i++) { heard.add((await show()).line); hits += await page.evaluate(() => window.__show.bodies); await page.waitForTimeout(500); }
      const { SPOTTED } = await page.evaluate(() => import('./js/script.js').then(m => ({ SPOTTED: m.SPOTTED }))), sights = Object.values(SPOTTED).flat(2);
      assert.ok([...heard].filter(l => sights.includes(l)).length >= 1, `the commentators mention what the car passes: ${[...heard]}`);
      assert.ok(hits > 0, 'something was hit in 45 seconds');
      assert.equal(await page.locator('text=/click anything/i').count(), 0);
      await page.click('[data-quality="hd"]'); await page.waitForTimeout(200);      // a slow test machine may be in SD already
      const wide = () => page.evaluate(() => document.getElementById('scene').width), hd = await wide();
      await page.click('[data-quality="sd"]'); await page.waitForTimeout(200); assert.ok(await wide() < hd, 'SD draws fewer pixels'); await page.waitForFunction(() => window.__show.land === 0, null, { timeout: 8000 });
      assert.equal(await page.getAttribute('[data-quality="sd"]', 'aria-pressed'), 'true');
      await page.click('[data-quality="hd"]'); await page.waitForTimeout(200); assert.equal(await wide(), hd); await page.waitForFunction(() => window.__show.land === 1, null, { timeout: 8000 });
      await page.click('#full'); await page.waitForFunction(() => document.fullscreenElement?.id === 'circuit');
      await page.click('#full'); await page.waitForFunction(() => !document.fullscreenElement);
      await row(page, '2').locator('.run-top').click();
      await page.waitForFunction(() => window.__show.kind === 'wide', null, { timeout: 60000 });
      await page.waitForFunction(() => /^N48 is/.test(document.getElementById('hud-h').textContent));
      await page.mouse.move(5, 5); await page.waitForTimeout(2300);
      await shot(page, 'range.png');
      assert.deepEqual(errors, []);
      await context.close();
    }

    step = 'cutscenes';
    {
      const { context, page, errors } = await openPage(browser, base, '/fixture/range', '/fixture/range/ledger.json', { acts: true });
      await page.waitForFunction(() => window.__show.act, null, { timeout: 70000 });
      const act = await page.evaluate(() => window.__show.act), title = await hud(page), lines = new Set();
      while (await page.evaluate(a => window.__show.act === a, act)) { lines.add(await page.textContent('#subtitle')); await page.waitForTimeout(400); }
      assert.ok(lines.size >= 6, `${act}: ${[...lines]}`); assert.ok(title.length > 3 && !/N48/.test(title)); console.log(`  cutscene: ${act}, "${title}", ${lines.size} lines`);
      const a = await page.evaluate(() => window.__show.laps); await page.waitForTimeout(1500); const b = await page.evaluate(() => window.__show.laps);
      b.forEach((l, i) => assert.ok(l > a[i], 'everybody races on afterwards'));
      assert.deepEqual(errors, []); await context.close();
    }

    step = 'two campaigns';
    {
      const { context, page, errors } = await openPage(browser, base, '/fixture/two', '/fixture/two/ledger/N48/status.json');
      assert.equal(await page.locator('#camps button').count(), 2);
      assert.equal(await page.evaluate(() => window.__board.cars.length), 4, 'all cars race together');
      assert.match(await page.textContent('#status-text'), /3 forks computing now/, 'two runs of one fork count once');
      assert.equal(await page.evaluate(() => window.__board.camp), 'N48', 'the paint is the campaign with most cars');
      await row(page, '4').locator('.run-top').click();
      await page.waitForFunction(() => window.__board.camp === 'N44' && window.__board.total === 20000);
      assert.equal(await page.locator('#camps [aria-pressed="true"]').textContent(), 'N44');
      assert.deepEqual(errors, []);
      await context.close();
    }

    step = 'work-unit mode';
    {
      const { context, page, errors, requests } = await openPage(browser, base, '/fixture/wu', '/fixture/wu/ledger.json');
      assert.equal(await page.textContent('#t-forks'), '2', 'active forks');
      assert.equal(await page.textContent('#t-parts'), '2', 'parts running');
      assert.equal(await page.textContent('#h-done'), '3', 'work units done');
      assert.equal(await page.textContent('#t-nodes'), '1.2 million', 'search nodes');
      assert.match(await page.textContent('#status-text'), /2 forks computing now/);
      assert.match(await hud(page), /TEST is 30\.0% verified/);
      assert.ok(await page.isVisible('#k-disp'), 'the legend names disputed units');
      await row(page, 'a').locator('.run-top').click();
      assert.match(await row(page, 'a').textContent(), /25\.0%/, '1 of 4 parts');
      assert.match(await row(page, 'a').textContent(), /1 of 4 parts/);
      assert.equal(await row(page, 'a').getAttribute('data-stage'), 'compute');
      assert.equal(await row(page, 'b').getAttribute('data-stage'), 'sent');

      assert.equal(await page.getAttribute('#link-fork', 'href'), 'https://github.com/chai314/-K-NOT_THEORY/fork');
      assert.match(await page.getAttribute('#link-install', 'href'), /^https:\/\/github\.com\/apps\/pandmonium-runner\/installations\/new$/);
      for (const [name, want] of [['alice', /On track.*1 of 4 parts reported.*2 work units recorded in TEST/], ['dave', /Actions are off/], ['erin', /Update branch/], ['fay', /Discard commits/], ['gus', /Paused by you/], ['zed', /Not joined yet/]]) {
        await page.fill('#gh-user', name);
        assert.match(await page.textContent('#my-fork'), want, name);
      }
      const polls = requests.filter(u => /\/fixture\/wu\/status/.test(u)).length;
      assert.ok(polls <= 2, `polled ${polls} times`);
      assert.deepEqual(errors, []);
      await shot(page, 'wu.png');
      await context.close();
    }

    step = 'no runs';
    {
      const { context, page, errors } = await openPage(browser, base, '/fixture/lone', '/fixture/range/ledger.json');
      assert.equal(await page.textContent('#race-h'), 'The track is clear');
      assert.match(await page.textContent('#board-msg'), /No fork has joined yet/);
      assert.deepEqual(errors, []);
      await context.close();
    }

    step = 'controller down';
    {
      const { context, page, errors } = await openPage(browser, base, '/down', '/fixture/range/ledger.json');
      assert.match(await page.textContent('#board-msg'), /not reachable/);
      assert.match(await page.textContent('#status-text'), /not reachable/);
      assert.equal(await hud(page), 'N48 is 11.9% verified', 'the ledger still shows');
      assert.deepEqual(errors, []);
      await page.waitForTimeout(2000);
      await shot(page, 'down.png');
      await context.close();
    }

    step = 'reduced motion';
    {
      const { context, page, errors } = await openPage(browser, base, '/fixture/range', '/fixture/range/ledger.json', { reducedMotion: 'reduce' });
      await row(page, '1').locator('.run-top').click();
      await row(page, '1').locator('.ride').click();
      await page.waitForFunction(() => window.__show.inside);
      const laps = () => page.evaluate(() => [window.__show.laps, document.getAnimations().length, window.__show.debris]);
      const before = await laps(); await page.waitForTimeout(800);
      assert.deepEqual(await laps(), before, 'nothing moves');
      assert.equal(before[1], 0);
      await row(page, '1').locator('.run-top').click();
      await page.waitForFunction(() => !window.__show.inside);
      assert.deepEqual(errors, []);
      await context.close();
    }

    step = 'no WebGL';
    {
      const { context, page, errors } = await openPage(browser, base, '/fixture/range', '/fixture/range/ledger.json', { webgl: false });
      assert.equal(await page.evaluate(() => window.__show.webgl), false);
      const a = await page.evaluate(() => window.__show.laps[0]); await page.waitForTimeout(1200);
      assert.ok(await page.evaluate(() => window.__show.laps[0]) > a, 'the flat map races too');
      await page.click('.run-top'); assert.equal(await page.evaluate(() => window.__show.kind), 'wide');
      await shot(page, 'flat.png'); assert.deepEqual(errors, []);
      await context.close();
    }

    step = 'subtitles without scrolling';
    for (const [width, height] of [[1440, 900], [1280, 600], [1000, 520], [820, 700], [600, 480], [390, 844], [390, 660], [320, 568], [844, 390]]) {
      const { context, page } = await openPage(browser, base, '/fixture/two', '/fixture/two/ledger/N48/status.json', { viewport: { width, height } });
      await page.waitForFunction(() => document.querySelector('#subtitle span'));
      const r = await page.evaluate(() => { const q = s => document.querySelector(s).getBoundingClientRect(); return { sub: q('#subtitle span').bottom, buttons: q('#view').bottom, hud: q('.hud').bottom, top: q('#subtitle span').top, bar: q('.bar').height, map: q('#circuit').top }; });
      assert.ok(r.sub <= height && r.buttons <= height, `${width}x${height}: subtitles end at ${r.sub}, buttons at ${r.buttons}`);
      assert.ok(r.hud <= r.top, `${width}x${height}: the caption (${r.hud}) meets the subtitles (${r.top})`);
      await context.close();
    }

    step = 'phone';
    for (const width of [390, 320]) {
      const { context, page, errors } = await openPage(browser, base, '/fixture/range', '/fixture/range/ledger.json', { viewport: { width, height: 800 }, hasTouch: true, isMobile: true });
      await page.fill('#gh-user', 'chai314');
      await page.waitForTimeout(2200);
      await shot(page, `phone-${width}.png`);
      await row(page, '1').locator('.run-top').click();
      await row(page, '1').locator('.ride').click();
      await page.waitForTimeout(3200);
      if (process.env.E2E_SHOTS) await page.screenshot({ path: path.join(process.env.E2E_SHOTS, `phone-onboard-${width}.png`) });
      const overflow = await page.evaluate(() => document.documentElement.scrollWidth - document.documentElement.clientWidth);
      assert.ok(overflow <= 0, `horizontal overflow ${overflow}px at ${width}px`);
      assert.deepEqual(errors, []);
      await context.close();
    }

    console.log('E2E PASS');
  } catch (e) {
    console.log(`E2E FAIL: ${step}: ${e.message}`);
    process.exitCode = 1;
  } finally {
    await browser.close();
    server.close();
  }
}
main();
