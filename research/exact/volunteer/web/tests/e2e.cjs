// Page test: node web/tests/e2e.cjs   (needs Chromium and Playwright)
//
// Tests both WU mode and Range mode (N48, 349,447 tasks, 4 forks), verifying:
// - Canvas 2D Telemetry Pit Wall track (racers genuinely separated in range mode)
// - Canvas 2D Zoomable Coverage Map (zero 349k DOM explosion)
// - Live timing rows, "Your fork", classification leaderboard, controller-down fallback, and mobile viewport.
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

async function openPage(browser, base, controllerPath, statusPath, viewport) {
  const context = await browser.newContext({ viewport: viewport || { width: 1280, height: 900 } });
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

async function main() {
  const server = await serve({
    '/fixture/wu/status': CONTROLLER_WU,
    '/fixture/wu/ledger.json': LEDGER_WU,
    '/fixture/range/status': CONTROLLER_RANGE,
    '/fixture/range/ledger.json': LEDGER_RANGE,
    '/down/status': 'down',
  });
  const base = `http://127.0.0.1:${server.address().port}`;
  const browser = await chromium.launch({ args: ['--use-gl=swiftshader', '--enable-unsafe-swiftshader', '--ignore-gpu-blocklist'] });
  let step = 'start';
  try {
    // ---- 1. Range mode (N48, 349,447 tasks, 4 forks) ----
    step = 'range mode';
    {
      const { context, page, errors } = await openPage(browser, base, '/fixture/range', '/fixture/range/ledger.json');
      await page.waitForTimeout(350); // let Canvas render cleanly
      assert.equal(await page.textContent('#t-forks'), '4', '4 active forks');
      assert.equal(await page.textContent('#t-parts-label'), 'VMs active');
      assert.equal(await page.textContent('#t-parts'), '51', '80 - 29 completed = 51 active VMs');
      assert.equal(await page.textContent('#h-done'), '41,700');
      assert.match(await page.textContent('#h-of'), /of 349,447/);
      assert.match(await page.textContent('#open-intervals'), /Open intervals: 1/);

      // Verify racers are NOT glued together!
      const pos = await page.evaluate(() => window.__board.racerPositions);
      assert.equal(pos.length, 4, '4 racers on track');
      assert.ok(pos.every(p => p.stage === 2), 'all 4 running forks are in Compute (stage 2), not stuck in Setup');
      const xs = pos.map(p => p.x);
      const uniqueXs = new Set(xs.map(x => x.toFixed(3)));
      assert.equal(uniqueXs.size, 4, `all 4 racers have distinct x positions: ${xs.join(', ')}`);
      assert.ok(xs[0] > xs[1] && xs[1] > xs[2] && xs[2] > xs[3], `racers ordered by real sprint progress: ${xs.join(', ')}`);

      // Verify ZERO 349k DOM explosion!
      const mapDivs = await page.locator('#course-map div').count();
      assert.ok(mapDivs < 30, `coverage map uses Canvas (found only ${mapDivs} divs, not 349,447)`);
      assert.equal(await page.locator('#coverage-canvas').count(), 1);
      assert.equal(await page.locator('#board .vm-bar').count(), 4, '4 live 20-VM sparkbars');
      assert.equal(await page.locator('#credit li').count(), 3, '3 leaderboard entries');
      assert.deepEqual(errors, []);

      if (process.env.E2E_SHOT_RANGE) {
        await page.screenshot({ path: process.env.E2E_SHOT_RANGE, fullPage: true });
      }
      await context.close();
    }

    // ---- 2. Legacy WU mode ----
    step = 'wu mode';
    {
      const { context, page, errors, requests } = await openPage(browser, base, '/fixture/wu', '/fixture/wu/ledger.json');
      assert.equal(await page.textContent('#t-forks'), '2', 'forks working');
      assert.equal(await page.textContent('#t-parts'), '2', 'parts running');
      assert.equal(await page.textContent('#h-done'), '3', 'work units done');
      assert.equal(await page.textContent('#t-nodes'), '1.2 million', 'search nodes');
      assert.match(await page.textContent('#status-text'), /2 forks computing now/);
      assert.match(await page.textContent('#h-of'), /of 10/);

      const pos = await page.evaluate(() => window.__board.racerPositions);
      const xa = pos.find(r => r.id[0] === 'a').x, xb = pos.find(r => r.id[0] === 'b').x;
      assert.ok(xa > 0.22 && xa < 0.84, `alice is inside Compute (${xa})`);
      assert.ok(xb >= 0 && xb < 0.12, `bob is inside Sent (${xb})`);

      const alice = page.locator('#board .run[data-assignment="' + 'a'.repeat(32) + '"]');
      assert.equal(await alice.locator('.tile').count(), 4);
      assert.equal(await alice.locator('.tile[data-state="running"]').count(), 2);
      assert.equal(await alice.locator('.pipe li[data-state="now"]').getAttribute('data-stage'), 'compute');

      // Join links & Your fork
      assert.equal(await page.getAttribute('#link-fork', 'href'), 'https://github.com/chai314/-K-NOT_THEORY/fork');
      assert.match(await page.getAttribute('#link-install', 'href'), /^https:\/\/github\.com\/apps\/pandmonium-runner\/installations\/new$/);
      await page.fill('#gh-user', 'alice');
      assert.match(await page.textContent('#my-fork'), /Recorded so far: 2 work units/);
      assert.equal(await page.locator('#my-fork .mine-run .tiles.big .tile').count(), 4);
      await page.fill('#gh-user', 'dave');
      assert.match(await page.textContent('#my-fork'), /Actions are off/);
      await page.fill('#gh-user', 'erin');
      assert.match(await page.textContent('#my-fork'), /Update branch/);
      await page.fill('#gh-user', 'fay');
      assert.match(await page.textContent('#my-fork'), /Discard commits/);
      await page.fill('#gh-user', 'gus');
      assert.match(await page.textContent('#my-fork'), /Paused by you/);
      await page.fill('#gh-user', 'zed');
      assert.match(await page.textContent('#my-fork'), /Not joined yet/);

      const polls = requests.filter(u => /\/fixture\/wu\/status/.test(u)).length;
      assert.ok(polls <= 2, `polled ${polls} times`);
      assert.deepEqual(errors, []);
      if (process.env.E2E_SHOT) await page.screenshot({ path: process.env.E2E_SHOT, fullPage: true });
      await context.close();
    }

    // ---- 3. Controller down ----
    step = 'controller down';
    {
      const { context, page, errors } = await openPage(browser, base, '/down', '/fixture/range/ledger.json');
      assert.match(await page.textContent('#board-msg'), /not reachable/);
      assert.match(await page.textContent('#status-text'), /not reachable/);
      assert.equal(await page.locator('#coverage-canvas').count(), 1);
      assert.deepEqual(errors, []);
      await context.close();
    }

    // ---- 4. Phone viewport ----
    step = 'phone';
    {
      const { context, page, errors } = await openPage(browser, base, '/fixture/range', '/fixture/range/ledger.json', { width: 390, height: 800 });
      await page.waitForTimeout(250);
      await page.fill('#gh-user', 'chai314');
      if (process.env.E2E_SHOT_PHONE) await page.screenshot({ path: process.env.E2E_SHOT_PHONE, fullPage: true });
      const overflow = await page.evaluate(() => document.documentElement.scrollWidth - document.documentElement.clientWidth);
      assert.ok(overflow <= 0, `horizontal overflow ${overflow}px`);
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
