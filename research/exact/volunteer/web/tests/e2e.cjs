// Page test: node web/tests/e2e.cjs   (needs Chromium and Playwright)
//
// A small server serves web/ and two fixtures:
//   /fixture/controller/status   what the controller's GET /status answers
//   /fixture/ledger/status.json  the campaign's status.json
// The page is opened with ?controller=...&status=... pointing at them. The test checks the course (one rider per live
// run, placed by stage), the live timing rows (stages, parts, clocks, estimates), "Your fork" for every fork state, the campaign map, the leaderboard, a controller that
// does not answer, and a phone-sized window. It prints "E2E PASS" (exit 0) or "E2E FAIL: <step>: <reason>" (exit 1).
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
const CONTROLLER = {
  campaign: 'TEST',
  info: { id: 'TEST', N: 36, P: 0, M: 256, wu_size: 2, targets: [{ name: '5_2', L: 36 }, { name: '6_1', L: 40 }] },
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
const LEDGER = { campaign: 'TEST', generated: NOW, n_wus: 10, accepted: 3, need0: [0, 1, 2, 3, 6], need1: [[4, 'dave']], disputed: [5],
  credit: { alice: 2, bob: 1 } };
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

async function openPage(browser, base, controllerPath, viewport) {
  const context = await browser.newContext({ viewport: viewport || { width: 1280, height: 900 } });
  // Avatars come from github.com; the test answers them itself, so that it needs no network.
  await context.route('https://github.com/**', r => r.fulfill({ status: 200, contentType: 'image/svg+xml', body: SVG }));
  const page = await context.newPage();
  const errors = [];
  const requests = [];
  page.on('pageerror', e => errors.push(`pageerror: ${e.message}`));
  page.on('console', m => { if (m.type() === 'error' && !/Failed to load resource/.test(m.text())) errors.push(`console: ${m.text()}`); });
  page.on('request', r => requests.push(r.url()));
  const q = new URLSearchParams({ controller: `${base}${controllerPath}`, status: `${base}/fixture/ledger/status.json` });
  await page.goto(`${base}/index.html?${q}`);
  await page.waitForFunction(() => window.__board && window.__board.polled >= 1, null, { timeout: 15000 })
    .catch(e => { throw new Error(`${e.message.split('\n')[0]} ${errors.join('; ')}`); });
  return { context, page, errors, requests };
}

async function main() {
  const server = await serve({ '/fixture/controller/status': CONTROLLER, '/fixture/ledger/status.json': LEDGER, '/down/status': 'down' });
  const base = `http://127.0.0.1:${server.address().port}`;
  const browser = await chromium.launch({ args: ['--use-gl=swiftshader', '--enable-unsafe-swiftshader', '--ignore-gpu-blocklist'] });
  let step = 'start';
  try {
    // ---- the page with a working controller ----
    step = 'course';
    {
      const { context, page, errors, requests } = await openPage(browser, base, '/fixture/controller');
      assert.equal(await page.textContent('#t-forks'), '2', 'forks working');
      assert.equal(await page.textContent('#t-parts'), '2', 'parts running');
      assert.equal(await page.textContent('#h-done'), '3', 'work units done');
      assert.equal(await page.textContent('#t-nodes'), '1.2 million', 'search nodes of the runs shown');
      assert.match(await page.textContent('#status-text'), /2 forks computing now/);
      assert.match(await page.textContent('#h-of'), /of 10/);
      await page.waitForFunction(() => window.__board.riders === 2, null, { timeout: 5000 });   // one rider per live run
      assert.equal(await page.locator('#riders .rider').count(), 2, 'one rider per live run on the course');
      const xs = await page.locator('#riders .rider').evaluateAll(rs => rs.map(r => [r.dataset.assignment[0], Number(r.style.getPropertyValue('--x'))]));
      const xa = xs.find(r => r[0] === 'a')[1], xb = xs.find(r => r[0] === 'b')[1];
      assert.ok(xa > 0.5 && xa < 0.75, `alice is inside Compute (${xa})`);
      assert.ok(xb >= 0 && xb < 0.25, `bob is between Sent and Setup (${xb})`);
      step = 'live cards';
      const cards = page.locator('#board .run');
      assert.equal(await cards.count(), 2, 'one row per live run');
      const alice = page.locator('#board .run[data-assignment="' + 'a'.repeat(32) + '"]');
      assert.equal(await alice.locator('.tile').count(), 4);
      assert.equal(await alice.locator('.tile[data-state="running"]').count(), 2);
      assert.equal(await alice.locator('.pipe li[data-state="now"]').getAttribute('data-stage'), 'compute', 'alice is computing');
      assert.equal(await page.locator('#board .run[data-assignment="' + 'b'.repeat(32) + '"] .pipe li[data-state="now"]').getAttribute('data-stage'), 'sent');
      assert.match(await alice.textContent('.tackling'), /Work units 0\u20131 · parts 0\u20133 of 256 · closed paths of 36 steps/);
      assert.equal(await alice.locator('a[href="https://github.com/alice/-K-NOT_THEORY/actions/runs/4242"]').count(), 1, 'link to the run');
      assert.match(await alice.textContent('.c-facts'), /1 of 4 parts done · 2 running · 1.2 million search nodes so far · a part takes about 1:00/);
      // a running part has an estimated progress: 30 s of a typical 60 s
      const p = Number(await alice.locator('.tile[data-r="1"]').evaluate(e => e.style.getPropertyValue('--p')));
      assert.ok(p > 0.4 && p < 0.7, `estimated progress ${p}`);
      // the clock moves without a new poll
      const c1 = await alice.locator('.c-clock').textContent();
      await page.waitForTimeout(1100);
      assert.notEqual(await alice.locator('.c-clock').textContent(), c1, 'the clock ticks');
      assert.equal(await page.locator('#recent .r-row').count(), 1, 'one finished run');
      assert.equal(await page.locator('#events li').count(), 2);
      assert.match(await page.textContent('#part-explain'), /every closed path of 36 steps.*256 parts.*5_2 \(36\), 6_1 \(40\)/s);

      step = 'join links';
      assert.equal(await page.getAttribute('#link-fork', 'href'), 'https://github.com/chai314/-K-NOT_THEORY/fork');
      assert.match(await page.getAttribute('#link-install', 'href'), /^https:\/\/github\.com\/apps\/pandmonium-runner\/installations\/new$/);
      assert.equal(await page.getAttribute('#link-actions', 'aria-disabled'), 'true', 'the Actions link waits for a name');
      await page.fill('#gh-user', 'octocat');
      assert.equal(await page.getAttribute('#link-actions', 'href'), 'https://github.com/octocat/-K-NOT_THEORY/actions');
      await page.fill('#gh-user', 'bad name!');
      assert.equal(await page.getAttribute('#link-actions', 'href'), null, 'a bad name gives no link');

      step = 'your fork';
      const mine = async u => { await page.fill('#gh-user', u); return page.textContent('#my-fork'); };
      const a = await mine('alice');
      assert.match(a, /Recorded so far: 2 work units/);
      assert.equal(await page.locator('#my-fork .mine-run .tiles.big .tile').count(), 4, 'your own run, with labelled parts');
      assert.equal(await page.locator('#board .run.mine').count(), 1, 'your row is marked in the timing');
      assert.equal(await page.locator('#riders .rider.me').count(), 1, 'and your rider on the course');
      assert.equal(await page.locator('#board .run').first().getAttribute('data-assignment'), 'a'.repeat(32), 'and comes first');
      assert.match(await page.getAttribute('#my-fork img[alt^="PanDMONium badge"]', 'src'), /\/badge\/alice\.svg$/);
      assert.match(await mine('Alice'), /Recorded so far: 2 work units/, 'names match without case');
      assert.match(await mine('dave'), /Actions are off/);
      assert.match(await mine('erin'), /Update branch/);
      assert.match(await mine('fay'), /commits of its own.*Discard commits/s);
      assert.match(await mine('gus'), /Paused by you/);
      assert.match(await mine('zed'), /Not joined yet/);
      await mine('alice');
      await page.locator('#you').screenshot({ path: process.env.E2E_SHOT_YOU || '/dev/null' }).catch(() => {});
      assert.match(await mine(''), /Type your GitHub username/);
      assert.match(await page.textContent('#campaign-name'), /2 done in the last day; at that pace the rest takes about 4 days/);

      step = 'campaign';
      assert.equal(await page.locator('#wu-grid .c').count(), 10);
      assert.equal(await page.locator('#wu-grid .c.going').count(), 3, 'work units 0, 1 and 2 are running');
      assert.equal(await page.locator('#wu-grid .c.disp').count(), 1, 'work unit 5 is disputed');
      assert.equal(await page.locator('#wu-grid .c.done').count(), 3, 'work units 7, 8 and 9 are accepted');
      assert.equal(await page.locator('#credit li').count(), 2);
      assert.match(await page.textContent('#credit li'), /^1alice2 work units$/);

      step = 'no old flow';
      assert.ok(!requests.some(u => /\.wasm|engine\//.test(u)), 'the page asked for an engine file');
      assert.equal(await page.evaluate(() => typeof WebAssembly === 'object' && document.querySelector('[id*="wasm"], [id*="engine"]')), null);
      const polls = requests.filter(u => /\/fixture\/controller\/status/.test(u)).length;
      assert.ok(polls <= 2, `the page polled /status ${polls} times in a few seconds`);
      assert.deepEqual(errors, []);
      await page.screenshot({ path: process.env.E2E_SHOT || '/dev/null', fullPage: true }).catch(() => {});
      await context.close();
    }

    // ---- the controller does not answer ----
    step = 'controller down';
    {
      const { context, page, errors } = await openPage(browser, base, '/down');
      assert.match(await page.textContent('#board-msg'), /not reachable/);
      assert.match(await page.textContent('#status-text'), /not reachable/);
      assert.equal(await page.locator('#wu-grid .c').count(), 10, 'the campaign grid still shows');
      assert.deepEqual(errors, []);
      await context.close();
    }

    // ---- a phone ----
    step = 'phone';
    {
      const { context, page, errors } = await openPage(browser, base, '/fixture/controller', { width: 390, height: 800 });
      await page.fill('#gh-user', 'alice');
      await page.screenshot({ path: process.env.E2E_SHOT_PHONE || '/dev/null', fullPage: true }).catch(() => {});
      const overflow = await page.evaluate(() => document.documentElement.scrollWidth - document.documentElement.clientWidth);
      assert.ok(overflow <= 0, `the page scrolls sideways by ${overflow}px`);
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
