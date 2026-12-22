// The live page: reads the controller's /status and the campaign's status.json, and draws what every fork is
// computing.  Plain DOM, no libraries.  Display only: nothing here decides what is true.
//
// Cost: one GET /status every 15 seconds (the controller keeps its answer 15 seconds, so many visitors cost one
// database read), and status.json every 3 minutes, both only while the tab is visible.  Clocks and estimates
// move between polls on their own, from the times in the last answer; nothing else is fetched.
// Test hook: window.__board (what was drawn last).
import { readConfig, links } from './config.js';

const $ = id => document.getElementById(id);
const POLL_MS = 15 * 1000;
const LEDGER_POLL_MS = 3 * 60 * 1000;
const LIVE = ['dispatched', 'running', 'collecting'];
// One team colour per fork (the same on the course, in the timing rows, the search map and the classification).
// Yellow is the course's own colour, so no team has it.
const COLORS = ['#e4572e', '#2e86de', '#b0399b', '#2fa66a', '#7a5cff', '#0fa3b1', '#a0673c', '#ff6fa3', '#7a8b1e', '#5c6bc0'];
const STAGES = [
  ['sent', 'Sent', 'The controller asked GitHub to start the run. It waits for a free runner.'],
  ['build', 'Setup', 'The run reads the campaign and gets check42, the search program.'],
  ['compute', 'Compute', 'The parts run, several side by side on each runner.'],
  ['check', 'Check', 'Our repository verifies GitHub’s signature and records the parts.'],
  ['done', 'Saved', 'The work units are in the public ledger.'],
];

// What the card says under the fork's name, stage by stage.
const DOING = ['Waiting for a runner', 'Setting up', 'Computing', 'Checking the signature', 'Recorded'];

const config = readConfig(window.location);
const reduced = window.matchMedia?.('(prefers-reduced-motion: reduce)').matches;

function hash(s) {
  let h = 2166136261;
  for (const ch of s) h = Math.imul(h ^ ch.charCodeAt(0), 16777619);
  return h >>> 0;
}
export const forkColor = owner => COLORS[hash(String(owner).toLowerCase()) % COLORS.length];

function el(tag, attrs = {}, ...kids) {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (v === undefined || v === null || v === false) continue;
    if (k === 'class') e.className = v;
    else if (k === 'style') e.style.cssText = v;
    else e.setAttribute(k, v === true ? '' : v);
  }
  for (const k of kids) if (k !== null && k !== undefined && k !== false) e.append(k);
  return e;
}
const link = (href, text, cls) => el('a', { href, target: '_blank', rel: 'noopener', class: cls }, text);
const pl = (n, w, ws = w + 's') => `${n} ${n === 1 ? w : ws}`;
const big = n => (n >= 1e9 ? (n / 1e9).toFixed(1) + ' billion' : n >= 1e6 ? (n / 1e6).toFixed(1) + ' million' : n.toLocaleString('en'));
const secsSince = iso => Math.max(0, (Date.now() - Date.parse(iso)) / 1000);
function ago(iso) {
  const s = secsSince(iso);
  if (!Number.isFinite(s)) return '';
  if (s < 45) return 'just now';
  if (s < 5400) return `${Math.round(s / 60)} min ago`;
  if (s < 2 * 86400) return `${Math.round(s / 3600)} h ago`;
  return `${Math.round(s / 86400)} days ago`;
}
function clock(sec) {
  const s = Math.max(0, Math.floor(sec));
  const h = Math.floor(s / 3600), m = Math.floor(s / 60) % 60, r = s % 60;
  return h ? `${h}:${String(m).padStart(2, '0')}:${String(r).padStart(2, '0')}` : `${m}:${String(r).padStart(2, '0')}`;
}
const ranges = ns => {
  const out = [];
  for (const n of [...ns].sort((a, b) => a - b)) {
    const last = out[out.length - 1];
    if (last && n === last[1] + 1) last[1] = n; else out.push([n, n]);
  }
  return out.map(([a, b]) => (a === b ? `${a}` : `${a}–${b}`)).join(', ');
};

let control = null;          // the controller's last /status answer, or null
let ledger = null;           // the campaign's last status.json, or null
let firstPoll = true;
const seenDone = new Set();  // "assignment:R" of parts that were done at the last poll
const fresh = new Set();     // the same keys, for parts that turned done at the last poll (they flash once)

/** The typical time of a part: the median of the finished parts in the answer (null below 3). */
function typicalSeconds() {
  const xs = [];
  for (const a of control?.assignments || []) for (const p of Object.values(a.parts || {})) if (p.state === 'done' && p.seconds > 0) xs.push(p.seconds);
  if (xs.length < 3) return null;
  xs.sort((a, b) => a - b);
  return xs[xs.length >> 1];
}
/** How far a running part probably is, in [0, 0.97]: its time so far over the typical time. An estimate. */
function guess(p, typical) {
  if (!p.since || !typical) return null;
  return Math.min(0.97, secsSince(p.since) / typical);
}

// ---- the race situation: one rider per run on the five-stage course --------------------------------------
const RECENT_MS = 30 * 60 * 1000;     // finished runs stay at the line, faded, for half an hour
const flashing = new Set();           // assignments whose part finished at the last poll

/** Where a run is on the course, in [0, 1]: gates at 0, 1/4, 1/2, 3/4 and 1.  Inside Compute the place is
    the parts done plus the estimates of the running ones, over all parts; elsewhere it is mid-stage. */
function placeOf(a, typical) {
  const s = stageOf(a);
  if (s < 0 || s === 4) return 1;
  let f = 0.5;
  if (s === 0) f = Math.min(0.85, secsSince(a.created) / 600);
  if (s === 2) {
    const ps = Object.values(a.parts || {});
    const got = ps.reduce((x, p) => x + (p.state === 'done' ? 1 : p.state === 'running' ? (guess(p, typical) ?? 0.3) : 0), 0);
    f = Math.min(0.97, got / Math.max(1, ps.length));
  }
  return (s + f) / 4;
}

function drawCourse() {
  const box = $('riders');
  const typical = typicalSeconds();
  const now = Date.now();
  const runs = (control?.assignments || []).filter(a => LIVE.includes(a.state) ||
    (a.state === 'done' && now - Date.parse(a.finished || a.created) < RECENT_MS));
  const placed = runs.map(a => ({ a, x: placeOf(a, typical), live: LIVE.includes(a.state) })).sort((p, q) => p.x - q.x);
  // Lanes: a rider goes up a lane when the one before it on the same lane is too close.
  const lastX = [];
  for (const p of placed) {
    let lane = 0;
    while (lane < 3 && lastX[lane] !== undefined && p.x - lastX[lane] < 0.07) lane++;
    lastX[lane] = p.x;
    p.lane = lane;
  }
  const keep = new Set();
  for (const p of placed) {
    const { a } = p;
    keep.add(a.id);
    let r = box.querySelector(`[data-assignment="${a.id}"]`);
    if (!r) {
      r = el('a', { class: 'rider', 'data-assignment': a.id, href: '#live' },
        el('span', { class: 'disc', style: `background-image:url("https://github.com/${encodeURIComponent(a.owner)}.png?size=64")` }),
        el('span', { class: 'tag' }, a.owner));
      r.style.setProperty('--x', p.x.toFixed(4));   // a new rider appears in place, then moves
      box.append(r);
    }
    r.style.setProperty('--x', p.x.toFixed(4));
    r.style.setProperty('--lane', p.lane);
    r.style.setProperty('--team', forkColor(a.owner));
    r.classList.toggle('ended', !p.live);
    r.classList.toggle('me', isMine(a));
    const s = stageOf(a);
    r.title = `${a.owner}: ${s >= 0 ? DOING[s] : a.state}, ${pl(a.wus.length, 'work unit')}`;
    r.setAttribute('aria-label', r.title);
    if (flashing.has(a.id) && !reduced) { r.classList.remove('flash'); void r.offsetWidth; r.classList.add('flash'); }
  }
  for (const r of [...box.children]) if (!keep.has(r.dataset.assignment)) r.remove();
  flashing.clear();
  const live = placed.filter(p => p.live).length;
  const empty = $('course-empty');
  empty.hidden = placed.length > 0;
  empty.textContent = control ? (control.totals?.active_forks ? 'No run on course right now. Work is handed out every few minutes.' : 'No fork has joined yet.') : 'The controller is not reachable right now.';
  const lead = placed.filter(p => p.live).reduce((m, p) => Math.max(m, p.x), 0);
  $('road-done').style.width = `${(lead * 100).toFixed(2)}%`;
  window.__board = Object.assign(window.__board || {}, { riders: live, lights: live });
}

// ---- the steps and the username -----------------------------------------------------------------------------
const userInput = $('gh-user');
const user = () => userInput.value.trim();
const validUser = u => /^[A-Za-z0-9-]{1,39}$/.test(u);
function drawSteps() {
  const l = links(config, user());
  $('link-fork').href = l.fork;
  $('link-install').href = l.install;
  const a = $('link-actions');
  if (l.actions) { a.href = l.actions; a.removeAttribute('aria-disabled'); a.classList.remove('disabled'); }
  else { a.removeAttribute('href'); a.setAttribute('aria-disabled', 'true'); a.classList.add('disabled'); }
}
userInput.addEventListener('input', () => {
  drawSteps(); drawMine(); drawBoard(); drawCourse();
  try { localStorage.setItem('pandmonium-user', user()); } catch { /* private window */ }
});
try { userInput.value = localStorage.getItem('pandmonium-user') || ''; } catch { /* private window */ }
drawSteps();

// ---- one assignment: its stage, its parts, its clocks -------------------------------------------------------
function stageOf(a) {
  if (a.state === 'done') return 4;
  if (a.state === 'collecting') return 3;
  if (a.state === 'dispatched') return 0;
  const ps = Object.values(a.parts || {});
  if (a.state === 'running' && ps.some(p => p.state !== 'pending')) return 2;
  if (a.state === 'running') return 1;
  return -1;                                                     // failed, expired
}
const isMine = a => validUser(user()) && a.owner.toLowerCase() === user().toLowerCase();

function pipeline(a) {
  const s = stageOf(a);
  const ol = el('ol', { class: 'pipe' + (s < 0 ? ' broken' : ''), 'aria-label': 'Stages of this run' });
  STAGES.forEach(([key, name, what], i) => {
    const state = s < 0 ? 'off' : i < s ? 'past' : i === s ? (i === 4 ? 'past' : 'now') : 'next';
    ol.append(el('li', { 'data-stage': key, 'data-state': state, title: `${name}: ${what}` }, el('span', {}, `${name}: ${state}`)));
  });
  return el('div', { class: 'stage' }, ol, el('span', { class: 'stage-name' }, s >= 0 ? STAGES[s][1] : a.state));
}

function partTiles(a, typical, wide) {
  const box = el('div', { class: wide ? 'tiles big' : 'tiles' });
  const parts = Object.entries(a.parts || {}).sort((x, y) => x[0] - y[0]);
  for (const [R, p] of parts) {
    const key = `${a.id}:${R}`;
    const g = p.state === 'running' ? guess(p, typical) : null;
    const tip = `part ${R}: ${p.state}` + (p.seconds != null ? `, ${clock(p.seconds)}` : '') + (p.nodes != null ? `, ${p.nodes.toLocaleString('en')} search nodes` : '') +
      (p.state === 'running' && g != null ? ' (the fill is an estimate)' : '');
    const t = el('div', { class: `tile t-${p.state}${fresh.has(key) ? ' pop' : ''}`, 'data-r': R, 'data-state': p.state, title: tip,
      style: g != null ? `--p:${g.toFixed(3)}` : undefined, 'data-since': p.state === 'running' ? p.since : undefined });
    if (wide) {
      t.append(el('b', {}, `R ${R}`));
      if (p.state === 'running') t.append(el('span', { class: 'tclock', 'data-since': p.since || '' }, p.since ? clock(secsSince(p.since)) : '…'));
      else if (p.state === 'done') t.append(el('span', {}, p.seconds != null ? clock(p.seconds) : 'done'));
      else if (p.state === 'failed') t.append(el('span', {}, 'failed'));
      else t.append(el('span', {}, 'waiting'));
    }
    box.append(t);
  }
  return box;
}

function tackling(a) {
  const i = control?.info;
  const parts = Object.keys(a.parts || {}).map(Number);
  const what = [el('span', {}, `${a.wus.length > 1 ? 'Work units' : 'Work unit'} `, el('b', {}, ranges(a.wus)))];
  if (parts.length) what.push(el('span', {}, 'parts ', el('b', {}, ranges(parts)), i?.M ? ` of ${i.M}` : ''));
  if (i?.N && (!a.campaign || a.campaign === i.id)) what.push(el('span', {}, `closed paths of ${i.N} steps`));
  if (a.campaign && a.campaign !== i?.id) what.push(el('span', {}, `campaign ${a.campaign}`));
  return el('p', { class: 'tackling' }, ...what.flatMap((w, k) => (k ? [' · ', w] : [w])));
}

function facts(a, typical) {
  const ps = Object.values(a.parts || {});
  const done = ps.filter(p => p.state === 'done').length;
  const running = ps.filter(p => p.state === 'running').length;
  const nodes = ps.reduce((s, p) => s + (p.nodes || 0), 0);
  return el('p', { class: 'c-facts' },
    `${done} of ${pl(ps.length, 'part')} done`, running ? ` · ${running} running` : '',
    nodes ? ` · ${big(nodes)} search nodes so far` : '',
    typical && running ? ` · a part takes about ${clock(typical)}` : '');
}
const runUrl = a => `https://github.com/${a.repo || a.owner + '/' + config.repo.split('/')[1]}/actions/runs/${a.run_id}`;
const avatar = owner => el('img', { class: 'avatar', src: `https://github.com/${encodeURIComponent(owner)}.png?size=64`, alt: '', width: 32, height: 32, loading: 'lazy', referrerpolicy: 'no-referrer' });

/** One row of the live timing. */
function row(a, typical, pos) {
  const s = stageOf(a);
  const mine = isMine(a);
  return el('li', { class: 'run' + (mine ? ' mine' : ''), style: `--fork:${forkColor(a.owner)}`, 'data-assignment': a.id, 'data-state': a.state },
    el('span', { class: 'pos' }, String(pos)),
    el('div', { class: 'who' }, avatar(a.owner),
      el('div', { class: 'who-text' }, el('b', {}, a.owner, mine ? el('span', { class: 'you-mark' }, 'YOU') : ''), el('span', {}, s >= 0 ? DOING[s] : a.state))),
    pipeline(a),
    el('div', { class: 'mid' }, tackling(a), partTiles(a, typical, false), facts(a, typical)),
    el('div', { class: 'time' },
      el('span', { class: 'c-clock', 'data-since': a.created, title: 'time since the controller sent this work' }, clock(secsSince(a.created))),
      a.run_id ? link(runUrl(a), 'Run on GitHub', 'c-run') : el('span', { class: 'c-run muted' }, 'not started')));
}

/** The volunteer's own live run, larger, with a clock on every part. */
function mineRun(a, typical) {
  return el('div', { class: 'mine-run', 'data-assignment': a.id, style: `--fork:${forkColor(a.owner)}` },
    el('div', { class: 'top' }, el('b', {}, stageOf(a) >= 0 ? DOING[stageOf(a)] : a.state),
      el('span', { class: 'c-clock', 'data-since': a.created }, clock(secsSince(a.created)))),
    pipeline(a), tackling(a), partTiles(a, typical, true), facts(a, typical),
    a.run_id ? link(runUrl(a), 'Watch the run on GitHub') : el('span', { class: 'muted' }, 'The run link appears when GitHub starts the run.'));
}

// ---- your fork ----------------------------------------------------------------------------------------------
// After installing the App, GitHub sends the volunteer back here with ?installed=1 (the App's Setup URL).
const justInstalled = new URL(window.location.href).searchParams.has('installed');
function drawMine() {
  const box = $('my-fork');
  const u = user();
  box.replaceChildren();
  if (justInstalled) box.append(el('p', { class: 'mine-thanks' }, 'Thank you for installing PanDMONium. ' + (validUser(u) ? 'Your fork joins within a minute.' : 'Type your GitHub username to watch your fork join.')));
  if (!validUser(u)) {
    box.append(el('p', { class: 'muted' }, 'Type your GitHub username to follow your fork: what it is computing, how far it is, and what it has done. ',
      'Not a volunteer yet? ', el('a', { href: '#join' }, 'Join in three steps'), '.'));
    return;
  }
  const say = (tone, label, ...kids) => box.append(el('p', { class: 'state-line', 'data-tone': tone }, el('b', {}, label), ...kids));
  if (!control) { box.append(el('p', {}, 'The controller is not reachable right now, so the state of your fork is unknown.')); return; }
  const lc = u.toLowerCase();
  const f = (control.forks || []).find(x => x.owner.toLowerCase() === lc);
  const credit = ledger?.credit ? Object.entries(ledger.credit).find(([k]) => k.toLowerCase() === lc)?.[1] : null;
  const repoName = config.repo.split('/')[1];
  const forkUrl = `https://github.com/${f?.repo || u + '/' + repoName}`;
  const typical = typicalSeconds();
  const live = (control.assignments || []).find(x => x.owner.toLowerCase() === lc && LIVE.includes(x.state));
  if (!f) {
    say('', 'Not joined yet', justInstalled
      ? 'Your fork appears here within a minute of installing the App on it. If it does not, check that the fork is public and that you picked it when installing.'
      : el('span', {}, 'Do the ', el('a', { href: '#join' }, 'three steps'), '; your fork appears here within a minute of the last one.'));
  } else if (f.need === 'actions') {
    say('wait', 'Your move', 'Actions are off in your fork. ', link(links(config, u).actions, 'Open its Actions page'), ' and press the green button. It gets work at the next hand-out.');
  } else if (f.need === 'sync') {
    say('wait', 'Your move', 'Your fork is older than the workflow we trust. ', link(forkUrl, 'Open your fork'), ', press "Sync fork", then "Update branch".');
  } else if (f.need === 'own') {
    say('wait', 'Your move', 'Your fork has commits of its own on its main branch, so its workflow cannot be trusted. ', link(forkUrl, 'Open your fork'), ', press "Sync fork", then "Discard commits".');
  } else if (f.need === 'resume' || f.state === 'owner_paused') {
    say('', 'Paused by you', 'The vol-run workflow is disabled in your fork. ', link(`${forkUrl}/actions/workflows/vol-run.yml`, 'Enable it'), ' to get work again.');
  } else if (f.state === 'suspended') {
    say('bad', 'Suspended', 'A result from your fork was refused, so it gets no work for now. ', link(`https://github.com/${config.repo}/issues`, 'Open an issue'), ' and we will look at it with you.');
  } else if (f.state === 'paused') {
    say('', 'Resting', 'The last hand-out to your fork failed. The controller tries again within six hours.');
  } else if (live) {
    say('ok', 'On course', 'Your fork is computing now.');
  } else {
    const every = control.totals?.every_min || 5;
    say('ok', 'Ready', control.totals?.paused ? 'The hand-out is paused by the maintainers for now.' : `Your fork gets work at the next hand-out (every ${every} minutes) while work units are open.`);
  }
  if (live) box.append(mineRun(live, typical));
  const last = (control.assignments || []).find(x => x.owner.toLowerCase() === lc && !LIVE.includes(x.state));
  if (last && !live) box.append(el('p', { class: 'muted' }, `Last run: ${last.state === 'done' ? 'recorded' : last.state}, ${ago(last.finished || last.created)}, ${pl(last.wus.length, 'work unit')}.`));
  if (f) {
    const badge = `${config.controllerUrl}/badge/${encodeURIComponent(f.owner)}.svg`;
    const md = `[![PanDMONium](${badge})](https://github.com/${config.repo})`;
    const copy = el('button', { class: 'btn btn-sm', type: 'button' }, 'Copy badge Markdown');
    copy.onclick = async () => { try { await navigator.clipboard.writeText(md); copy.textContent = 'Copied'; } catch { copy.textContent = 'Select the text to copy'; } };
    box.append(el('div', { class: 'mine-foot' },
      el('span', {}, credit ? `Recorded so far: ${pl(credit, 'work unit')}. Thank you.` : 'Nothing recorded yet.'),
      el('img', { src: badge, alt: `PanDMONium badge of ${f.owner}`, height: 20, loading: 'lazy' }), copy,
      f.state === 'active' ? link(`${forkUrl}/actions/workflows/vol-run.yml`, 'Pause my fork') : ''));
  }
}

// ---- live timing --------------------------------------------------------------------------------------------
function drawBoard() {
  const box = $('board');
  const recent = $('recent');
  const status = $('status-line');
  if (!control) {
    box.replaceChildren(el('li', { class: 'note', id: 'board-msg' }, 'The controller is not reachable right now. The state of the whole search below is still current.'));
    $('live-note').textContent = '';
    $('status-text').textContent = 'Controller not reachable';
    status.dataset.live = 'err';
    for (const id of ['t-forks', 't-parts', 't-nodes']) $(id).textContent = '–';
    return;
  }
  const typical = typicalSeconds();
  // Order: your run first, then by place on the course (the leader first), then by start.
  const live = control.assignments.filter(a => LIVE.includes(a.state))
    .map(a => ({ a, x: placeOf(a, typical) }))
    .sort((p, q) => Number(isMine(q.a)) - Number(isMine(p.a)) || q.x - p.x || Date.parse(p.a.created) - Date.parse(q.a.created))
    .map(p => p.a);
  box.replaceChildren();
  if (!live.length) {
    box.append(el('li', { class: 'note', id: 'board-msg' },
      control.totals.active_forks ? `No fork is computing at this moment. Work is handed out every ${control.totals.every_min || 5} minutes.` : 'No fork has joined yet. Be the first: follow the three steps below.'));
  }
  live.forEach((a, k) => box.append(row(a, typical, k + 1)));
  const ended = control.assignments.filter(a => !LIVE.includes(a.state)).slice(0, 12);
  recent.replaceChildren(...ended.map(a => el('li', { class: 'r-row', style: `--fork:${forkColor(a.owner)}`, 'data-state': a.state },
    el('span', {}, el('b', {}, a.owner), ` · ${pl(a.wus.length, 'work unit')} (${ranges(a.wus)})`),
    el('span', { class: `r-state s-${a.state}` }, a.state === 'done' ? 'recorded' : a.state),
    el('span', { class: 'muted' }, ago(a.finished || a.created)))));
  if (!ended.length) recent.append(el('li', { class: 'note' }, 'Nothing has finished yet.'));
  const t = control.totals;
  $('live-note').textContent = t.paused ? 'The hand-out is paused by the maintainers' : `Hand-out every ${t.every_min || 5} min · refreshes every 15 s`;
  $('t-forks').textContent = t.active_forks;
  $('t-parts').textContent = t.parts_running;
  const nodes = control.assignments.reduce((s, a) => s + Object.values(a.parts || {}).reduce((x, p) => x + (p.nodes || 0), 0), 0);
  $('t-nodes').textContent = nodes ? big(nodes) : '0';
  $('status-text').textContent = live.length ? `${pl(live.length, 'fork')} computing now` : 'Waiting for the next hand-out';
  status.dataset.live = live.length ? '1' : '0';
}

function drawEvents() {
  const ev = $('events');
  if (!control) { ev.replaceChildren(el('li', { class: 'note' }, 'No events while the controller is not reachable.')); return; }
  ev.replaceChildren(...control.events.slice(0, 12).map(e => el('li', { 'data-kind': e.kind },
    el('span', { class: 'ev-t', 'data-t': e.t }, ago(e.t)), el('span', { class: 'ev-d' }, e.detail))));
  if (!control.events.length) ev.append(el('li', { class: 'note' }, 'Nothing yet.'));
}

function drawExplain() {
  const box = $('part-explain');
  const i = control?.info;
  if (!i) { box.replaceChildren(el('p', {}, 'The campaign details load with the live status.')); return; }
  const knots = (i.targets || []).map(t => `${t.name} (${t.L})`);
  box.replaceChildren(
    el('p', {}, `The current campaign, ${i.id}, checks every closed path of ${i.N} steps on the cubic lattice. The search grows the paths step by step, as a tree, and the tree is cut into ${i.M} parts. One part is a set of branches of that tree. A work unit is ${pl(i.wu_size, 'part')} in a row.`),
    el('p', {}, knots.length
      ? `Every path in a part is tested against the knots whose best known length is more than ${i.N}: ${knots.join(', ')}. If no path of ${i.N} steps ties one of them, that knot needs more than ${i.N} steps.`
      : `The campaign tests no knot at this length.`),
    el('p', {}, 'Parts are not equal: some branches die after a few steps, others grow very large. That is why one part takes seconds and another an hour.'),
    el('p', {}, 'A part prints the paths that survive the tests and a count of search nodes. Each result is signed by GitHub, so it counts as if we had run it ourselves.'),
    i.P ? el('p', { class: 'muted' }, 'This campaign uses the plane test, proved in the paper.') : '');
}

// ---- the whole search ---------------------------------------------------------------------------------------
function drawCampaign() {
  const s = ledger;
  if (!s) { $('campaign-name').textContent = 'The campaign status could not be loaded.'; return; }
  const n = s.n_wus || 0;
  const disputed = new Set(s.disputed || []);
  const running = new Map();
  for (const a of control?.assignments || []) if (LIVE.includes(a.state)) for (const w of a.wus) running.set(w, a.owner);
  const open = new Set([...(s.need0 || []), ...(s.need1 || []).map(x => x[0])]);
  const eta = control?.totals?.eta_hours;
  $('campaign-name').textContent = `Campaign ${s.campaign}: ${s.accepted} of ${pl(n, 'work unit')} recorded.` +
    (control?.totals?.wus_per_day ? ` ${control.totals.wus_per_day} done in the last day; at that pace the rest takes about ${eta < 48 ? pl(Math.round(eta), 'hour') : pl(Math.round(eta / 24), 'day')}.` : '');
  // range_quorum campaigns: a task counts only after two accounts agree
  if (s.range_quorum === 2) {
    $('campaign-name').textContent += ` ${(s.confirmed_tasks || 0).toLocaleString('en')} tasks confirmed by two accounts, ` +
      `${(s.pending_tasks || 0).toLocaleString('en')} waiting for a second run, ${pl(s.conflict_count || 0, 'conflict')}.`;
  }
  $('strip-done').style.width = `${(100 * (s.accepted || 0)) / Math.max(1, n)}%`;
  const grid = $('wu-grid');
  grid.replaceChildren();
  for (let w = 0; w < n; w++) {
    let cls = 'c', style;
    if (running.has(w)) { cls += ' going'; style = `--fork:${forkColor(running.get(w))}`; }
    else if (disputed.has(w)) cls += ' disp';
    else if (!open.has(w)) cls += ' done';
    grid.append(el('div', { class: cls, style, title: `work unit ${w}` + (running.has(w) ? `: ${running.get(w)} is computing it` : '') }));
  }
  $('generated').textContent = s.generated ? `Ledger of ${new Date(s.generated).toLocaleString()}` : '';
  $('h-done').textContent = s.accepted ?? '0';
  $('h-of').textContent = n ? `of ${n.toLocaleString('en')}` : '';
  const total = Object.values(s.credit || {}).reduce((x, k) => x + k, 0);
  const top = Object.entries(s.credit || {}).sort((a, b) => b[1] - a[1] || (a[0] < b[0] ? -1 : 1)).slice(0, 30);
  $('credit').replaceChildren(...top.map(([who, k], idx) => el('li', { style: `--fork:${forkColor(who)}` },
    el('span', { class: 'rank' }, String(idx + 1)), el('span', { class: 'team', 'aria-hidden': 'true' }), el('b', {}, who),
    el('span', { class: 'wu', title: `${Math.round((100 * k) / Math.max(1, total))} percent of the recorded work units` }, pl(k, 'work unit')))));
  if (!top.length) $('credit').append(el('li', { class: 'note' }, 'No work unit is recorded yet.'));
}

// ---- the clocks: once a second, from the times of the last answer ------------------------------------------
function tick() {
  for (const e of document.querySelectorAll('.c-clock[data-since], .tclock[data-since]')) {
    const since = e.getAttribute('data-since');
    if (since) e.textContent = clock(secsSince(since));
  }
  const typical = typicalSeconds();
  if (typical) {
    for (const t of document.querySelectorAll('.tile.t-running[data-since]')) {
      t.style.setProperty('--p', Math.min(0.97, secsSince(t.getAttribute('data-since')) / typical).toFixed(3));
    }
  }
  for (const e of document.querySelectorAll('.ev-t[data-t]')) e.textContent = ago(e.getAttribute('data-t'));
  drawCourse();
}
setInterval(tick, 1000);

// ---- polling ------------------------------------------------------------------------------------------------
async function getJson(url) {
  const r = await fetch(url, { cache: 'no-cache' });
  if (!r.ok) throw new Error(`${url}: ${r.status}`);
  return r.json();
}
let lastLedgerCampaign = null;
function activeStatusUrl() {
  const id = control?.campaign || control?.info?.id || '';
  if (/^[A-Za-z0-9-]{1,40}$/.test(id) && /\/ledger\/[^/]+\/status\.json$/.test(config.statusUrl)) {
    return config.statusUrl.replace(/\/ledger\/[^/]+\/status\.json$/, `/ledger/${encodeURIComponent(id)}/status.json`);
  }
  return config.statusUrl;
}
async function pollControl() {
  let campChanged = false;
  try {
    const next = await getJson(`${config.controllerUrl}/status`);
    fresh.clear();
    // A part that turned done since the last poll: its time check flashes once, and its rider too.
    for (const a of next.assignments) {
      for (const [R, p] of Object.entries(a.parts || {})) {
        const key = `${a.id}:${R}`;
        if (p.state === 'done' && !seenDone.has(key)) {
          if (!firstPoll) { fresh.add(key); flashing.add(a.id); }
          seenDone.add(key);
        }
      }
    }
    const nextCamp = next?.campaign || next?.info?.id || null;
    if (nextCamp && nextCamp !== lastLedgerCampaign) campChanged = true;
    control = next;
  } catch { control = null; }
  firstPoll = false;
  drawBoard();
  drawEvents();
  drawExplain();
  drawCampaign();
  drawCourse();
  drawMine();
  window.__board = Object.assign(window.__board || {}, { polled: (window.__board?.polled || 0) + 1 });
  if (campChanged) await pollLedger();
}
async function pollLedger() {
  const id = control?.campaign || control?.info?.id || null;
  if (id && /^[A-Za-z0-9-]{1,40}$/.test(id)) lastLedgerCampaign = id;
  try { ledger = await getJson(activeStatusUrl()); } catch { ledger = null; }
  drawCampaign();
  drawMine();
}
await pollControl();
if (!lastLedgerCampaign) await pollLedger();
// Poll only while the tab is visible, and at once when it becomes visible again: a hidden tab costs nothing.
const visible = () => document.visibilityState !== 'hidden';
setInterval(() => { if (visible()) pollControl(); }, POLL_MS);
setInterval(() => { if (visible()) pollLedger(); }, LEDGER_POLL_MS);
document.addEventListener('visibilitychange', () => { if (visible()) { pollControl(); pollLedger(); } });
