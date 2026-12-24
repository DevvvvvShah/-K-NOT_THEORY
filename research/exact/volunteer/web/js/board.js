// The live page: reads the controller's /status and the campaign's status.json, and drives
// the 60fps Canvas 2D Telemetry Pit Wall track, zoomable coverage map, live timing table,
// and volunteer spotlight. Plain ES modules, zero external libraries.

import { readConfig, links } from './config.js';
import {
  LIVE, STAGES, DOING, forkColor, pl, big, bigWords, secsSince, ago, clock,
  formatRanges, isRangeMode, typicalSeconds, guessPart, stageOf, telemetryOf,
} from './telemetry.js';
import { RaceTrack } from './track.js';
import { CoverageMap } from './map.js';

export { forkColor };

const $ = id => document.getElementById(id);
const POLL_MS = 15 * 1000;
const LEDGER_POLL_MS = 3 * 60 * 1000;
const RECENT_MS = 30 * 60 * 1000;

const config = readConfig(window.location);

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

let control = null;
let ledger = null;
let firstPoll = true;
const seenDone = new Set();     // WU mode: "assignment:R"
const seenVms = new Map();      // Range mode: assignment -> vms_done
const fresh = new Set();
const flashing = new Set();

// Initialize Canvas engines
const track = new RaceTrack($('track-canvas'), $('track-tooltip'), {
  onSelect: id => {
    const rowEl = document.querySelector(`#board .run[data-assignment="${id}"]`);
    if (rowEl) {
      rowEl.scrollIntoView({ behavior: 'smooth', block: 'center' });
      rowEl.classList.add('highlight');
      setTimeout(() => rowEl.classList.remove('highlight'), 1600);
    }
  },
});

const covMap = new CoverageMap(
  $('coverage-canvas'),
  $('coverage-mini'),
  $('map-hud'),
  $('map-controls'),
);

function leaderboardMap() {
  const m = new Map();
  for (const row of control?.leaderboard || []) {
    if (row?.owner) m.set(String(row.owner).toLowerCase(), row);
  }
  return m;
}

// ---- the steps and the username -----------------------------------------------------------------------------
const userInput = $('gh-user');
const user = () => userInput.value.trim();
const validUser = u => /^[A-Za-z0-9-]{1,39}$/.test(u);
const isMine = a => validUser(user()) && a.owner.toLowerCase() === user().toLowerCase();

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

// ---- the race situation (Canvas 2D Pit Wall) ---------------------------------------------------------------
function drawCourse() {
  const rangeMode = isRangeMode(control, ledger);
  const typical = typicalSeconds(control);
  const lbByOwner = leaderboardMap();
  const now = Date.now();
  const runs = (control?.assignments || []).filter(a => LIVE.includes(a.state) ||
    (a.state === 'done' && now - Date.parse(a.finished || a.created) < RECENT_MS));

  const items = runs.map(a => ({
    a,
    live: LIVE.includes(a.state),
    mine: isMine(a),
    tel: telemetryOf(a, { rangeMode, typical, lbByOwner }),
  }));

  track.setData(items, flashing);
  flashing.clear();

  const liveItems = items.filter(it => it.live);
  const empty = $('course-empty');
  empty.hidden = items.length > 0;
  empty.textContent = control
    ? (control.totals?.active_forks ? 'No run on course right now. Work is handed out on the next scheduler pass.' : 'No fork has joined yet.')
    : 'The controller is not reachable right now.';

  const lead = liveItems.reduce((m, it) => Math.max(m, it.tel.x), 0);
  $('road-done').style.width = `${(lead * 100).toFixed(2)}%`;

  window.__board = Object.assign(window.__board || {}, {
    riders: liveItems.length,
    lights: liveItems.length,
    mode: rangeMode ? 'range' : 'wu',
    racerPositions: items.map(it => ({ id: it.a.id, owner: it.a.owner, x: it.tel.x, stage: it.tel.stage })),
  });
}

// ---- one assignment: pipeline, sparkbar / tiles, facts -----------------------------------------------------
function pipeline(a, rangeMode) {
  const s = stageOf(a, rangeMode);
  const ol = el('ol', { class: 'pipe' + (s < 0 ? ' broken' : ''), 'aria-label': 'Stages of this run' });
  STAGES.forEach(([key, name, what], i) => {
    const state = s < 0 ? 'off' : i < s ? 'past' : i === s ? (i === 4 ? 'past' : 'now') : 'next';
    ol.append(el('li', { 'data-stage': key, 'data-state': state, title: `${name}: ${what}` }, el('span', {}, `${name}: ${state}`)));
  });
  return el('div', { class: 'stage' }, ol, el('span', { class: 'stage-name' }, s >= 0 ? STAGES[s][1] : a.state));
}

function vmSparkbar(tel) {
  const bar = el('div', { class: 'vm-bar', 'aria-label': `${tel.vmsDone} of ${tel.vmsTotal} VMs finished` });
  const active = tel.stage === 2;
  for (let i = 0; i < tel.vmsTotal; i++) {
    const cls = i < tel.vmsDone ? 'vm-pip done' : (active ? 'vm-pip active' : 'vm-pip');
    bar.append(el('span', { class: cls, title: `VM ${i + 1}: ${i < tel.vmsDone ? 'completed' : active ? 'computing' : 'queued'}` }));
  }
  return bar;
}

function partTiles(a, typical, wide) {
  const box = el('div', { class: wide ? 'tiles big' : 'tiles' });
  const parts = Object.entries(a.parts || {}).sort((x, y) => x[0] - y[0]);
  for (const [R, p] of parts) {
    const key = `${a.id}:${R}`;
    const g = p.state === 'running' ? guessPart(p, typical) : null;
    const tip = `part ${R}: ${p.state}` + (p.seconds != null ? `, ${clock(p.seconds)}` : '') +
      (p.nodes != null ? `, ${p.nodes.toLocaleString('en')} search nodes` : '') +
      (p.state === 'running' && g != null ? ' (estimated)' : '');
    const t = el('div', {
      class: `tile t-${p.state}${fresh.has(key) ? ' pop' : ''}`, 'data-r': R, 'data-state': p.state, title: tip,
      style: g != null ? `--p:${g.toFixed(3)}` : undefined, 'data-since': p.state === 'running' ? p.since : undefined,
    });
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

function tackling(a, tel) {
  const i = control?.info;
  const what = [];
  if (tel.isRange) {
    what.push(el('span', {}, 'Slice ', el('b', {}, formatRanges(a.wus))));
    what.push(el('span', {}, el('b', {}, tel.tasksTotal.toLocaleString('en')), ' tasks'));
  } else {
    const parts = Object.keys(a.parts || {}).map(Number);
    what.push(el('span', {}, `${a.wus.length > 1 ? 'Work units' : 'Work unit'} `, el('b', {}, formatRanges(a.wus))));
    if (parts.length) what.push(el('span', {}, 'parts ', el('b', {}, formatRanges(parts)), i?.M ? ` of ${i.M}` : ''));
  }
  if (i?.N && (!a.campaign || a.campaign === i.id)) what.push(el('span', {}, `closed paths of ${i.N} steps`));
  if (a.campaign && a.campaign !== i?.id) what.push(el('span', {}, `campaign ${a.campaign}`));
  return el('p', { class: 'tackling' }, ...what.flatMap((w, k) => (k ? [' · ', w] : [w])));
}

function facts(a, tel, typical) {
  if (tel.isRange) {
    const bits = [`${tel.vmsDone}/${tel.vmsTotal} VMs reported`];
    if (tel.tasksDone > 0) bits.push(`${tel.tasksDone.toLocaleString('en')} tasks done`);
    if (tel.nodesDone > 0) bits.push(`${big(tel.nodesDone)} nodes`);
    if (tel.mnodesPerSec > 0) bits.push(`${Math.round(tel.mnodesPerSec * 1000)} Knodes/s`);
    if (tel.isEstimate && tel.stage === 2) bits.push('first 30m checkpoints in flight');
    return el('p', { class: 'c-facts' }, bits.join(' · '));
  }
  const ps = Object.values(a.parts || {});
  const done = ps.filter(p => p.state === 'done').length;
  const running = ps.filter(p => p.state === 'running').length;
  const nodes = ps.reduce((s, p) => s + (p.nodes || 0), 0);
  return el('p', { class: 'c-facts' },
    `${done} of ${pl(ps.length, 'part')} done`, running ? ` · ${running} running` : '',
    nodes ? ` · ${bigWords(nodes)} search nodes so far` : '',
    typical && running ? ` · a part takes about ${clock(typical)}` : '');
}

const runUrl = a => `https://github.com/${a.repo || a.owner + '/' + config.repo.split('/')[1]}/actions/runs/${a.run_id}`;
const avatar = owner => el('img', {
  class: 'avatar', src: `https://github.com/${encodeURIComponent(owner)}.png?size=64`,
  alt: '', width: 32, height: 32, loading: 'lazy', referrerpolicy: 'no-referrer',
});

function row(a, tel, typical, pos) {
  const mine = isMine(a);
  return el('li', {
    class: 'run' + (mine ? ' mine' : ''), style: `--fork:${forkColor(a.owner)}`,
    'data-assignment': a.id, 'data-state': a.state,
  },
  el('span', { class: 'pos' }, String(pos)),
  el('div', { class: 'who' }, avatar(a.owner),
    el('div', { class: 'who-text' },
      el('b', {}, a.owner, mine ? el('span', { class: 'you-mark' }, 'YOU') : ''),
      el('span', {}, tel.stage >= 0 ? DOING[tel.stage] : a.state))),
  pipeline(a, tel.isRange),
  el('div', { class: 'mid' },
    tackling(a, tel),
    tel.isRange ? vmSparkbar(tel) : partTiles(a, typical, false),
    facts(a, tel, typical)),
  el('div', { class: 'time' },
    el('span', { class: 'c-clock', 'data-since': a.created, title: 'time since the controller sent this work' }, clock(secsSince(a.created))),
    a.run_id ? link(runUrl(a), 'Run on GitHub', 'c-run') : el('span', { class: 'c-run muted' }, 'not started')));
}

function mineRun(a, tel, typical) {
  return el('div', { class: 'mine-run', 'data-assignment': a.id, style: `--fork:${forkColor(a.owner)}` },
    el('div', { class: 'top' },
      el('b', {}, tel.stage >= 0 ? DOING[tel.stage] : a.state),
      el('span', { class: 'c-clock', 'data-since': a.created }, clock(secsSince(a.created)))),
    pipeline(a, tel.isRange),
    tackling(a, tel),
    tel.isRange ? vmSparkbar(tel) : partTiles(a, typical, true),
    facts(a, tel, typical),
    a.run_id ? link(runUrl(a), 'Watch the run on GitHub') : el('span', { class: 'muted' }, 'The run link appears when GitHub starts the run.'));
}

// ---- your fork ----------------------------------------------------------------------------------------------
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

  const rangeMode = isRangeMode(control, ledger);
  const unit = rangeMode ? 'task' : 'work unit';
  const lc = u.toLowerCase();
  const f = (control.forks || []).find(x => x.owner.toLowerCase() === lc);
  const credit = ledger?.credit ? Object.entries(ledger.credit).find(([k]) => k.toLowerCase() === lc)?.[1] : null;
  const repoName = config.repo.split('/')[1];
  const forkUrl = `https://github.com/${f?.repo || u + '/' + repoName}`;
  const typical = typicalSeconds(control);
  const lbByOwner = leaderboardMap();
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
    const every = control.totals?.every_min || 15;
    say('ok', 'Ready', control.totals?.paused ? 'The hand-out is paused by the maintainers for now.' : `Your fork gets work at the next hand-out (every ${every} minutes) while work is open.`);
  }

  if (live) {
    const tel = telemetryOf(live, { rangeMode, typical, lbByOwner });
    box.append(mineRun(live, tel, typical));
  }
  const last = (control.assignments || []).find(x => x.owner.toLowerCase() === lc && !LIVE.includes(x.state));
  if (last && !live) {
    const tel = telemetryOf(last, { rangeMode, typical, lbByOwner });
    box.append(el('p', { class: 'muted' }, `Last run: ${last.state === 'done' ? 'recorded' : last.state}, ${ago(last.finished || last.created)}, ${pl(tel.tasksTotal, unit)}.`));
  }
  if (f) {
    const badge = `${config.controllerUrl}/badge/${encodeURIComponent(f.owner)}.svg`;
    const md = `[![PanDMONium](${badge})](https://github.com/${config.repo})`;
    const copy = el('button', { class: 'btn btn-sm', type: 'button' }, 'Copy badge Markdown');
    copy.onclick = async () => { try { await navigator.clipboard.writeText(md); copy.textContent = 'Copied'; } catch { copy.textContent = 'Select the text to copy'; } };
    box.append(el('div', { class: 'mine-foot' },
      el('span', {}, credit ? `Recorded so far: ${pl(credit, unit)}. Thank you.` : 'Nothing recorded yet.'),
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

  const rangeMode = isRangeMode(control, ledger);
  const typical = typicalSeconds(control);
  const lbByOwner = leaderboardMap();

  const live = control.assignments.filter(a => LIVE.includes(a.state))
    .map(a => ({ a, tel: telemetryOf(a, { rangeMode, typical, lbByOwner }) }))
    .sort((p, q) => Number(isMine(q.a)) - Number(isMine(p.a)) || q.tel.x - p.tel.x || Date.parse(p.a.created) - Date.parse(q.a.created));

  box.replaceChildren();
  if (!live.length) {
    box.append(el('li', { class: 'note', id: 'board-msg' },
      control.totals.active_forks ? `No fork is computing at this moment. Work is handed out every ${control.totals.every_min || 15} minutes.` : 'No fork has joined yet. Be the first: follow the three steps below.'));
  }
  live.forEach(({ a, tel }, k) => box.append(row(a, tel, typical, k + 1)));

  const ended = control.assignments.filter(a => !LIVE.includes(a.state)).slice(0, 12);
  recent.replaceChildren(...ended.map(a => {
    const tel = telemetryOf(a, { rangeMode, typical, lbByOwner });
    const unit = tel.isRange ? 'task' : 'work unit';
    return el('li', { class: 'r-row', style: `--fork:${forkColor(a.owner)}`, 'data-state': a.state },
      el('span', {}, el('b', {}, a.owner), ` · ${pl(tel.tasksTotal, unit)} (${formatRanges(a.wus)})`),
      el('span', { class: `r-state s-${a.state}` }, a.state === 'done' ? 'recorded' : a.state),
      el('span', { class: 'muted' }, ago(a.finished || a.created)));
  }));
  if (!ended.length) recent.append(el('li', { class: 'note' }, 'Nothing has finished yet.'));

  const t = control.totals;
  $('live-note').textContent = t.paused ? 'The hand-out is paused by the maintainers' : `Hand-out every ${t.every_min || 15} min · refreshes every 15 s`;
  $('t-forks').textContent = t.active_forks;

  const activeCamp = control.campaign || control.info?.id || '';
  if (rangeMode) {
    $('t-parts-label').textContent = 'VMs active';
    $('h-done-label').textContent = activeCamp ? `Tasks recorded · ${activeCamp}` : 'Tasks recorded';
    $('col-progress-h').textContent = 'Sprint telemetry (20 VMs)';
    const activeVms = live.reduce((s, { tel }) => s + Math.max(0, tel.vmsTotal - tel.vmsDone), 0);
    $('t-parts').textContent = activeVms ? `${activeVms}` : '0';
  } else {
    $('t-parts-label').textContent = 'Parts running';
    $('h-done-label').textContent = activeCamp ? `Work units · ${activeCamp}` : 'Work units recorded';
    $('col-progress-h').textContent = 'Parts (time checks)';
    $('t-parts').textContent = t.parts_running;
  }

  const qStrip = $('queue-strip');
  if (qStrip) {
    const qItems = Array.isArray(control.queue) && control.queue.length
      ? control.queue
      : (activeCamp ? [{ id: activeCamp, state: 'active' }] : []);
    if (qItems.length) {
      qStrip.hidden = false;
      const mark = st => (st === 'done' ? '✓ ' : st === 'active' ? '● ' : st === 'running' ? '◐ ' : '');
      const title = st => (st === 'done' ? 'Verified complete' : st === 'active' ? 'Active campaign (head of queue)' : st === 'running' ? 'In-flight runs finishing' : 'Queued next');
      qStrip.replaceChildren(
        el('li', { class: 'q-label' }, 'Queue'),
        ...qItems.map(q => el('li', { 'data-state': q.state, title: `${q.id}: ${title(q.state)}` }, `${mark(q.state)}${q.id}`)),
      );
    } else {
      qStrip.hidden = true;
    }
  }

  const liveNodes = control.assignments.reduce((s, a) => {
    const partNodes = Object.values(a.parts || {}).reduce((x, p) => x + (p.nodes || 0), 0);
    return s + Math.max(Number(a.nodes_done) || 0, partNodes);
  }, 0);
  const ledgerNodes = Object.values(ledger?.nodes || {}).reduce((s, n) => s + (Number(n) || 0), 0);
  const totalNodes = liveNodes + ledgerNodes;
  $('t-nodes').textContent = totalNodes ? (rangeMode ? big(totalNodes) : bigWords(totalNodes)) : '0';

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
  const rangeMode = isRangeMode(control, ledger);
  const knots = (i.targets || []).map(t => `${t.name} (${t.L})`);
  if (rangeMode) {
    const total = i.total_tasks || ledger?.total_tasks || 0;
    box.replaceChildren(
      el('p', {}, `The current campaign, ${i.id}, checks every closed path of ${i.N} steps on the cubic lattice. The prefix tree is split into ${Number(total).toLocaleString('en')} liquid range tasks, permuted deterministically so every fork gets a uniform slice of the search space.`),
      el('p', {}, knots.length
        ? `Every surviving path is tested against the ${knots.length} active target knots whose minimal length exceeds ${i.N}: ${knots.join(', ')}.`
        : 'The campaign tests no knot at this length.'),
      el('p', {}, 'Each volunteer fork dispatches 20 GitHub Actions VMs (80 CPU cores) running 30-minute rolling checkpoints verified immediately by the Lean 4 checker.'),
      el('p', {}, 'Every finished sprint is signed by GitHub Artifact Attestations and merged into the append-only public ledger.'),
      i.P ? el('p', { class: 'muted' }, 'This campaign uses the plane test, proved in the paper.') : '');
    return;
  }
  box.replaceChildren(
    el('p', {}, `The current campaign, ${i.id}, checks every closed path of ${i.N} steps on the cubic lattice. The search grows the paths step by step, as a tree, and the tree is cut into ${i.M} parts. One part is a set of branches of that tree. A work unit is ${pl(i.wu_size, 'part')} in a row.`),
    el('p', {}, knots.length
      ? `Every path in a part is tested against the knots whose best known length is more than ${i.N}: ${knots.join(', ')}. If no path of ${i.N} steps ties one of them, that knot needs more than ${i.N} steps.`
      : 'The campaign tests no knot at this length.'),
    el('p', {}, 'Parts are not equal: some branches die after a few steps, others grow very large. That is why one part takes seconds and another an hour.'),
    el('p', {}, 'A part prints the paths that survive the tests and a count of search nodes. Each result is signed by GitHub, so it counts as if we had run it ourselves.'),
    i.P ? el('p', { class: 'muted' }, 'This campaign uses the plane test, proved in the paper.') : '');
}

// ---- the whole search (Canvas 2D Coverage Map + Classification) --------------------------------------------
function drawCampaign() {
  const s = ledger;
  if (!s) {
    $('campaign-name').textContent = 'The campaign status could not be loaded.';
    covMap.setData({ ledger: null, control });
    return;
  }
  const rangeMode = s.mode === 'range' || Array.isArray(s.remaining);
  const n = Number(s.total_tasks || s.n_wus) || 0;
  const acc = Number(s.accepted) || 0;
  const pct = n > 0 ? ((100 * acc) / n) : 0;
  const unit = rangeMode ? 'task' : 'work unit';
  const eta = control?.totals?.eta_hours;

  $('campaign-name').textContent = `Campaign ${s.campaign}: ${acc.toLocaleString('en')} of ${pl(n, unit)} verified (${pct.toFixed(pct > 0 && pct < 1 ? 2 : 1)}%).` +
    (control?.totals?.wus_per_day && eta
      ? ` ${control.totals.wus_per_day.toLocaleString('en')} done in the last day; at that pace the rest takes about ${eta < 48 ? pl(Math.round(eta), 'hour') : pl(Math.round(eta / 24), 'day')}.`
      : '');
  $('strip-done').style.width = `${pct.toFixed(3)}%`;

  const openBadge = $('open-intervals');
  if (rangeMode && Array.isArray(s.remaining)) {
    openBadge.hidden = false;
    openBadge.textContent = `Open intervals: ${s.remaining.length}`;
  } else {
    openBadge.hidden = true;
  }

  // Render on single high-DPI Canvas (0 DOM explosion!)
  covMap.setData({ ledger: s, control });

  $('generated').textContent = s.generated ? `Ledger of ${new Date(s.generated).toLocaleString()}` : '';
  $('h-done').textContent = acc.toLocaleString('en');
  $('h-of').textContent = n ? `of ${n.toLocaleString('en')}` : '';

  // Classification leaderboard (prefer rich /status leaderboard, fallback to ledger.credit)
  const lb = (control?.leaderboard && control.leaderboard.length)
    ? control.leaderboard
    : Object.entries(s.credit || {}).map(([owner, tasks]) => ({
        owner, tasks: Number(tasks) || 0,
        pct: n > 0 ? (100 * (Number(tasks) || 0)) / n : 0,
        nodes: Number(s.nodes?.[owner]) || 0,
        mnodes_per_sec: 0,
      })).sort((a, b) => b.tasks - a.tasks || a.owner.localeCompare(b.owner));

  const maxTasks = lb.reduce((m, r) => Math.max(m, r.tasks), 0) || 1;
  $('leaders-note').textContent = rangeMode
    ? 'Verified tasks & throughput per GitHub account, from the public ledger'
    : 'Work units recorded per GitHub account, from the public ledger';

  $('credit').replaceChildren(...lb.slice(0, 30).map((r, idx) => el('li', { style: `--fork:${forkColor(r.owner)}` },
    el('span', { class: 'rank' }, String(idx + 1)),
    el('span', { class: 'team', 'aria-hidden': 'true' }),
    el('div', { class: 'who-col' },
      el('b', {}, r.owner),
      el('div', { class: 'share-bar', 'aria-hidden': 'true' },
        el('span', { style: `width:${Math.max(2, (100 * r.tasks) / maxTasks).toFixed(1)}%` }))),
    el('span', { class: 'wu' },
      pl(r.tasks, unit),
      r.mnodes_per_sec > 0
        ? el('small', {}, `${Math.round(r.mnodes_per_sec * 1000)} Knodes/s · ${r.pct.toFixed(1)}%`)
        : (r.nodes > 0 ? el('small', {}, `${big(r.nodes)} nodes`) : '')))));
  if (!lb.length) $('credit').append(el('li', { class: 'note' }, rangeMode ? 'No tasks verified yet — Sprint 1 is in progress.' : 'No work unit is recorded yet.'));

  window.__board = Object.assign(window.__board || {}, { totalTasks: n });
}

// ---- the clocks: once a second, from the times of the last answer ------------------------------------------
function tick() {
  for (const e of document.querySelectorAll('.c-clock[data-since], .tclock[data-since]')) {
    const since = e.getAttribute('data-since');
    if (since) e.textContent = clock(secsSince(since));
  }
  const typical = typicalSeconds(control);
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
    for (const a of next.assignments || []) {
      for (const [R, p] of Object.entries(a.parts || {})) {
        const key = `${a.id}:${R}`;
        if (p.state === 'done' && !seenDone.has(key)) {
          if (!firstPoll) { fresh.add(key); flashing.add(a.id); }
          seenDone.add(key);
        }
      }
      const prevVm = seenVms.get(a.id);
      if (prevVm !== undefined && (a.vms_done || 0) > prevVm) {
        flashing.add(a.id);
      }
      seenVms.set(a.id, a.vms_done || 0);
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
  drawBoard();
  drawMine();
}
await pollControl();
if (!lastLedgerCampaign) await pollLedger();
const visible = () => document.visibilityState !== 'hidden';
setInterval(() => { if (visible()) pollControl(); }, POLL_MS);
setInterval(() => { if (visible()) pollLedger(); }, LEDGER_POLL_MS);
document.addEventListener('visibilitychange', () => { if (visible()) { pollControl(); pollLedger(); } });
