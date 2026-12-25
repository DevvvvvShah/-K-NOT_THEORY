// The live page. Reads the controller's /status and the ledger's status.json of each campaign in use, and feeds the
// driver list, the race broadcast and the join steps. Plain ES modules, no libraries.

import { readConfig, links } from './config.js';
import {
  LIVE, STAGES, DOING, assignColors, forkColor, pl, bigWords, secsSince, clock, formatRanges,
  isRangeMode, isRangeAssignment, mergeIntervals, complementIntervals, telemetryOf,
} from './telemetry.js';
import { carSvg, setQuality, onQuality } from './draw.js';
import { Director } from './director.js';
import { boards, commentary } from './talk.js';

const $ = id => document.getElementById(id);
const POLL_MS = 60 * 1000;      // every poll is a request of the Worker's 100,000 a day; its answer is a minute old at most
const LEDGER_POLL_MS = 3 * 60 * 1000;
const PATIENCE = 4;               // failed polls in a row before the page gives up on the last answer
const CAMP_ID = /^[A-Za-z0-9-]{1,40}$/;
const config = readConfig(window.location);

function el(tag, attrs = {}, ...kids) {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (v === undefined || v === null || v === false) continue;
    if (k === 'class') e.className = v; else e.setAttribute(k, v === true ? '' : v);
  }
  for (const k of kids.flat()) if (k !== null && k !== undefined && k !== false && k !== '') e.append(k);
  return e;
}
const link = (href, text) => el('a', { href, target: '_blank', rel: 'noopener' }, text);
const setText = (id, s) => { if ($(id).textContent !== s) $(id).textContent = s; };
const nf = n => Number(n).toLocaleString('en');

let control = null;
let failures = 0;
const ledgers = new Map();        // campaign id -> status.json, or null when it could not be loaded
let selected = null;              // assignment the visitor follows
let campShown = null;             // campaign painted on the track
let shot = { kind: 'wide' };

// ---- what the answers say -----------------------------------------------------------------------------------
const activeId = () => control?.campaign || control?.info?.id || null;
const ledger = () => ledgers.get(activeId() || '') || (control ? null : [...ledgers.values()][0] || null);
const rangeMode = () => isRangeMode(control, ledger());
const isRangeRun = a => isRangeAssignment(a) || rangeMode();
const campOf = a => a.campaign || activeId() || '';
function liveRuns() {
  const lb = new Map((control?.leaderboard || []).filter(r => r?.owner).map(r => [String(r.owner).toLowerCase(), r]));
  return (control?.assignments || []).filter(a => LIVE.includes(a.state))
    .map(a => ({ a, tel: telemetryOf(a, { rangeMode: isRangeRun(a), lbByOwner: lb }) }))
    .sort((p, q) => q.tel.share - p.tel.share || q.tel.stage - p.tel.stage || Date.parse(p.a.created) - Date.parse(q.a.created));
}
const percent = tel => (tel.share >= 1 ? '100' : (Math.floor(tel.share * 1000) / 10).toFixed(1));      // 100 only when all is in
const reportOf = tel => (tel.isRange ? `${nf(tel.stage >= 3 ? tel.tasksTotal : tel.tasksDone)} of ${pl(tel.tasksTotal, 'task')}` : `${tel.partsDone} of ${pl(tel.partsTotal, 'part')}`);
const runUrl = a => `https://github.com/${a.repo || a.owner + '/' + config.repo.split('/')[1]}/actions/runs/${a.run_id}`;
const nodesSeen = () => (control?.assignments || []).reduce((s, a) => s + Math.max(Number(a.nodes_done) || 0, Object.values(a.parts || {}).reduce((x, p) => x + (p.nodes || 0), 0)), 0)
  + Object.values(ledger()?.nodes || {}).reduce((s, n) => s + (Number(n) || 0), 0);
const owners = runs => new Set(runs.map(r => r.a.owner.toLowerCase())).size;       // a fork may have several runs
const machines = runs => (rangeMode() ? runs.reduce((s, { tel }) => s + (tel.stage === 2 ? tel.vmsTotal - tel.vmsDone : 0), 0) : control?.totals?.parts_running ?? 0);

// ---- the broadcast ------------------------------------------------------------------------------------------
let facts = { camp: '', unit: 'task', total: 0, verified: 0, vms: 0, nodes: 0, queue: [], cars: [], radio: [] };
const show = new Director({
  stage: $('circuit'), scene: $('scene'), glass: $('glass'), caption: document.querySelector('.hud'), foot: document.querySelector('.map-foot'), subtitle: $('subtitle'),
  onShot(next) {
    shot = next;
    const run = next.car && next.kind !== 'duel' && liveRuns().find(r => r.a.id === next.car);
    if (run && campOf(run.a) !== campShown && ledgers.get(campOf(run.a))) { campShown = campOf(run.a); drawTrack(); }
    drawHud(); drawCamps();
    for (const li of $('board').querySelectorAll('.run')) li.classList.toggle('on-air', li.dataset.assignment === next.car);
  },
  onCar(id) { follow(id); },
}, () => commentary(facts));

onQuality(q => { for (const b of $('view').querySelectorAll('[data-quality]')) b.setAttribute('aria-pressed', String(b.dataset.quality === q)); show.wake(); });
try { const q = localStorage.getItem('pandmonium-quality'); if (q) setQuality(q); } catch { /* private window */ }
$('view').addEventListener('click', e => {
  const q = e.target.closest('[data-quality]')?.dataset.quality;
  if (q) { setQuality(q); try { localStorage.setItem('pandmonium-quality', q); } catch { /* private window */ } }
  else if (e.target.closest('#full')) (document.fullscreenElement ? document.exitFullscreen() : $('circuit').requestFullscreen()).catch(() => {});
});
$('full').hidden = !document.fullscreenEnabled;
document.addEventListener('fullscreenchange', () => { const on = !!document.fullscreenElement; $('full').setAttribute('aria-pressed', String(on)); $('full').setAttribute('aria-label', on ? 'Leave full screen' : 'Full screen'); });
function follow(id) { selected = selected === id ? null : id; show.follow(selected); drawBoard(); }

function drawCamps() {
  const box = $('camps'), ids = [...new Set([activeId(), ...liveRuns().map(r => campOf(r.a))].filter(Boolean))];
  box.hidden = ids.length < 2 || shot.kind === 'onboard';
  if (box.dataset.ids !== ids.join()) {
    box.dataset.ids = ids.join();
    box.replaceChildren(...ids.map(id => { const b = el('button', { type: 'button', 'data-camp': id }, id); b.onclick = () => { campShown = id; drawTrack(); drawHud(); drawCamps(); }; return b; }));
  }
  for (const b of box.children) b.setAttribute('aria-pressed', String(b.dataset.camp === campShown));
}

/** Paint the campaign on the track and put the cars on it. */
function drawTrack() {
  const runs = liveRuns(), ids = [...new Set([activeId(), ...runs.map(r => campOf(r.a))].filter(Boolean))];
  if (!ids.length && ledger()) ids.push(ledger().campaign);
  if (!campShown || !ids.includes(campShown)) {        // most cars first; on a tie, the head of the queue
    const count = id => runs.filter(r => campOf(r.a) === id).length;
    campShown = ids.reduce((best, id) => (best === null || count(id) > count(best) ? id : best), null);
  }
  const s = campShown ? ledgers.get(campShown) : null, isRange = s ? s.mode === 'range' || Array.isArray(s.remaining) : true, total = Number(s?.total_tasks || s?.n_wus) || 0;
  let done = [], disputed = [];
  if (s && isRange) done = complementIntervals(total, s.remaining || []);
  else if (s) {
    disputed = mergeIntervals((s.disputed || []).map(n => [n, n + 1]));
    done = complementIntervals(total, [...(s.need0 || []), ...(s.need1 || []).map(x => x[0]), ...(s.disputed || [])].map(n => [n, n + 1]));
  }
  const here = runs.filter(r => campOf(r.a) === campShown).map(({ a, tel }) => ({
    id: a.id, owner: a.owner, color: forkColor(a.owner), intervals: mergeIntervals(tel.intervals),
    reported: tel.isRange ? (tel.stage >= 3 ? tel.tasksTotal : tel.tasksDone) : tel.share * tel.tasksTotal,
  }));
  const cars = runs.map(({ a, tel }) => ({
    id: a.id, owner: a.owner, color: forkColor(a.owner), camp: campOf(a), racing: tel.stage === 2, rate: Math.round(tel.mnodesPerSec * 1000), share: tel.share, started: tel.started, label: reportOf(tel),
    lit: tel.isRange ? tel.vmsDone : tel.partsDone, lights: tel.isRange ? tel.vmsTotal : Math.max(1, tel.partsTotal), unit: tel.isRange ? 'VMs' : 'parts',
  }));
  const t = control?.totals || {};
  facts = {
    camp: campShown || '', activeCamp: activeId() || '', unit: isRange ? 'task' : 'work unit', total, verified: done.reduce((n, [a, b]) => n + b - a, 0), vms: machines(runs), nodes: nodesSeen(),
    perDay: Number(t.wus_per_day) || 0, eta: Number(t.eta_hours) || 0, queue: control?.queue || [], forks: owners(runs), steps: control?.info?.N, targets: control?.info?.targets?.length || 0, paused: !!t.paused, cars,
    radio: (control?.events || []).filter(e => e.detail && e.detail.length < 110 && secsSince(e.t) < 3600 && ['collected', 'campaign', 'accepted'].includes(e.kind)).slice(0, 3).map(e => e.detail),
  };
  show.paint.set({ id: campShown, total, done, disputed, runs: here });
  const kpis = boards(facts); show.scene.setKpis(kpis);
  show.setRuns(cars);
  $('k-disp').hidden = !disputed.length;
  window.__board = Object.assign(window.__board || {}, { camp: campShown, total, cars: cars.map(c => ({ id: c.id, owner: c.owner, color: c.color, share: c.share })), kpis });
}

function drawHud() {
  let title, text; const s = ledgers.get(campShown), car = facts.cars.find(c => c.id === shot.car);
  if (shot.kind === 'act') { title = shot.note; text = car ? `Starring ${car.owner}` : ''; }
  else if (car && shot.kind !== 'wide' && shot.kind !== 'duel') { title = car.owner; text = `${car.camp}: ${car.started ? `${car.label} reported` : 'no report yet'}`; }
  else if (!facts.total) { title = campShown || (control || failures ? 'No campaign yet' : 'Loading the campaign'); text = s === null ? 'The campaign status could not be loaded.' : ''; }
  else { const pc = 100 * facts.verified / facts.total; title = `${campShown} is ${pc >= 100 ? '100' : pc.toFixed(pc > 0 && pc < 1 ? 2 : 1)}% verified`; text = `${nf(facts.verified)} of ${pl(facts.total, facts.unit)}, in order from the start line.`; }
  setText('hud-h', title); setText('hud-p', text);
}

// ---- drivers ------------------------------------------------------------------------------------------------
const userInput = $('gh-user');
const user = () => userInput.value.trim();
const validUser = u => /^[A-Za-z0-9-]{1,39}$/.test(u);
const isMine = a => validUser(user()) && a.owner.toLowerCase() === user().toLowerCase();
const pair = (dt, dd, attrs = {}) => el('div', { class: attrs.wide ? 'wide' : undefined }, el('dt', {}, dt), el('dd', attrs.dd || {}, dd));

function row({ a, tel }, pos) {
  const open = a.id === selected, ride = el('button', { type: 'button', class: 'btn ride' }, 'Ride onboard');
  ride.onclick = () => { show.follow(a.id, 'onboard'); if (window.innerWidth <= 900) $('circuit').scrollIntoView({ block: 'start' }); };
  const top = el('button', { type: 'button', class: 'run-top', 'aria-expanded': String(open) },
    el('span', { class: 'pos' }, String(pos)), el('span', { class: 'livery' }),
    el('span', {}, el('b', {}, a.owner, isMine(a) ? el('span', { class: 'you-mark' }, 'You') : ''), el('span', { class: 'what' }, `${campOf(a)}, ${(tel.stage >= 0 ? DOING[tel.stage] : a.state).toLowerCase()}`)),
    el('span', { class: 'share' }, tel.started ? [percent(tel), el('small', {}, '%')] : el('small', {}, 'no report yet')));
  top.querySelector('.livery').innerHTML = carSvg(forkColor(a.owner));
  top.onclick = () => follow(a.id);
  return el('li', { class: `run${shot.car === a.id ? ' on-air' : ''}`, 'data-assignment': a.id, 'data-state': a.state, 'data-stage': STAGES[tel.stage]?.[0] }, top,
    open ? el('div', { class: 'run-more' }, el('dl', { class: 'facts' },
      pair('Run clock', clock(tel.elapsed), { dd: { 'data-since': a.created } }),
      tel.isRange ? pair('VMs finished', `${tel.vmsDone} of ${tel.vmsTotal}`) : pair('Parts running', String(tel.partsRunning)),
      pair('Reported', reportOf(tel)), pair('Search nodes', tel.nodesDone ? bigWords(tel.nodesDone) : 'none yet'),
      pair(tel.isRange ? 'Slice' : 'Work units', formatRanges(tel.isRange ? mergeIntervals(tel.intervals).map(([x, y]) => `${x}:${y}`) : a.wus), { wide: true })),
    el('div', { class: 'acts' }, ride, a.run_id ? link(runUrl(a), 'Run on GitHub') : el('span', {}, 'GitHub has not started the run yet'))) : '');
}

function drawBoard() {
  const box = $('board'), line = $('status-line'), s = ledger(), id = activeId() || '', n = Number(s?.total_tasks || s?.n_wus) || 0;
  setText('h-done', s ? nf(Number(s.accepted) || 0) : '–'); setText('h-of', n ? `of ${nf(n)}` : '');
  if (!control) {
    if (!failures) return;
    box.replaceChildren(el('li', { class: 'note', id: 'board-msg' }, 'The controller is not reachable right now, so the runs cannot be shown. The paint on the track is still the ledger.'));
    setText('race-h', 'No signal'); setText('live-note', ''); setText('status-text', 'Controller not reachable'); line.dataset.live = 'err';
    for (const x of ['t-forks', 't-parts', 't-nodes']) setText(x, '–');
    return;
  }
  const runs = liveRuns(), t = control.totals || {}, range = rangeMode();
  if (selected && !runs.some(r => r.a.id === selected)) selected = null;
  const f = document.activeElement?.closest?.('#board .run'), focus = f && [f.dataset.assignment, document.activeElement.classList.contains('ride') ? '.ride' : document.activeElement.tagName === 'A' ? 'a' : '.run-top'];
  box.replaceChildren(...runs.map((r, k) => row(r, k + 1)));
  if (focus) box.querySelector(`.run[data-assignment="${CSS.escape(focus[0])}"] ${focus[1]}`)?.focus({ preventScroll: true });
  if (!runs.length) box.append(el('li', { class: 'note', id: 'board-msg' }, t.active_forks ? `No fork is computing at this moment. Work is handed out every ${t.every_min || 15} minutes.` : 'No fork has joined yet. Be the first: follow the three steps below.'));

  setText('race-h', runs.length ? `${pl(runs.length, 'car')} on track` : 'The track is clear');
  setText('live-note', t.paused ? 'The hand-out is paused by the maintainers.' : 'The percentage is what each run has reported of its own slice. Lap pace follows its measured node rate.');
  setText('t-forks', String(t.active_forks ?? 0));
  setText('t-parts-label', range ? 'VMs computing' : 'Parts running'); setText('t-parts', String(machines(runs)));
  setText('h-done-label', `${range ? 'Tasks' : 'Work units'} recorded${id ? `, ${id}` : ''}`);
  setText('t-nodes', bigWords(nodesSeen()));
  setText('status-text', failures ? 'Reconnecting to the controller' : runs.length ? `${pl(owners(runs), 'fork')} computing now` : 'Waiting for the next hand-out');
  line.dataset.live = failures ? 'err' : runs.length ? '1' : '0';
}

// ---- join, and how a fork is doing ----------------------------------------------------------------------------
const justInstalled = new URL(window.location.href).searchParams.has('installed');
function drawSteps() {
  const l = links(config, user()), a = $('link-actions');
  $('link-fork').href = l.fork; $('link-install').href = l.install;
  if (l.actions) { a.href = l.actions; a.removeAttribute('aria-disabled'); a.classList.remove('disabled'); }
  else { a.removeAttribute('href'); a.setAttribute('aria-disabled', 'true'); a.classList.add('disabled'); }
}
userInput.addEventListener('input', () => {
  drawSteps(); drawMine(); drawBoard();
  try { localStorage.setItem('pandmonium-user', user()); } catch { /* private window */ }
});
try { userInput.value = localStorage.getItem('pandmonium-user') || ''; } catch { /* private window */ }

/** Write the state of the fork only when it changes, or a screen reader repeats it at every poll. */
function tell(...kids) { const box = $('my-fork'), p = el('p', {}, ...kids); if (p.innerHTML !== box.innerHTML) box.replaceChildren(...p.childNodes); }
function drawMine() {
  const u = user(), lc = u.toLowerCase(), say = (label, ...kids) => tell(el('b', {}, label), ' ', ...kids);
  if (!validUser(u)) { if (justInstalled) say('Thank you for installing PanDMONium.', 'Type your GitHub username to watch your fork join.'); else tell('It stays in your browser. It opens the right Actions page and shows how your fork is doing.'); return; }
  if (!control) { tell(failures ? 'The controller is not reachable right now, so the state of your fork is unknown.' : 'Looking for your fork.'); return; }
  const f = (control.forks || []).find(x => x.owner.toLowerCase() === lc), url = `https://github.com/${f?.repo || u + '/' + config.repo.split('/')[1]}`, live = liveRuns().find(r => r.a.owner.toLowerCase() === lc);
  const credit = Object.entries(ledger()?.credit || {}).find(([k]) => k.toLowerCase() === lc)?.[1], kept = credit ? ` ${pl(credit, rangeMode() ? 'task' : 'work unit')} recorded in ${activeId()}.` : '';
  if (!f) say('Not joined yet.', justInstalled ? 'Your fork appears within a minute of installing the App on it. If it does not, check that the fork is public and that you picked it when installing.' : 'Your fork appears here within a minute of the last step.');
  else if (f.need === 'actions') say('Your move.', 'Actions are off in your fork. ', link(links(config, u).actions, 'Open its Actions page'), ' and press the green button.');
  else if (f.need === 'sync') say('Your move.', 'Your fork is older than the workflow we trust. ', link(url, 'Open your fork'), ', press "Sync fork", then "Update branch".');
  else if (f.need === 'own') say('Your move.', 'Your fork has commits of its own on its main branch, so its workflow cannot be trusted. ', link(url, 'Open your fork'), ', press "Sync fork", then "Discard commits".');
  else if (f.need === 'resume' || f.state === 'owner_paused') say('Paused by you.', 'The vol-run workflow is disabled in your fork. ', link(`${url}/actions/workflows/vol-run.yml`, 'Enable it'), ' to get work again.');
  else if (f.state === 'suspended') say('Suspended.', 'A result from your fork was refused, so it gets no work for now. ', link(`https://github.com/${config.repo}/issues`, 'Open an issue'), ' and we will look at it with you.');
  else if (f.state === 'paused') say('Resting.', 'The last hand-out to your fork failed. The controller tries again within six hours.');
  else if (live) { const b = el('button', { type: 'button', class: 'textlink', 'data-run': live.a.id }, 'Follow your car'); b.onclick = () => { if (selected !== live.a.id) follow(live.a.id); $('circuit').scrollIntoView({ block: 'start' }); }; say('On track.', `${reportOf(live.tel)} reported.${kept} `, b); }
  else say('Ready.', (control.totals?.paused ? 'The hand-out is paused by the maintainers for now.' : `Your fork gets work at the next hand-out, every ${control.totals?.every_min || 15} minutes while work is open.`) + kept);
}

setInterval(() => { for (const e of document.querySelectorAll('[data-since]')) e.textContent = clock(secsSince(e.dataset.since)); }, 1000);

// ---- polling ------------------------------------------------------------------------------------------------
async function getJson(url) {
  const r = await fetch(url, { cache: 'no-cache' });
  if (!r.ok) throw new Error(`${url}: ${r.status}`);
  return r.json();
}
/** The ledger of one campaign. With a custom ?status= URL there is only that one file. */
function ledgerUrl(id) {
  const pattern = /\/ledger\/[^/]+\/status\.json$/;
  return id && CAMP_ID.test(id) && pattern.test(config.statusUrl) ? config.statusUrl.replace(pattern, `/ledger/${encodeURIComponent(id)}/status.json`) : config.statusUrl;
}
function drawAll() { drawBoard(); drawTrack(); drawHud(); drawCamps(); drawMine(); }

async function pollLedgers({ onlyMissing = false } = {}) {
  const ids = control ? [...new Set([activeId(), ...liveRuns().map(r => campOf(r.a))].filter(Boolean))] : [...ledgers.keys()];
  if (!ids.length) ids.push('');
  await Promise.all(ids.filter(id => !onlyMissing || !ledgers.has(id)).map(async id => {
    try {
      const s = await getJson(ledgerUrl(id));
      if (id && s.campaign && s.campaign !== id) ledgers.set(id, null); else ledgers.set(id || s.campaign, s);
    } catch { if (!ledgers.get(id) && id) ledgers.set(id, null); }
  }));
}
async function pollControl() {
  try { control = await getJson(`${config.controllerUrl}/status`); failures = 0; }
  catch { failures++; if (failures >= PATIENCE) control = null; }
  if (control) assignColors([...(control.forks || []), ...(control.assignments || []), ...(control.leaderboard || [])].map(x => x.owner).filter(Boolean));
  drawAll();
  await pollLedgers({ onlyMissing: true });
  drawAll();
  window.__board = Object.assign(window.__board || {}, { polled: (window.__board?.polled || 0) + 1 });
}
drawSteps(); drawMine();
await pollControl();
const visible = () => document.visibilityState !== 'hidden';
// The controller says how long its answer holds (poll_s).  After ten minutes without a move on the page it is asked a
// quarter as often: a tab left open all day must not use up the daily requests that the forks need.
let lastMove = Date.now(), lastPoll = Date.now();
for (const e of ['pointermove', 'keydown', 'scroll', 'touchstart']) addEventListener(e, () => { lastMove = Date.now(); }, { passive: true });
const waitMs = () => Math.max(POLL_MS, (control?.poll_s || 0) * 1000) * (Date.now() - lastMove > 10 * 60 * 1000 ? 4 : 1);
setInterval(() => { if (visible() && Date.now() - lastPoll >= waitMs()) { lastPoll = Date.now(); pollControl(); } }, 15 * 1000);
setInterval(async () => { if (visible()) { await pollLedgers(); drawAll(); } }, LEDGER_POLL_MS);
document.addEventListener('visibilitychange', async () => { if (visible() && Date.now() - lastPoll >= POLL_MS) { lastPoll = Date.now(); await pollControl(); await pollLedgers(); drawAll(); } });
