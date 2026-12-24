// Pure telemetry and range/WU math for PanDMONium live timing (zero DOM dependencies).

export const LIVE = ['dispatched', 'running', 'draining', 'collecting'];

// One livery per fork. Papaya, navy, white and powder blue belong to the page itself.
export const COLORS = [
  '#ffd21f', '#e6007e', '#0c9b4a', '#7b3ff2', '#d81e2c',
  '#00a3a3', '#a6d400', '#4fe0b5', '#ff8ac2', '#1d6cff',
];

export const STAGES = [
  ['sent', 'Sent', 'The controller queued the run on GitHub Actions. Waiting for a runner.'],
  ['build', 'Setup', 'Fetching the campaign manifest and pinned search binaries.'],
  ['compute', 'Compute', '20 VMs × 4 cores searching lattice paths and verifying 30-min checkpoints.'],
  ['check', 'Verify', 'Main repository verifies GitHub Artifact Attestations and records results.'],
  ['done', 'Saved', 'Verified intervals are committed to the append-only public ledger.'],
];

export const DOING = [
  'Waiting for runner',
  'Setting up',
  'Computing',
  'Verifying attestation',
  'Recorded in ledger',
];

export function hash(s) {
  let h = 2166136261;
  for (const ch of String(s)) h = Math.imul(h ^ ch.charCodeAt(0), 16777619);
  return h >>> 0;
}

const liveries = new Map();
/** Give every owner a colour of its own while colours last. The order of `owners` does not matter. */
export function assignColors(owners) {
  for (const key of [...new Set(owners.map(o => String(o).toLowerCase()))].sort()) {
    if (liveries.has(key)) continue;
    const taken = new Set(liveries.values());
    let i = hash(key) % COLORS.length;
    for (let n = 0; n < COLORS.length && taken.has(COLORS[i]); n++) i = (i + 1) % COLORS.length;
    liveries.set(key, COLORS[i]);
  }
}
export const forkColor = owner => liveries.get(String(owner).toLowerCase()) || COLORS[hash(String(owner).toLowerCase()) % COLORS.length];

export const pl = (n, w, ws = w + 's') => `${Number(n).toLocaleString('en')} ${n === 1 ? w : ws}`;

export function big(n) {
  if (!Number.isFinite(n) || n <= 0) return '0';
  if (n >= 1e12) return (n / 1e12).toFixed(2) + 'T';
  if (n >= 1e9) return (n / 1e9).toFixed(2) + 'B';
  if (n >= 1e6) return (n / 1e6).toFixed(1) + 'M';
  if (n >= 1e3) return (n / 1e3).toFixed(1) + 'k';
  return Math.round(n).toLocaleString('en');
}

export function bigWords(n) {
  if (!Number.isFinite(n) || n <= 0) return '0';
  if (n >= 1e9) return (n / 1e9).toFixed(1) + ' billion';
  if (n >= 1e6) return (n / 1e6).toFixed(1) + ' million';
  return Math.round(n).toLocaleString('en');
}

export const secsSince = iso => {
  const t = Date.parse(iso);
  return Number.isFinite(t) ? Math.max(0, (Date.now() - t) / 1000) : 0;
};

export function ago(iso) {
  const s = secsSince(iso);
  if (!Number.isFinite(s)) return '';
  if (s < 45) return 'just now';
  if (s < 5400) return `${Math.round(s / 60)}m ago`;
  if (s < 2 * 86400) return `${Math.round(s / 3600)}h ago`;
  return `${Math.round(s / 86400)}d ago`;
}

export function clock(sec) {
  const s = Math.max(0, Math.floor(sec || 0));
  const h = Math.floor(s / 3600);
  const m = Math.floor(s / 60) % 60;
  const r = s % 60;
  return h
    ? `${h}:${String(m).padStart(2, '0')}:${String(r).padStart(2, '0')}`
    : `${m}:${String(r).padStart(2, '0')}`;
}

export function formatRanges(ns) {
  if (!Array.isArray(ns) || !ns.length) return '';
  const hasRangeStr = ns.some(x => typeof x === 'string' && x.includes(':'));
  if (hasRangeStr) {
    const ivs = parseAssignmentRanges({ wus: ns }).intervals;
    if (ivs.length <= 2) return ivs.map(([a, b]) => `${a.toLocaleString('en')}–${b.toLocaleString('en')}`).join(', ');
    return `${ivs[0][0].toLocaleString('en')}–${ivs[0][1].toLocaleString('en')} (+${ivs.length - 1} more)`;
  }
  const out = [];
  for (const n of [...ns].map(Number).filter(Number.isFinite).sort((a, b) => a - b)) {
    const last = out[out.length - 1];
    if (last && n === last[1] + 1) last[1] = n;
    else out.push([n, n]);
  }
  return out.map(([a, b]) => (a === b ? `${a}` : `${a}–${b}`)).join(', ');
}

export function isRangeAssignment(a) {
  return Array.isArray(a?.wus) && a.wus.some(x => typeof x === 'string' && x.includes(':'));
}

export function isRangeMode(control, ledger) {
  if (control?.info?.mode === 'range' || ledger?.mode === 'range') return true;
  if (control?.totals?.campaign?.mode === 'range') return true;
  return (control?.assignments || []).some(isRangeAssignment);
}

export function parseAssignmentRanges(a) {
  const intervals = [];
  let totalTasks = 0;
  for (const item of a?.wus || []) {
    if (typeof item === 'string' && item.includes(':')) {
      const [loS, hiS] = item.split(':');
      const lo = Number(loS), hi = Number(hiS);
      if (Number.isFinite(lo) && Number.isFinite(hi) && hi > lo) {
        intervals.push([lo, hi]);
        totalTasks += hi - lo;
      }
    } else if (Number.isFinite(Number(item))) {
      const n = Number(item);
      intervals.push([n, n + 1]);
      totalTasks += 1;
    }
  }
  intervals.sort((x, y) => x[0] - y[0]);
  return { intervals, totalTasks };
}

export function mergeIntervals(ivs) {
  if (!ivs.length) return [];
  const sorted = ivs.filter(([a, b]) => b > a).sort((x, y) => x[0] - y[0]);
  if (!sorted.length) return [];
  const out = [[sorted[0][0], sorted[0][1]]];
  for (let i = 1; i < sorted.length; i++) {
    const [a, b] = sorted[i];
    const last = out[out.length - 1];
    if (a <= last[1]) last[1] = Math.max(last[1], b);
    else out.push([a, b]);
  }
  return out;
}

/** Complement of `remaining` inside [0, total): returns sorted verified intervals. */
export function complementIntervals(total, remaining) {
  if (total <= 0) return [];
  const rem = mergeIntervals(remaining || []);
  const done = [];
  let cur = 0;
  for (const [lo, hi] of rem) {
    const a = Math.max(0, Math.min(total, lo));
    const b = Math.max(0, Math.min(total, hi));
    if (a > cur) done.push([cur, a]);
    cur = Math.max(cur, b);
  }
  if (cur < total) done.push([cur, total]);
  return done;
}

/**
 * Determine stage 0..4 (or -1 for failed/expired) for both range mode and WU mode.
 * Fixes the range-mode bug where empty `a.parts` trapped every running fork in Setup (stage 1).
 */
export function stageOf(a, rangeMode = false) {
  if (a.state === 'done') return 4;
  if (a.state === 'collecting') return 3;
  if (a.state === 'dispatched') return 0;
  if (a.state === 'running' || a.state === 'draining') {
    if (rangeMode || isRangeAssignment(a)) {
      const hasTelemetry = (a.vms_done || 0) > 0 || (a.tasks_done || 0) > 0 || (a.nodes_done || 0) > 0;
      // Setup (downloading pinned u2rs/check42) takes ~90-140s on GitHub Actions.
      if (hasTelemetry || secsSince(a.created) >= 120) return 2;
      return 1;
    }
    const ps = Object.values(a.parts || {});
    if (ps.some(p => p.state !== 'pending')) return 2;
    return 1;
  }
  return -1;
}

const VMS_PER_FORK = 20;

/**
 * What a run has reported. `share` is tasks (or parts) done over tasks (or parts) handed out: a measured
 * number, never an estimate. `started` is false until the first report.
 */
export function telemetryOf(a, { rangeMode = false, lbByOwner = null } = {}) {
  const isRange = rangeMode || isRangeAssignment(a);
  const { intervals, totalTasks } = parseAssignmentRanges(a);
  const parts = Object.values(a.parts || {});
  const lb = lbByOwner?.get(String(a.owner || '').toLowerCase()) || null;
  const stage = stageOf(a, isRange);
  const partsDone = parts.filter(p => p.state === 'done').length;
  const nodesDone = isRange ? Number(a.nodes_done) || 0 : parts.reduce((s, p) => s + (p.nodes || 0), 0);
  const cpuSecs = isRange ? Number(a.cpu_secs) || 0 : parts.reduce((s, p) => s + (p.seconds || 0), 0);
  const tasksDone = Math.min(totalTasks, Number(a.tasks_done) || 0);
  const measured = isRange ? (totalTasks ? tasksDone / totalTasks : 0) : (parts.length ? partsDone / parts.length : 0);
  return {
    isRange, stage, intervals, nodesDone, cpuSecs, tasksDone, partsDone,
    tasksTotal: totalTasks,
    partsTotal: parts.length,
    partsRunning: parts.filter(p => p.state === 'running').length,
    share: stage >= 3 ? 1 : measured,
    started: stage >= 3 || measured > 0,
    elapsed: secsSince(a.created),
    vmsDone: Math.min(VMS_PER_FORK, Number(a.vms_done) || 0),
    vmsTotal: VMS_PER_FORK,
    mnodesPerSec: cpuSecs > 0 && nodesDone > 0 ? nodesDone / cpuSecs / 1e6 : (lb?.mnodes_per_sec || 0),
  };
}
