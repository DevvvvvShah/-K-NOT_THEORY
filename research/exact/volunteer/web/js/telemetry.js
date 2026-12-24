// Pure telemetry and range/WU math for PanDMONium live timing (zero DOM dependencies).

export const LIVE = ['dispatched', 'running', 'draining', 'collecting'];

// One team colour per fork (yellow is reserved for the course & active highlight).
export const COLORS = [
  '#e4572e', '#2e86de', '#b0399b', '#2fa66a', '#7a5cff',
  '#0fa3b1', '#c77d32', '#e85d9a', '#7a8b1e', '#5c6bc0',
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
  'Setting up binaries',
  'Computing sprint',
  'Verifying attestation',
  'Recorded in ledger',
];

export function hash(s) {
  let h = 2166136261;
  for (const ch of String(s)) h = Math.imul(h ^ ch.charCodeAt(0), 16777619);
  return h >>> 0;
}

export const forkColor = owner => COLORS[hash(String(owner).toLowerCase()) % COLORS.length];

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

export function typicalSeconds(control) {
  const xs = [];
  for (const a of control?.assignments || []) {
    for (const p of Object.values(a.parts || {})) {
      if (p.state === 'done' && p.seconds > 0) xs.push(p.seconds);
    }
  }
  if (xs.length < 3) return null;
  xs.sort((a, b) => a - b);
  return xs[xs.length >> 1];
}

export function guessPart(p, typical) {
  if (!p.since || !typical) return null;
  return Math.min(0.97, secsSince(p.since) / typical);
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

// Track sector boundaries on [0, 1]:
// Sent [0, 0.12] | Setup [0.12, 0.22] | Compute [0.22, 0.84] (62% of runway!) | Verify [0.84, 0.96] | Saved 1.0
export const TRACK_GATES = [
  { x: 0.00, key: 'sent', label: 'Sent' },
  { x: 0.12, key: 'build', label: 'Setup' },
  { x: 0.22, key: 'compute', label: 'Compute' },
  { x: 0.84, key: 'check', label: 'Verify' },
  { x: 1.00, key: 'done', label: 'Saved' },
];

const DEFAULT_SPRINT_SEC = 5 * 3600; // 5-hour soft sprint window
const VMS_PER_FORK = 20;

/**
 * Compute full live telemetry & normalized runway position [0, 1] for an assignment.
 * In range mode, forks genuinely separate by actual reported tasks/VMs, elapsed sprint time,
 * and measured node velocity — never glued together.
 */
export function telemetryOf(a, { rangeMode = false, typical = null, lbByOwner = null } = {}) {
  const isRange = rangeMode || isRangeAssignment(a);
  const stage = stageOf(a, isRange);
  const elapsed = secsSince(a.created);
  const parsed = parseAssignmentRanges(a);
  const tasksTotal = parsed.totalTasks;
  const lb = lbByOwner?.get(String(a.owner || '').toLowerCase()) || null;

  let vmsDone = Number(a.vms_done) || 0;
  let tasksDone = Number(a.tasks_done) || 0;
  let nodesDone = Number(a.nodes_done) || 0;
  let cpuSecs = Number(a.cpu_secs) || 0;

  if (!isRange) {
    const ps = Object.values(a.parts || {});
    nodesDone = ps.reduce((s, p) => s + (p.nodes || 0), 0);
    cpuSecs = ps.reduce((s, p) => s + (p.seconds || 0), 0);
  }

  const mnodesPerSec = cpuSecs > 0 && nodesDone > 0
    ? (nodesDone / cpuSecs / 1e6)
    : (lb?.mnodes_per_sec || 0);

  // Compute stage-local fraction f in [0, 1]
  let f = 0.5;
  let computeFrac = 0;
  let isEstimate = false;

  if (stage === 0) {
    f = Math.min(0.92, elapsed / 180);
  } else if (stage === 1) {
    f = isRange ? Math.min(0.95, elapsed / 120) : Math.min(0.92, elapsed / 180);
  } else if (stage === 2) {
    if (isRange) {
      const deadlineSec = a.deadline ? Math.max(3600, (Date.parse(a.deadline) - Date.parse(a.created)) / 1000 - 1800) : DEFAULT_SPRINT_SEC;
      const sprintSec = Math.min(6 * 3600, Math.max(3600, deadlineSec));
      const timeFrac = Math.min(0.96, Math.max(0, (elapsed - 120) / sprintSec));
      const taskFrac = tasksTotal > 0 ? Math.min(1, tasksDone / tasksTotal) : 0;
      const vmFrac = Math.min(1, vmsDone / VMS_PER_FORK);

      if (tasksDone > 0 || vmsDone > 0) {
        // Real measured progress leads; smooth time-drift prevents freeze between 30m checkpoints
        const measured = Math.max(taskFrac, vmFrac * 0.92);
        computeFrac = Math.min(0.98, Math.max(measured, measured * 0.72 + timeFrac * 0.28));
      } else {
        // Early sprint before first 30m checkpoint: elapsed sprint time + slight historical velocity factor
        const speedBoost = lb?.mnodes_per_sec ? Math.min(1.12, Math.max(0.88, lb.mnodes_per_sec / 3.0)) : 1.0;
        computeFrac = Math.min(0.94, Math.max(0.02, timeFrac * speedBoost));
        isEstimate = true;
      }
      f = computeFrac;
    } else {
      const ps = Object.values(a.parts || {});
      const got = ps.reduce((x, p) => x + (p.state === 'done' ? 1 : p.state === 'running' ? (guessPart(p, typical) ?? 0.3) : 0), 0);
      computeFrac = Math.min(0.97, got / Math.max(1, ps.length));
      f = computeFrac;
      isEstimate = ps.some(p => p.state === 'running');
    }
  } else if (stage === 3) {
    computeFrac = 1;
    f = Math.min(0.92, 0.3 + (elapsed % 300) / 500);
  } else if (stage === 4 || stage < 0) {
    computeFrac = 1;
    f = 1;
  }

  // Map (stage, f) onto runway [0, 1] using TRACK_GATES
  let x = 1;
  if (stage >= 0 && stage < 4) {
    const x0 = TRACK_GATES[stage].x;
    const x1 = TRACK_GATES[stage + 1].x;
    x = x0 + f * (x1 - x0);
  }

  return {
    isRange,
    stage,
    x,
    computeFrac,
    isEstimate,
    elapsed,
    intervals: parsed.intervals,
    tasksTotal,
    tasksDone,
    vmsDone,
    vmsTotal: VMS_PER_FORK,
    nodesDone,
    cpuSecs,
    mnodesPerSec,
  };
}
