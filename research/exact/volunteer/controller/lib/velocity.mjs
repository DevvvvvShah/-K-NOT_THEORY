// Adaptive per-fork Dual-EWMA velocity estimation and heterogeneous slice budgeting (Layer 1).

const SOFT_LIMIT_H = 5.0; // 300m
const CORES_PER_VM = 4;
const ALPHA_RATE = 0.35;
const ALPHA_VAR = 0.25;
const ALPHA_EFF = 0.30;
const SAFETY_Z = 1.0;
// What a run without history may take beyond its fair share of all forks. The run is not capped at this: it gets at
// least its fair share, hands it out by claims (callbacks.mjs caps the first ones), and returns what it has not done.
const DEFAULT_BOOTSTRAP_CAP = 10000;

const clamp = (x, lo, hi) => Math.max(lo, Math.min(hi, x));

/** Pure EWMA state update called inside callbacks.mjs `collected()`. */
export function updateForkVelocity(fork, camp, tel) {
  const { tasks = 0, nodes = 0, core_s = 0, vm_cv = null, mean_eff = null } = tel || {};
  if (!Number.isFinite(core_s) || !Number.isFinite(tasks) || core_s < 600 || tasks <= 0) return null; // skip <10 core-min aborted/empty/non-finite runs

  const obsTasksCh = tasks / (core_s / 3600);
  const obsMnodesCs = Number.isFinite(nodes) && nodes > 0 ? (nodes / 1e6) / core_s : null;
  const obsCv = vm_cv != null && Number.isFinite(vm_cv) ? clamp(vm_cv, 0.03, 0.35) : null;
  const obsEff = mean_eff != null && Number.isFinite(mean_eff) ? clamp(mean_eff, 0.50, 0.98) : null;

  // Hardware speed (Mnodes/core-s) persists across campaigns
  let ewmaMnodes = Number.isFinite(fork?.ewma_mnodes_cs) && fork.ewma_mnodes_cs > 0 ? fork.ewma_mnodes_cs : null;
  if (obsMnodesCs != null) {
    ewmaMnodes = !(ewmaMnodes > 0)
      ? obsMnodesCs
      : ALPHA_RATE * clamp(obsMnodesCs, 0.5 * ewmaMnodes, 2.0 * ewmaMnodes) + (1 - ALPHA_RATE) * ewmaMnodes;
  }

  // Task velocity resets on campaign change
  const sameCamp = fork?.ewma_campaign === camp && (fork?.ewma_samples || 0) > 0 && Number.isFinite(fork?.ewma_tasks_ch) && fork.ewma_tasks_ch > 0;
  const prevTasks = sameCamp ? fork.ewma_tasks_ch : null;
  const ewmaTasks = prevTasks == null
    ? obsTasksCh
    : ALPHA_RATE * clamp(obsTasksCh, 0.5 * prevTasks, 2.0 * prevTasks) + (1 - ALPHA_RATE) * prevTasks;

  const prevCv = sameCamp && Number.isFinite(fork?.ewma_cv) ? fork.ewma_cv : 0.10;
  const ewmaCv = obsCv == null ? prevCv : ALPHA_VAR * obsCv + (1 - ALPHA_VAR) * prevCv;

  const prevEff = Number.isFinite(fork?.ewma_eff) ? fork.ewma_eff : 0.90;
  const ewmaEff = obsEff == null ? prevEff : ALPHA_EFF * obsEff + (1 - ALPHA_EFF) * prevEff;

  return {
    ewma_campaign: camp,
    ewma_tasks_ch: ewmaTasks,
    ewma_mnodes_cs: ewmaMnodes,
    ewma_cv: ewmaCv,
    ewma_eff: ewmaEff,
    ewma_samples: sameCamp ? (fork.ewma_samples || 0) + 1 : 1,
  };
}

/** Per-fork slice budget (tasks) replacing fleet-wide `estPerFork * 1.5` in scheduler.mjs. */
export function budgetForkSlices(idleForks, camp, remLen, statusTotals, opts = {}) {
  if (!idleForks.length || remLen <= 0) return new Map();

  const allForks = Array.isArray(opts.allForks) && opts.allForks.length ? opts.allForks : idleForks;
  const bootstrapCap = Number.isFinite(opts.bootstrapCap) && opts.bootstrapCap > 0 ? opts.bootstrapCap : DEFAULT_BOOTSTRAP_CAP;

  // Campaign-wide nodes/task (if any work done on this campaign) for hardware-projected cold starts
  const campDoneTasks = statusTotals?.done || 0;
  const campNodes = statusTotals?.total_nodes || 0;
  const nodesPerTask = campDoneTasks > 0 && campNodes > 0 ? campNodes / campDoneTasks : null;

  const knownRates = allForks
    .filter(f => f.ewma_campaign === camp && Number.isFinite(f.ewma_tasks_ch) && f.ewma_tasks_ch > 0)
    .map(f => f.ewma_tasks_ch)
    .sort((a, b) => a - b);
  const fleetPrior = knownRates.length ? knownRates[knownRates.length >> 1] : null;

  // Estimate each fork's effective 5h capacity C_f and steady-state target B_f
  const caps = idleForks.map(f => {
    const maxJobs = clamp(f.max_jobs ?? 20, 1, 20);
    const eff = clamp(f.ewma_eff ?? 0.90, 0.50, 0.98);
    const cv = clamp(f.ewma_cv ?? 0.10, 0.03, 0.35);
    const same = f.ewma_campaign === camp && (f.ewma_samples || 0) > 0 && Number.isFinite(f.ewma_tasks_ch) && f.ewma_tasks_ch > 0;

    // Hardware projection for Sprint-1 of a new campaign
    const hwProj = (Number.isFinite(f.ewma_mnodes_cs) && f.ewma_mnodes_cs > 0 && nodesPerTask)
      ? (3.6e9 * f.ewma_mnodes_cs) / nodesPerTask
      : null;

    let rateCh;
    if (same) {
      const priorW = f.ewma_samples < 5 ? Math.pow(0.5, f.ewma_samples) : 0;
      const anchor = fleetPrior ?? hwProj ?? f.ewma_tasks_ch;
      rateCh = (1 - priorW) * f.ewma_tasks_ch + priorW * anchor;
    } else if (hwProj != null) {
      rateCh = hwProj * 0.85; // calibrated cold start
    } else if (fleetPrior != null) {
      rateCh = fleetPrior * 0.85;
    } else {
      rateCh = null; // Sprint 1 of campaign with zero history -> fall back to proportional share
    }

    const effCoreH = maxJobs * CORES_PER_VM * SOFT_LIMIT_H * eff;
    const targetFrac = clamp(1 / (1 + SAFETY_Z * cv), 0.78, 0.91);
    const cap5h = rateCh != null ? rateCh * effCoreH : null;
    const steady = cap5h != null ? Math.max(maxJobs, Math.round(cap5h * targetFrac)) : null;
    return { repo: f.repo, maxJobs, cap5h, steady };
  });

  // Fallback on very first sprint of brand-new campaign: proportional to max_jobs. A lone idle fork gets its share among
  // all active forks, and no more than bootstrapCap beyond that
  if (caps.every(c => c.cap5h == null)) {
    const sumJobs = caps.reduce((s, c) => s + c.maxJobs, 0);
    const allJobs = Math.max(sumJobs, allForks.reduce((s, f) => s + clamp(f.max_jobs ?? 20, 1, 20), 0));
    let left = remLen;
    const out = new Map();
    for (const c of caps) {
      if (left <= 0) { out.set(c.repo, 0); continue; }
      const share = Math.ceil((remLen * c.maxJobs) / Math.max(1, sumJobs));
      const fair = Math.ceil((remLen * c.maxJobs) / Math.max(1, allJobs));
      const want = Math.max(c.maxJobs, fair, Math.min(bootstrapCap, share));
      const alloc = Math.min(left, Math.max(1, want));
      out.set(c.repo, alloc);
      left -= alloc;
    }
    return out;
  }

  const totalCap5h = caps.reduce((s, c) => s + (c.cap5h ?? 0), 0);
  const endgame = remLen <= totalCap5h;

  const budgets = new Map();
  let left = remLen;
  for (let i = 0; i < caps.length; i++) {
    const c = caps[i];
    if (left <= 0) { budgets.set(c.repo, 0); continue; }
    let want;
    if (endgame) {
      want = i === caps.length - 1
        ? left
        : Math.ceil(remLen * ((c.cap5h ?? 0) / Math.max(1, totalCap5h)));
    } else {
      want = c.steady ?? Math.ceil(remLen / Math.max(allForks.length, caps.length));
    }
    const alloc = Math.min(left, Math.max(1, want));
    budgets.set(c.repo, alloc);
    left -= alloc;
  }
  return budgets;
}
