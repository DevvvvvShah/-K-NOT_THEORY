// Per-fork speed from the telemetry of collected runs (Layer 1).  It sizes the first claims of a run in a campaign
// that is already measured (callbacks.mjs, priorRate); the balance between forks does not depend on it.

const ALPHA_RATE = 0.35;
const ALPHA_VAR = 0.25;
const ALPHA_EFF = 0.30;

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
