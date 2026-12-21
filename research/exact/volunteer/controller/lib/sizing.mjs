// Dynamic assignment sizing & part ordering helpers (Layer 1/2).

import { rows } from '../infra/db.mjs';

export const DEFAULT_TARGET_RUN_MIN = 300;
export const MAX_TARGET_RUN_MIN = 300;
export const DEFAULT_MAX_PARTS_PER_RUN = 2048;
export const HARD_MAX_PARTS_PER_RUN = 2048;
export const MAX_WUS_PER_RUN = 512;
export const CORES_PER_FORK = 80;
export const DEFAULT_RANGE_BOOTSTRAP_BUDGET = 10000;

export function partsOf(c, wus) {
  const out = [];
  for (const w of wus) {
    for (let R = w * c.wu_size; R < Math.min(c.M, (w + 1) * c.wu_size); R++) out.push(R);
  }
  return out;
}

/** Parts sorted costliest-first by nearest-neighbor historical part timing. */
export function orderHint(parts, costs) {
  if (!costs || costs.length < 4 || parts.length < 2) return '';
  const est = R => {
    let lo = 0, hi = costs.length - 1;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (costs[mid][0] < R) lo = mid + 1;
      else hi = mid;
    }
    const a = costs[lo], b = costs[Math.max(0, lo - 1)];
    return Math.abs(a[0] - R) <= Math.abs(b[0] - R) ? a[1] : b[1];
  };
  return parts.map(R => [R, est(R)]).sort((x, y) => y[1] - x[1] || x[0] - y[0]).map(x => x[0]).join(',');
}

export function maxAssignmentWus(c, maxParts = HARD_MAX_PARTS_PER_RUN) {
  const size = Number(c && c.wu_size) >= 1 ? Number(c.wu_size) : 1;
  const cap = Math.max(1, Math.min(HARD_MAX_PARTS_PER_RUN, Math.floor(Number(maxParts) || HARD_MAX_PARTS_PER_RUN)));
  return Math.max(1, Math.min(Math.floor(cap / size), MAX_WUS_PER_RUN));
}

function medianOf(values) {
  const s = values.slice().sort((a, b) => a - b);
  const mid = Math.floor(s.length / 2);
  return s.length % 2 === 1 ? s[mid] : (s[mid - 1] + s[mid]) / 2;
}

export async function estimateAssignmentWus(env, campaign, wuSize, fallbackWus, targetMin, openWus, activeForks, maxParts = DEFAULT_MAX_PARTS_PER_RUN) {
  const size = Math.max(1, Number(wuSize) || 1);
  const effectiveMaxParts = Math.max(1, Math.min(HARD_MAX_PARTS_PER_RUN, Math.floor(Number(maxParts) || DEFAULT_MAX_PARTS_PER_RUN)));
  const maxWus = maxAssignmentWus({ wu_size: size }, effectiveMaxParts);
  const fb = Math.max(1, Math.min(maxWus, Math.floor(Number(fallbackWus) || 1)));
  const tMin = targetMin === undefined || targetMin === '' || targetMin === null ? DEFAULT_TARGET_RUN_MIN : Number(targetMin);
  const recentIds = (await rows(env, `SELECT id FROM assignments WHERE campaign = ? AND state IN ('done','running','collecting')
    ORDER BY created DESC LIMIT 3`, campaign)).map(x => x.id);
  const samples = [];
  for (const id of recentIds) {
    if (samples.length >= 40) break;
    const need = 40 - samples.length;
    const partRows = await rows(env, `SELECT seconds AS s FROM progress
      WHERE assignment = ? AND state = 'done' AND seconds > 0 LIMIT ?`, id, need);
    for (const r of partRows) {
      const v = Number(r.s);
      if (Number.isFinite(v) && v > 0) samples.push(v);
    }
  }
  const sampleCount = samples.length;
  const medSec = sampleCount > 0 ? Math.max(0.5, medianOf(samples)) : null;

  const nForks = Math.max(0, Number(activeForks) || 0);
  const nOpen = Math.max(0, Number(openWus) || 0);

  let mode;
  let desired;
  let targetParts = null;
  if (!(tMin > 0)) {
    mode = 'manual';
    desired = fb;
  } else if (sampleCount < 4) {
    mode = 'cold-start';
    const fair = nOpen > 0 ? Math.ceil(nOpen / Math.max(1, nForks)) : fb;
    desired = Math.max(1, Math.min(maxWus, fair));
  } else {
    mode = 'auto';
    targetParts = (tMin * 60 * CORES_PER_FORK) / medSec;
    desired = Math.max(1, Math.min(maxWus, Math.round(targetParts / size)));
  }

  if (nForks > 1 && nOpen > 0 && nOpen < desired * nForks) {
    desired = Math.max(1, Math.ceil(nOpen / nForks));
  }
  return {
    wus: desired,
    mode,
    medSec,
    sampleCount,
    maxParts: effectiveMaxParts,
    targetParts: targetParts === null ? null : Math.round(targetParts),
  };
}

/** Estimate a fork's 1.5x expected 5-hour task budget from recent completed range assignments. */
export async function estimateRangeBudget(env, campaign, repo) {
  const recent = await rows(env, `SELECT repo, created, finished, outcome FROM assignments
    WHERE campaign = ? AND state = 'done' AND finished IS NOT NULL ORDER BY finished DESC LIMIT 30`, campaign);
  const computeRate = list => {
    let tasks = 0, secs = 0;
    for (const row of list) {
      let out;
      try { out = JSON.parse(row.outcome || '{}'); } catch { continue; }
      const ta = Number(out.tasks_accepted) || 0;
      const dt = (Date.parse(row.finished) - Date.parse(row.created)) / 1000;
      if (ta > 0 && Number.isFinite(dt) && dt >= 60) {
        tasks += ta;
        secs += dt;
      }
    }
    return secs > 0 ? tasks / secs : null;
  };
  const repoRate = computeRate(recent.filter(r => String(r.repo).toLowerCase() === String(repo).toLowerCase()));
  const fleetRate = repoRate ?? computeRate(recent);
  if (!(fleetRate > 0)) return DEFAULT_RANGE_BOOTSTRAP_BUDGET;
  return Math.max(1, Math.ceil(fleetRate * 5 * 3600 * 1.5));
}
