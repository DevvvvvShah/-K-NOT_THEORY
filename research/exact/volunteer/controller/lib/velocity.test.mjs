import test from 'node:test';
import assert from 'node:assert/strict';
import { budgetForkSlices, updateForkVelocity } from './velocity.mjs';

test('updateForkVelocity skips short/empty runs and initializes cleanly', () => {
  assert.equal(updateForkVelocity({}, 'N48', { tasks: 100, nodes: 1e9, core_s: 599 }), null);
  assert.equal(updateForkVelocity({}, 'N48', { tasks: 0, nodes: 1e9, core_s: 3600 }), null);

  const u = updateForkVelocity({}, 'N48', {
    tasks: 3600, nodes: 3.6e9, core_s: 3600, vm_cv: 0.08, mean_eff: 0.94,
  });
  assert.equal(u.ewma_campaign, 'N48');
  assert.equal(u.ewma_samples, 1);
  assert.ok(Math.abs(u.ewma_tasks_ch - 3600) < 1e-6);
  assert.ok(Math.abs(u.ewma_mnodes_cs - 1.0) < 1e-6);
  assert.ok(Math.abs(u.ewma_cv - (0.25 * 0.08 + 0.75 * 0.10)) < 1e-6);
  assert.ok(Math.abs(u.ewma_eff - (0.30 * 0.94 + 0.70 * 0.90)) < 1e-6);
});

test('updateForkVelocity Huber-clamps outliers and preserves mnodes across campaigns', () => {
  const prev = {
    ewma_campaign: 'N46', ewma_tasks_ch: 1000, ewma_mnodes_cs: 2.0,
    ewma_cv: 0.10, ewma_eff: 0.90, ewma_samples: 5,
  };
  // Huge 10x outlier on same campaign is clamped to 2.0x = 2000
  const same = updateForkVelocity(prev, 'N46', { tasks: 10000, nodes: 20e6 * 3600, core_s: 3600 });
  assert.ok(Math.abs(same.ewma_tasks_ch - (0.35 * 2000 + 0.65 * 1000)) < 1e-6);
  assert.ok(Math.abs(same.ewma_mnodes_cs - (0.35 * 4.0 + 0.65 * 2.0)) < 1e-6);
  assert.equal(same.ewma_samples, 6);

  // New campaign resets task velocity & samples but keeps hardware speed ewma_mnodes_cs
  const nextCamp = updateForkVelocity(prev, 'N48', { tasks: 100, nodes: 2.0e6 * 3600, core_s: 3600 });
  assert.equal(nextCamp.ewma_campaign, 'N48');
  assert.equal(nextCamp.ewma_samples, 1);
  assert.ok(Math.abs(nextCamp.ewma_tasks_ch - 100) < 1e-6);
  assert.ok(Math.abs(nextCamp.ewma_mnodes_cs - 2.0) < 1e-6);
});

test('budgetForkSlices handles cold-start, heterogeneity, hw projection, and endgame', () => {
  // Cold start with zero history -> proportional to max_jobs
  const cold = budgetForkSlices(
    [{ repo: 'a', max_jobs: 20 }, { repo: 'b', max_jobs: 10 }],
    'N48', 3000, { done: 0, total_nodes: 0 },
  );
  assert.equal(cold.get('a'), 2000);
  assert.equal(cold.get('b'), 1000);

  // Steady-state heterogeneity: EPYC-20 > Xeon-20 > Vol-8
  const forks = [
    { repo: 'epyc', max_jobs: 20, ewma_campaign: 'N48', ewma_tasks_ch: 180, ewma_cv: 0.06, ewma_eff: 0.94, ewma_samples: 8 },
    { repo: 'xeon', max_jobs: 20, ewma_campaign: 'N48', ewma_tasks_ch: 105, ewma_cv: 0.07, ewma_eff: 0.94, ewma_samples: 8 },
    { repo: 'vol8', max_jobs: 8, ewma_campaign: 'N48', ewma_tasks_ch: 175, ewma_cv: 0.06, ewma_eff: 0.92, ewma_samples: 8 },
  ];
  const steady = budgetForkSlices(forks, 'N48', 500000, { done: 50000, total_nodes: 1e11 });
  assert.ok(steady.get('epyc') > steady.get('xeon'));
  assert.ok(steady.get('xeon') > steady.get('vol8'));

  // Endgame: splits remaining proportionally to capacity and sums exactly to remLen
  const end = budgetForkSlices(forks, 'N48', 50000, { done: 300000, total_nodes: 1e12 });
  assert.equal(end.get('epyc') + end.get('xeon') + end.get('vol8'), 50000);
  assert.ok(end.get('epyc') > end.get('xeon'));

  // Cross-campaign hardware projection for fork with N46 history on N48 Sprint 1
  const hw = budgetForkSlices(
    [
      { repo: 'fast', max_jobs: 20, ewma_campaign: 'N46', ewma_mnodes_cs: 2.0, ewma_samples: 5 },
      { repo: 'slow', max_jobs: 20, ewma_campaign: 'N46', ewma_mnodes_cs: 1.0, ewma_samples: 5 },
    ],
    'N48', 500000, { done: 1000, total_nodes: 3.6e12 },
  );
  assert.ok(hw.get('fast') > hw.get('slow'));

  // P0-2: lone cold-start idle fork cannot hijack 300k pool; inherits fleetPrior from busy forks when available
  const loneCold = budgetForkSlices(
    [{ repo: 'newbie', max_jobs: 20 }],
    'N48', 300000, { done: 0, total_nodes: 0 },
    { allForks: [{ repo: 'newbie', max_jobs: 20 }, { repo: 'busy1', max_jobs: 20 }, { repo: 'busy2', max_jobs: 20 }] },
  );
  // its share among all active forks, with no 10k cap on the run: claims hand it out, and the first ones are capped
  assert.equal(loneCold.get('newbie'), 100000);

  const loneWithFleetPrior = budgetForkSlices(
    [{ repo: 'newbie', max_jobs: 20 }],
    'N48', 300000, { done: 10000, total_nodes: 1e12 },
    { allForks: [{ repo: 'newbie', max_jobs: 20 }, { repo: 'busy1', max_jobs: 20, ewma_campaign: 'N48', ewma_tasks_ch: 10 }] },
  );
  assert.ok(loneWithFleetPrior.get('newbie') < 10000 && loneWithFleetPrior.get('newbie') > 1000);

  // P1-3: NaN / Infinity rejected cleanly
  assert.equal(updateForkVelocity({}, 'N48', { tasks: Number.NaN, nodes: 1e9, core_s: 3600 }), null);
  assert.equal(updateForkVelocity({}, 'N48', { tasks: 100, nodes: 1e9, core_s: Number.POSITIVE_INFINITY }), null);
});
