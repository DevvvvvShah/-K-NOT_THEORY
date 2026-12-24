import test from 'node:test';
import assert from 'node:assert/strict';
import { updateForkVelocity } from './velocity.mjs';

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

test('updateForkVelocity rejects NaN and Infinity', () => {
  assert.equal(updateForkVelocity({}, 'N48', { tasks: Number.NaN, nodes: 1e9, core_s: 3600 }), null);
  assert.equal(updateForkVelocity({}, 'N48', { tasks: 100, nodes: 1e9, core_s: Number.POSITIVE_INFINITY }), null);
});
