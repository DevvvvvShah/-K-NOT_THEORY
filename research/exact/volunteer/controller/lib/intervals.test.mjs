// Pure unit tests for lib/intervals.mjs: fragmentation, hole-first packing, max_intervals <= 64,
// accepted_ranges subtraction, and 100-bin coverage strip classification.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import {
  MAX_RANGE_INTERVALS,
  coverageBins,
  intersectRanges,
  parseRanges,
  rangeLen,
  subtractRanges,
  takeRanges,
} from './intervals.mjs';

test('parseRanges merges overlapping and adjacent intervals and ignores invalid tokens', () => {
  assert.deepEqual(
    parseRanges(['10:20', [5, 12], [20, 25], 'bad', [30, 30], [40, 35], '100:105']),
    [[5, 25], [100, 105]],
  );
});

test('subtractRanges and intersectRanges handle accepted_ranges CDN-lag subtraction', () => {
  const remaining = [[0, 1000]];
  const live = [[200, 400], [600, 800]];
  const accepted = [[0, 100], [350, 450]];
  const activeAcc = intersectRanges(accepted, remaining);
  assert.deepEqual(activeAcc, [[0, 100], [350, 450]]);
  const free = subtractRanges(subtractRanges(remaining, live), activeAcc);
  assert.deepEqual(free, [[100, 200], [450, 600], [800, 1000]]);
  // Once status.json catches up past 100, trimming drops [0, 100).
  assert.deepEqual(intersectRanges(accepted, [[100, 1000]]), [[350, 450]]);
});

test('takeRanges packs small leftover holes whole before slicing large intervals', () => {
  const pool = [[0, 500], [600, 610], [700, 705], [800, 820]];
  const { taken, rest } = takeRanges(pool, 40, 64);
  // Small holes [700,705] (5), [600,610] (10), [800,820] (20) = 35 taken whole, plus 5 sliced from [0,500].
  assert.deepEqual(taken, [[0, 5], [600, 610], [700, 705], [800, 820]]);
  assert.deepEqual(rest, [[5, 500]]);
  assert.equal(rangeLen(taken), 40);
  assert.equal(rangeLen(taken) + rangeLen(rest), rangeLen(pool));
});

test('takeRanges enforces hard max_intervals <= 64 cap on heavily fragmented pools', () => {
  const pool = Array.from({ length: 120 }, (_, i) => [i * 10, i * 10 + 5]);
  const { taken, rest } = takeRanges(pool, 10000);
  assert.equal(MAX_RANGE_INTERVALS, 64);
  assert.equal(taken.length, 64);
  assert.equal(rest.length, 56);
  assert.equal(rangeLen(taken) + rangeLen(rest), 600);
});

test('coverageBins produces 100 bins classified as verified, live, or open', () => {
  const bins = coverageBins(100, [[40, 100]], [[40, 70]], 100);
  assert.equal(bins.length, 100);
  assert.equal(bins.slice(0, 40).every(x => x === 'verified'), true);
  assert.equal(bins.slice(40, 70).every(x => x === 'live'), true);
  assert.equal(bins.slice(70, 100).every(x => x === 'open'), true);
});
