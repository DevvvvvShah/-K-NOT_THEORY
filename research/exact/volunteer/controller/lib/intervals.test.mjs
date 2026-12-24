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
  sliceRangesByOffset,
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

test('sliceRangesByOffset partitions multi-interval ranges with zero overlap and full coverage', () => {
  const ivs = [[10, 15], [100, 110], [200, 203]]; // lengths: 5, 10, 3 => total 18
  assert.deepEqual(sliceRangesByOffset(ivs, 0, 3), [[10, 13]]);
  assert.deepEqual(sliceRangesByOffset(ivs, 3, 7), [[13, 15], [100, 102]]);
  assert.deepEqual(sliceRangesByOffset(ivs, 7, 18), [[102, 110], [200, 203]]);
  assert.deepEqual(sliceRangesByOffset(ivs, 18, 25), []);
  assert.deepEqual(sliceRangesByOffset(ivs, 5, 5), []);
  // Stepping by 4 across the whole pool reconstructs ivs exactly with zero overlap.
  const all = [];
  for (let off = 0; off < 18; off += 4) {
    all.push(...sliceRangesByOffset(ivs, off, off + 4));
  }
  assert.equal(rangeLen(all), 18);
  assert.deepEqual(parseRanges(all), ivs);
});
