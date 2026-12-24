// Pure liquid prefix-interval helpers for range mode (Layer 1: zero internal imports).

export const MAX_RANGE_INTERVALS = 64; // hard cap on intervals per range dispatch

export function parseRanges(raw) {
  const out = [];
  for (const item of raw || []) {
    if (Array.isArray(item) && item.length === 2) {
      const a = Number(item[0]), b = Number(item[1]);
      if (Number.isInteger(a) && Number.isInteger(b) && b > a) out.push([a, b]);
    } else if (typeof item === 'string' && item.includes(':')) {
      const [as, bs] = item.split(':');
      const a = Number(as), b = Number(bs);
      if (Number.isInteger(a) && Number.isInteger(b) && b > a) out.push([a, b]);
    }
  }
  out.sort((x, y) => x[0] - y[0] || x[1] - y[1]);
  const merged = [];
  for (const [a, b] of out) {
    if (merged.length && a <= merged[merged.length - 1][1]) {
      if (b > merged[merged.length - 1][1]) merged[merged.length - 1][1] = b;
    } else {
      merged.push([a, b]);
    }
  }
  return merged;
}

export function subtractRanges(base, sub) {
  const b = parseRanges(base);
  const s = parseRanges(sub);
  if (!b.length || !s.length) return b;
  const out = [];
  let j = 0;
  for (let [lo, hi] of b) {
    while (j < s.length && s[j][1] <= lo) j++;
    let k = j;
    while (k < s.length && s[k][0] < hi) {
      if (s[k][0] > lo) out.push([lo, s[k][0]]);
      lo = Math.max(lo, s[k][1]);
      if (lo >= hi) break;
      k++;
    }
    if (lo < hi) out.push([lo, hi]);
  }
  return out;
}

export function intersectRanges(a, b) {
  const pa = parseRanges(a);
  if (!pa.length) return [];
  const pb = parseRanges(b);
  if (!pb.length) return [];
  return subtractRanges(pa, subtractRanges(pa, pb));
}

export function rangeLen(ivs) {
  let s = 0;
  for (const [a, b] of ivs || []) {
    if (b > a) s += b - a;
  }
  return s;
}

/** Deterministically slice [startOffset, endOffset) in flattened task-index space out of `ivs`. */
export function sliceRangesByOffset(ivs, startOffset, endOffset) {
  const norm = parseRanges(ivs);
  const start = Math.max(0, Math.floor(Number(startOffset) || 0));
  const end = Math.max(start, Math.floor(Number(endOffset) || 0));
  if (end <= start || !norm.length) return [];
  const out = [];
  let pos = 0;
  for (const [lo, hi] of norm) {
    const len = hi - lo;
    if (pos + len <= start) {
      pos += len;
      continue;
    }
    if (pos >= end) break;
    const s = lo + Math.max(0, start - pos);
    const e = lo + Math.min(len, end - pos);
    if (e > s) out.push([s, e]);
    pos += len;
  }
  return out;
}

/** Hole-first range allocation: take small leftover holes whole (smallest first) before slicing
 *  large intervals, strictly capped at `maxSegments` intervals per dispatch. */
export function takeRanges(pool, want, maxSegments = MAX_RANGE_INTERVALS) {
  const norm = parseRanges(pool);
  let rem = Math.max(0, Math.floor(want));
  const cap = Math.max(1, Math.floor(maxSegments || MAX_RANGE_INTERVALS));
  const taken = [];
  const leftover = [];
  if (rem <= 0 || !norm.length) return { taken, rest: norm };

  const indexed = norm.map((iv, idx) => ({ lo: iv[0], hi: iv[1], len: iv[1] - iv[0], idx }));
  const consumed = new Set();
  for (const item of indexed.slice().sort((a, b) => a.len - b.len || a.lo - b.lo)) {
    if (taken.length >= cap || rem <= 0) break;
    if (item.len <= rem) {
      taken.push([item.lo, item.hi]);
      consumed.add(item.idx);
      rem -= item.len;
    }
  }
  for (const item of indexed) {
    if (consumed.has(item.idx)) continue;
    if (rem <= 0 || taken.length >= cap) {
      leftover.push([item.lo, item.hi]);
      continue;
    }
    const take = Math.min(rem, item.len);
    taken.push([item.lo, item.lo + take]);
    rem -= take;
    if (item.lo + take < item.hi) leftover.push([item.lo + take, item.hi]);
  }
  taken.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  leftover.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  return { taken, rest: leftover };
}

/** Second-run allocation (range_quorum 2): up to `want` tasks of the pending chunks [lo, hi, owner]
 *  whose first run was not by `owner`, leaving out the intervals in `excluded`.  The intervals taken
 *  are NOT merged across chunks: a run of the fork then ends where each chunk ends, so that its rows
 *  tile the chunk. */
export function takePending(pending, owner, excluded, want, maxSegments = MAX_RANGE_INTERVALS) {
  const me = String(owner || '').toLowerCase();
  const out = [];
  let used = parseRanges(excluded);
  let rem = Math.max(0, Math.floor(want));
  for (const p of Array.isArray(pending) ? pending : []) {
    if (!Array.isArray(p) || String(p[2] || '').toLowerCase() === me) continue;
    for (const [lo, hi] of subtractRanges(parseRanges([[p[0], p[1]]]), used)) {
      if (rem <= 0 || out.length >= maxSegments) return out;
      const end = Math.min(hi, lo + rem);
      out.push([lo, end]);
      used = parseRanges([...used, [lo, end]]);
      rem -= end - lo;
    }
  }
  return out;
}

/** Compute a `nBins`-bin coverage strip of [0, total) classifying each bin as:
 *  'verified' (green), 'live' (blue), or 'open' (amber hole). */
export function coverageBins(total, remaining, liveIvs = [], nBins = 100) {
  const T = Math.max(0, Number(total) || 0);
  if (T <= 0 || nBins <= 0) return [];
  const rem = parseRanges(remaining);
  const live = parseRanges(liveIvs);
  const free = subtractRanges(rem, live);
  const overlapLen = (ivs, a, b) => {
    let sum = 0;
    for (const [x, y] of ivs) {
      if (y <= a) continue;
      if (x >= b) break;
      sum += Math.min(b, y) - Math.max(a, x);
    }
    return sum;
  };
  const bins = [];
  for (let i = 0; i < nBins; i++) {
    const a = Math.floor((i * T) / nBins);
    const b = Math.max(a + 1, Math.floor(((i + 1) * T) / nBins));
    const span = Math.min(b, T) - a;
    if (span <= 0) {
      bins.push('verified');
      continue;
    }
    const oFree = overlapLen(free, a, Math.min(b, T));
    const oLive = overlapLen(live, a, Math.min(b, T));
    if (oFree > 0) bins.push('open');
    else if (oLive > 0) bins.push('live');
    else bins.push('verified');
  }
  return bins;
}
