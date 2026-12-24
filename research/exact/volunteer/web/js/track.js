// The circuit, and the race on it. The road crosses itself three times, over and under in turn: it is a trefoil knot
// (tests/track.test.mjs checks that). Units: the road is 30 wide and a car 14 long. x runs right, y down, z up.
// A lap is a show: the pace of a car follows its run's measured node rate, not its progress.

import { mod, clamp, mix } from './draw.js';

export const SAMPLES = 1200, HALF = 15, KERB = 3;
const SCALE = 1.25;
const CORNERS = [
  [300, 528], [205, 560], [118, 590], [46, 540], [52, 440], [120, 390], [150, 318], [240, 282], [340, 290], [440, 246], [545, 262], [640, 300],
  [735, 262], [820, 190], [925, 205], [985, 300], [940, 400], [968, 500], [885, 575], [770, 535], [690, 570], [590, 520], [485, 428], [395, 385],
  [332, 300], [262, 215], [290, 110], [385, 50], [480, 92], [570, 48], [680, 75], [715, 170], [652, 260], [610, 350], [500, 420], [405, 498],
];
/** Height of the road by lap fraction. The bridges stand on 20; the road below them lies on 0. */
const HEIGHTS = [[0, 0], [.1, 3], [.165, 20], [.215, 20], [.262, 0], [.295, 0], [.43, 9], [.52, 4], [.575, 20], [.615, 20], [.642, 0], [.672, 0], [.78, 12], [.872, 20], [.905, 20], [.93, 0], [1, 0]];

function resample(path, n) {
  const acc = [0], m = path.length, out = [];
  for (let i = 0; i < m; i++) { const a = path[i], b = path[(i + 1) % m]; acc.push(acc[i] + Math.hypot(b[0] - a[0], b[1] - a[1])); }
  for (let i = 0, q = 0; i < n; i++) {
    const s = acc[m] * i / n;
    while (acc[q + 1] < s) q++;
    const t = (s - acc[q]) / (acc[q + 1] - acc[q] || 1), a = path[q], b = path[(q + 1) % m];
    out.push([mix(a[0], b[0], t), mix(a[1], b[1], t)]);
  }
  return [out, acc[m]];
}
function build() {
  const n = CORNERS.length, raw = [];
  for (let i = 0; i < n; i++) {                                     // Catmull-Rom through the corners
    const [a, b, c, d] = [0, 1, 2, 3].map(k => CORNERS[mod(i + k - 1, n)]);
    for (let j = 0; j < 20; j++) {
      const t = j / 20;
      raw.push([0, 1].map(k => SCALE * .5 * (2 * b[k] + (c[k] - a[k]) * t + (2 * a[k] - 5 * b[k] + 4 * c[k] - d[k]) * t * t + (3 * b[k] - a[k] - 3 * c[k] + d[k]) * t * t * t)));
    }
  }
  let [pts] = resample(raw, SAMPLES);
  for (let r = 0; r < 12; r++) pts = pts.map((p, i) => [0, 1].map(k => (pts[mod(i - 1, SAMPLES)][k] + 2 * p[k] + pts[mod(i + 1, SAMPLES)][k]) / 4));
  return resample(pts, SAMPLES);
}
const [FLAT, TOTAL] = build();
export const LENGTH = TOTAL;
function height(f) {
  const i = HEIGHTS.findIndex(h => h[0] > f), [a, u] = HEIGHTS[i - 1], [b, v] = HEIGHTS[i], t = (f - a) / (b - a);
  return u + (v - u) * (.5 - .5 * Math.cos(Math.PI * t));
}
/** SAMPLES + 1 points [x, y, z]; the last is the first. */
export const POINTS = [...FLAT, FLAT[0]].map((p, i) => [p[0], p[1], height((i % SAMPLES) / SAMPLES)]);
export const BOX = POINTS.reduce((b, p) => [Math.min(b[0], p[0]), Math.min(b[1], p[1]), Math.max(b[2], p[0]), Math.max(b[3], p[1])], [1e9, 1e9, -1e9, -1e9]);
const HEADING = FLAT.map((_, i) => { const a = FLAT[mod(i - 1, SAMPLES)], b = FLAT[mod(i + 1, SAMPLES)]; return Math.atan2(b[1] - a[1], b[0] - a[0]); });

export const turn = (a, b) => mod(b - a + Math.PI, 2 * Math.PI) - Math.PI;   // shortest way round
/** Centre line at distance s: [x, y, heading, z]. */
export function at(s) {
  const f = mod(s, LENGTH) / LENGTH * SAMPLES, i = Math.min(SAMPLES - 1, Math.floor(f)), t = f - i, a = POINTS[i], b = POINTS[i + 1], h = HEADING[i];
  return [mix(a[0], b[0], t), mix(a[1], b[1], t), h + turn(h, HEADING[(i + 1) % SAMPLES]) * t, mix(a[2], b[2], t)];
}
export const bend = s => turn(at(s - 14)[2], at(s + 14)[2]) / 28;            // curvature, right positive
export const slope = s => (at(s + 8)[3] - at(s - 8)[3]) / 16;
/** Point `side` units to the right of the centre line: [x, y, heading, z]. */
export function beside(s, side) { const [x, y, h, z] = at(s); return [x - Math.sin(h) * side, y + Math.cos(h) * side, h, z]; }
/** Distance from a point to the nearest road centre, leaving out the road within `skip` units of s. */
export function clearance(x, y, s = null, skip = 0) {
  let best = 1e9;
  for (let i = 0; i < SAMPLES; i += 4) {
    if (s !== null && Math.abs(mod(i / SAMPLES * LENGTH - s + LENGTH / 2, LENGTH) - LENGTH / 2) < skip) continue;
    best = Math.min(best, Math.hypot(POINTS[i][0] - x, POINTS[i][1] - y));
  }
  return best;
}

// Pace around the lap: brake for corners, accelerate out of them. The mean over a lap is 1.
const PACE = (() => {
  const n = 600, step = LENGTH / n;
  const v = Array.from({ length: n }, (_, i) => clamp(Math.sqrt(.0085 / Math.max(1e-5, Math.abs(bend(i * step)))), .55, 1.35));
  for (let r = 0; r < 2; r++) {
    for (let i = 0; i < n; i++) v[i] = Math.min(v[i], v[mod(i - 1, n)] + .016);
    for (let i = n - 1; i >= 0; i--) v[i] = Math.min(v[i], v[mod(i + 1, n)] + .034);
  }
  const mean = n / v.reduce((s, x) => s + 1 / x, 0);
  return v.map(x => x / mean);
})();
const pace = s => { const f = mod(s, LENGTH) / LENGTH * PACE.length, i = Math.floor(f); return mix(PACE[i], PACE[mod(i + 1, PACE.length)], f - i); };

export class Race {
  constructor() { this.cars = []; this.events = []; this.tempo = 1; }

  /** runs: [{id, owner, color, rate, racing, share, camp}]. A car keeps its place on the road between polls. */
  set(runs) {
    const rates = runs.filter(r => r.racing && r.rate > 0).map(r => r.rate).sort((a, b) => a - b), mid = rates[rates.length >> 1] || 1;
    this.cars = runs.map((r, i) => {
      const old = this.cars.find(c => c.id === r.id), base = ((i % 3) - 1) * 6.5;
      const lap = clamp(21 * Math.pow(mid / (r.rate || mid * .7), .3), 16, 28);         // seconds
      return Object.assign(old || { s: LENGTH * (.965 - i * .028), side: base, laps: 0, v: 0 }, r, { base, cruise: LENGTH / lap });
    });
  }
  get racing() { return this.cars.filter(c => c.racing); }
  get(id) { return this.cars.find(c => c.id === id); }

  /** tempo slows time down; a car's hold (0 to 1) slows that car. Cutscenes use both. */
  step(real) {
    const on = this.racing, dt = real * this.tempo;
    for (const c of on) {
      // Move off the line of a slower car ahead, then settle back.
      let want = c.base;
      for (const o of on) if (o !== c) { const gap = mod(o.s - c.s, LENGTH); if (gap < 80 && gap > 0 && Math.abs(o.side - want) < 7) want = o.side > 0 ? o.side - 9 : o.side + 9; }
      c.side += (want - c.side) * (1 - Math.exp(-dt * 2.4));
      c.grip = (c.grip ?? 1) + ((c.hold ?? 1) - (c.grip ?? 1)) * (1 - Math.exp(-dt * 5));
      const v = c.cruise * pace(c.s) * (c.grip < .004 ? 0 : c.grip), before = c.s;
      c.v = v; c.s += v * dt;
      for (const o of on) if (o !== c) {
        const was = mod(o.s - before + LENGTH / 2, LENGTH) - LENGTH / 2, is = mod(o.s - c.s + LENGTH / 2, LENGTH) - LENGTH / 2;
        if (was > 0 && was < 40 && is <= 0) this.events.push({ kind: 'pass', by: c, of: o });
      }
      if (c.s >= LENGTH) { c.s -= LENGTH; c.laps++; }
    }
    if (this.events.length > 12) this.events.splice(0, this.events.length - 12);
  }
  /** Where a car is: [x, y, heading, z]. A car that is not computing waits beside the start line. */
  place(c) {
    if (c.racing) return beside(c.s, c.side);
    return beside(LENGTH - 40 - this.cars.filter(x => !x.racing).indexOf(c) * 26, 32);
  }
  /** The two cars closest to each other on the road. */
  battle() {
    let best = null;
    for (const a of this.racing) for (const b of this.racing) if (a !== b) { const gap = mod(b.s - a.s, LENGTH); if (!best || gap < best.gap) best = { gap, lead: b, chase: a }; }
    return best;
  }
}
