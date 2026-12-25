// Collisions. Cars, cutscene actors and things left on the road are solid: what is hit flies, tumbles, lands and gets up
// again; what stands beside the road, and the bridges, come apart into their own pieces and mend a little later. The race
// itself is never disturbed: a car that is hit is thrown about its place on the track and returns to it.
//
// Every frame: step(dt, movers) finds hits and moves the bodies; `mesh`, `car` and `piece` bodies then say where to draw.
// A mover: { key, kind: 'car' | 'thing' | 'toy', x, y, z, h, box: { l, w, z0, z1 }, big?, friend?, loose?, pile?, ref }.
// Lengths are in road units (a car is 14 long), angles in radians. No WebGL in here, so that the tests can run it.

import { clamp, mix, mod } from './draw.js';
import { SAMPLES, LENGTH, HALF, KERB, POINTS, at } from './track.js';
import { Mesh, place } from './mesh.js';

export const GROUND = -.6;
const G = 74, PI = Math.PI, TAU = 2 * PI, { abs, max, min, hypot, sin, cos, exp, random } = Math;
const any = k => (random() - .5) * 2 * k, near = (a, step) => Math.round(a / step) * step;

// ---- the floor: the road where there is road, at the right level of a crossing, and the grass
const CELL = 40, grid = new Map();
for (let i = 0; i < SAMPLES; i += 2) { const p = POINTS[i]; for (let a = -1; a < 2; a++) for (let b = -1; b < 2; b++) { const k = (Math.floor(p[0] / CELL) + a) * 1000 + Math.floor(p[1] / CELL) + b; if (!grid.has(k)) grid.set(k, []); grid.get(k).push(p); } }
export function floorAt(x, y, z) {
  let best = GROUND;
  for (const p of grid.get(Math.floor(x / CELL) * 1000 + Math.floor(y / CELL)) || []) if (p[2] <= z + 3.5 && p[2] > best) { const dx = p[0] - x, dy = p[1] - y; if (dx * dx + dy * dy < (HALF + KERB) ** 2) best = p[2]; }
  return best;
}

// ---- how large a model is
const boxes = new Map();
export function boxOf(make) {
  let q = boxes.get(make); if (q) return q;
  const m = new Mesh(); make(m); const lo = [1e9, 1e9, 1e9], hi = [-1e9, -1e9, -1e9];
  for (let i = 0; i < m.f.length; i += 6) for (let k = 0; k < 3; k++) { const v = m.f[i + k] + m.f[i + k + 3]; lo[k] = min(lo[k], v); hi[k] = max(hi[k], v); }
  q = { l: (hi[0] - lo[0]) / 2, w: (hi[1] - lo[1]) / 2, z0: lo[2], z1: hi[2] }; boxes.set(make, q); return q;
}
export const CAR = { l: 7, w: 2.9, z0: 0, z1: 3.6 };

/** How far the middle of a turned box is from the floor it lies on. */
const support = (M, b) => abs(M[2]) * b.l + abs(M[6]) * b.w + abs(M[10]) * b.hz;

/** A thing in free flight: middle p, speed v, turned by a = [heading, tilt, roll]. */
class Body {
  constructor(p, v, w, box, a = [0, 0, 0]) { this.p = p.slice(); this.v = v; this.w = w; this.box = box; this.a = a.slice(); this.age = 0; this.still = false; this.hits = 0; }
  step(dt) {
    this.age += dt; if (this.still) return;
    this.v[2] -= G * dt; for (let k = 0; k < 3; k++) { this.p[k] += this.v[k] * dt; this.a[k] += this.w[k] * dt; }
    const M = place(0, 0, 0, this.a[0], 1, this.a[1], this.a[2]), low = floorAt(this.p[0], this.p[1], this.p[2]) + support(M, this.box);
    if (this.p[2] > low) return;
    this.p[2] = low;
    if (this.v[2] < -13) { this.v[2] *= -.4; this.v[0] *= .68; this.v[1] *= .68; this.w = this.w.map(v => v * .55); this.hits++; return; }
    this.v[2] = 0; const drag = exp(-dt * 3.2), lay = 1 - exp(-dt * 9); this.v[0] *= drag; this.v[1] *= drag; this.w = [this.w[0] * drag, 0, 0];
    for (const k of [1, 2]) this.a[k] += (near(this.a[k], PI / 2) - this.a[k]) * lay;                  // settle on a side
    if (hypot(this.v[0], this.v[1]) < .6 && abs(this.a[1] - near(this.a[1], PI / 2)) + abs(this.a[2] - near(this.a[2], PI / 2)) < .02) this.still = true;
  }
}
const smooth = u => { const q = clamp(u, 0, 1); return q * q * (3 - 2 * q); };
const round = a => near(a, TAU);                                      // the nearest way back to upright

export class Crash {
  /** puff(x, y, z, colour, reach): a cloud of dust; limit(): how many loose bits may fly. */
  constructor({ puff = () => {}, limit = () => 150 } = {}) { this.puff = puff; this.limit = limit; this.groups = []; this.reset(); }
  reset() { for (const q of this.wrecks?.keys() || []) for (const p of q.parts) p.body = null; this.last = new Map(); this.cars = new Map(); this.bodies = new Map(); this.wrecks = new Map(); this.bits = []; this.pairs = new Map(); this.news = []; this.gone = new Set(); this.jolt = 0; this.time = 0; this.gaps = []; this.fresh = []; }
  /** The things that can break: [{ kind, id, s?, parts: [{ c, h, box }] }], from the scene. */
  world(groups) {
    if (this.groups === groups) return; this.reset(); this.groups = groups;
    for (const g of groups) { const P = g.parts, e = p => max(p.box.l, p.box.w); g.x0 = min(...P.map(p => p.c[0] - e(p))); g.x1 = max(...P.map(p => p.c[0] + e(p))); g.y0 = min(...P.map(p => p.c[1] - e(p))); g.y1 = max(...P.map(p => p.c[1] + e(p))); }
    this.bridges = groups.filter(g => g.kind === 'bridge'); this.at = new Map(this.bridges.map(g => [g.id, g]));
  }

  /** One step. dt is stage time: slow motion slows the pieces too. eye: the camera, for the shaking. */
  step(dt, movers, eye = [0, 0, 0]) {
    this.eye = eye; this.time += dt; this.jolt *= exp(-dt * 5); this.fresh.length = 0; if (dt <= 0) return;
    const seen = new Set();
    for (const m of movers) {                                         // speed: how far it went since the last frame
      seen.add(m.key); const o = this.last.get(m.key), d = o && [m.x - o[0], m.y - o[1], m.z - o[2]];
      if (d && hypot(...d) < 40) m.v = d.map(q => q / dt); else { m.v = [0, 0, 0]; if (d && m.kind === 'thing') { this.bodies.delete(m.key); this.gone.delete(m.key); } }
      this.last.set(m.key, [m.x, m.y, m.z]); m.mass = m.box.l * m.box.w * (m.box.z1 - m.box.z0) * (m.kind === 'car' ? 1.6 : m.loose ? .16 : 1); m.free = this.bodies.has(m.key) || this.gone.has(m.key);
    }
    for (const k of this.last.keys()) if (!seen.has(k)) { this.last.delete(k); this.bodies.delete(k); this.gone.delete(k); this.cars.delete(k); }
    for (let i = 0; i < movers.length; i++) for (let j = i + 1; j < movers.length; j++) this._meet(movers[i], movers[j], movers);
    for (const m of movers) if (m.big && !m.free) this._smash(m);
    for (const [k, b] of this.cars) this._swing(b, dt, k);
    for (const b of this.bodies.values()) b.step(dt);
    for (const b of this.bits) b.step(dt); this.bits = this.bits.filter(b => b.age < b.life);
    this._mend(dt);
  }

  // ---- who meets whom
  _meet(a, b, all) {
    if (a.free || b.free || a.kind === 'toy' && b.kind === 'toy') return;
    if ((a.friend && b.kind === 'thing' && !b.loose) || (b.friend && a.kind === 'thing' && !a.loose)) return;
    if (a.kind === 'thing' && b.kind === 'thing' && a.loose === b.loose) return;                         // the cast knows its steps
    if ((a.kind === 'toy' && !b.big) || (b.kind === 'toy' && !a.big)) return;
    const dx = b.x - a.x, dy = b.y - a.y, d = hypot(dx, dy), ra = hypot(a.box.l, a.box.w), rb = hypot(b.box.l, b.box.w); if (d > ra + rb) return;
    if (a.z + a.box.z1 < b.z + b.box.z0 || b.z + b.box.z1 < a.z + a.box.z0) return;
    if (this._apart(a, b, dx, dy) || this._apart(b, a, -dx, -dy)) return;
    const key = a.key + '|' + b.key; if (this.time < (this.pairs.get(key) ?? -1)) return;
    const n = d > .01 ? [dx / d, dy / d] : [1, 0], rel = [a.v[0] - b.v[0], a.v[1] - b.v[1]], close = rel[0] * n[0] + rel[1] * n[1]; if (close < 5) return;
    this.pairs.set(key, this.time + (a.kind === 'car' && b.kind === 'car' ? 3 : .7)); const share = b.mass / (a.mass + b.mass);
    const away = q => { const e = [n[0] * .62 + rel[0] / (hypot(...rel) || 1) * .38, n[1] * .62 + rel[1] / (hypot(...rel) || 1) * .38]; return [e[0] * q, e[1] * q]; };
    const [px, py] = away(this._soft(close * 1.15 * (1 - share) * 1.5)), [qx, qy] = away(-this._soft(close * 1.15 * share * 1.5)), x = mix(a.x, b.x, ra / (ra + rb)), y = mix(a.y, b.y, ra / (ra + rb)), z = max(a.z, b.z) + 2;
    this._knock(b, [px, py], x, y, z, all); this._knock(a, [qx, qy], x, y, z, all);
    const car = a.kind === 'car' ? a : b.kind === 'car' ? b : null, hard = min(1, close / 130);
    this.scatter(x, y, z, 5 + Math.round(9 * hard), [n[0] * close * .2, n[1] * close * .2], a.kind === 'car' && b.kind === 'car' ? ['#ffd21f', '#ffffff', a.color, b.color] : ['#ffffff', '#ffd21f', (a.kind === 'car' ? a : b).color || '#c9ccd6'], .8);
    this.puff(x, y, z, '#e9e2d2', 5 + 7 * hard); this._shake(x, y, 1.2 + 2.4 * hard);
    this.news.push({ kind: a.kind === 'car' && b.kind === 'car' ? 'cars' : car ? 'hit' : 'things', car: car?.ref, other: car === a ? b.ref : a.ref, what: (car === a ? b : a).what, star: !!(a.friend || b.friend), hard });
    if (this.news.length > 12) this.news.shift();
  }
  /** Is b outside a, seen along the two axes of a? */
  _apart(a, b, dx, dy) {
    const c = cos(a.h), s = sin(a.h), f = abs(dx * c + dy * s), r = abs(dy * c - dx * s), g = (b.h || 0) - a.h, cg = abs(cos(g)), sg = abs(sin(g));
    return f > (a.box.l + b.box.l * cg + b.box.w * sg) * .94 || r > (a.box.w + b.box.l * sg + b.box.w * cg) * .94;
  }
  _soft(v) { const q = abs(v); return Math.sign(v) * 135 * (1 - exp(-q / 135)); }
  _shake(x, y, k) { const d = hypot(x - this.eye[0], y - this.eye[1]); this.jolt = min(5, this.jolt + k * clamp(1.5 - d / 210, 0, 1)); }

  /** Give a mover a push. Anything hit hard enough leaves its place. */
  _knock(m, push, x, y, z, all) {
    const q = hypot(...push); if (q < (m.kind === 'car' ? 7 : 4)) return;
    if (m.kind === 'car') {
      const c = cos(m.h), s = sin(m.h), b = this.cars.get(m.key) || { f: 0, r: 0, z: 0, vf: 0, vr: 0, vz: 0, a: [0, 0, 0], w: [0, 0, 0] }, k = min(1, q / 90);
      b.vf += clamp(push[0] * c + push[1] * s, -70, 70); b.vr += clamp(push[1] * c - push[0] * s, -46, 46) + any(9 * k); b.vz += 7 + 21 * k; b.w = [any(3 + 6 * k), any(5 * k), any(2 + 6 * k)]; this.cars.set(m.key, b);
      m.ref.grip = (m.ref.grip ?? 1) * (1 - .55 * k);
      if (q > 30 && !(m.ref.bare > this.time)) { m.ref.bare = this.time + 7; for (const [kind, f, r] of [['wing', 6.4, 0], ['wing', -6.1, 0], ['wheel', 4, 2.5], ['wheel', -4.6, -2.5]]) this._bit(kind, [m.x + c * f - s * r, m.y + s * f + c * r, m.z + 2], [m.v[0] * .45 + push[0] * .4 + any(26), m.v[1] * .45 + push[1] * .4 + any(26), 18 + random() * 24], kind === 'wing' ? m.color : '#151b2e', 1, 4.5, m.h); }
      return;
    }
    if (m.brittle) { this.gone.add(m.key); this.scatter(m.x, m.y, m.z + 5, 34, [push[0] * .6, push[1] * .6], m.brittle, 1.1, 9); }
    else {
      const k = min(1, q / 80), hz = (m.box.z1 - m.box.z0) / 2, mid = (m.box.z1 + m.box.z0) / 2;
      const b = new Body([m.x, m.y, m.z + mid], [push[0], push[1], (14 + 26 * k) * (.75 + random() * .5)], [any(5), -(2 + 7 * k) * (.6 + random() * .7) * Math.sign((push[0] * cos(m.h) + push[1] * sin(m.h)) || 1), any(5 * k)], { l: m.box.l, w: m.box.w, hz }, [m.h, m.tilt || 0, m.roll || 0]);
      b.mid = mid; this.bodies.set(m.key, b);
    }
    if (m.pile) for (const o of all) if (o.pile === m.pile && o !== m && !this.bodies.has(o.key) && !this.gone.has(o.key)) {      // the whole stack goes
      const dx = o.x - x, dy = o.y - y, d = hypot(dx, dy) || 1, k = clamp(1.25 - d / 46, .22, 1); if (o.z < 1 + floorAt(o.x, o.y, o.z + 1) && d > 13) continue;
      this._knock({ ...o, pile: null }, [push[0] * k * .7 + dx / d * 16 + any(10), push[1] * k * .7 + dy / d * 16 + any(10)], x, y, z, all);
    }
  }
  /** A car swings back to its place on the road. */
  _swing(b, dt, k) {
    b.vz -= G * dt; b.z += b.vz * dt; b.f += b.vf * dt; b.r += b.vr * dt; for (let i = 0; i < 3; i++) b.a[i] += b.w[i] * dt;
    if (b.z <= 0) { b.z = 0; b.vz = b.vz < -14 ? -b.vz * .38 : 0; const e = exp(-dt * 3); b.vf = (b.vf - b.f * 14 * dt) * e; b.vr = (b.vr - b.r * 16 * dt) * e; for (let i = 0; i < 3; i++) { b.w[i] *= exp(-dt * 6); b.a[i] += (round(b.a[i]) - b.a[i]) * (1 - exp(-dt * 7)); } }
    b.r = clamp(b.r, -24, 24); b.f = clamp(b.f, -40, 40);
    if (!b.z && !b.vz && abs(b.f) + abs(b.r) < .05 && abs(b.vf) + abs(b.vr) < .5 && b.a.every(v => abs(v - round(v)) < .01)) this.cars.delete(k);
  }

  // ---- what stands still breaks
  _smash(m) {
    const reach = hypot(m.box.l, m.box.w), top = m.z + m.box.z1, foot = m.z + m.box.z0, speed = hypot(...m.v); if (speed < 3) return;
    const r = min(m.box.l, m.box.w), e = m.v.map(v => v / speed);
    for (const g of this.groups) {
      if (this.wrecks.has(g) || m.x + reach < g.x0 || m.x - reach > g.x1 || m.y + reach < g.y0 || m.y - reach > g.y1) continue;
      const hit = g.parts.find(p => p.c[2] + p.box.hz > foot + .8 && p.c[2] - p.box.hz < top && this._touch(p, m.x, m.y, r)); if (!hit) continue;
      const v = min(75, 16 + speed * .75); this.wreck(g, (p) => { const dx = p.c[0] - m.x, dy = p.c[1] - m.y, d = hypot(dx, dy) || 1; return [e[0] * v * .75 + dx / d * v * .5 + any(8), e[1] * v * .75 + dy / d * v * .5 + any(8), 12 + random() * 20 + v * .2]; });
    }
  }
  _touch(p, x, y, r) { const c = cos(p.h), s = sin(p.h), dx = x - p.c[0], dy = y - p.c[1]; return hypot(max(0, abs(dx * c + dy * s) - p.box.l), max(0, abs(dy * c - dx * s) - p.box.w)) < r; }
  /** Take a group apart: speed(part) gives each piece its push. */
  wreck(g, speed) {
    if (this.wrecks.has(g)) return; const span = g.kind === 'bridge' ? 7.5 : 11; this.wrecks.set(g, { until: this.time + span + random() * 1.5, back: 0 });
    for (const p of g.parts) { const v = speed(p), tall = p.box.hz > 2 * p.box.l; p.body = new Body(p.c, v, [any(2.4), (tall ? 2.4 : 1.4) * (random() < .5 ? -1 : 1) * (.7 + random()), any(tall ? 1 : 3)], p.box); }
    const p = g.parts[0], n = { bridge: 3, gantry: 16, board: 12, tree: 9, fan: 5, sign: 7 }[g.kind] || 6, c = { bridge: ['#2b3b6d', '#ffffff', '#ff7a21'], gantry: ['#0e1a3c', '#ff7a21', '#ffffff'], board: ['#0e1a3c', '#ffffff'], tree: ['#2f8750', '#49a866', '#7a5a3e'], fan: ['#ffd21f', '#ffffff'], sign: ['#ffffff', '#d81e2c'] }[g.kind] || ['#ffffff'];
    this.scatter(p.c[0], p.c[1], p.c[2], n, [p.body.v[0] * .5, p.body.v[1] * .5], c, 1.3, max(3, p.box.w * .6)); if (g.kind !== 'bridge' || !(g.id % 4)) this.puff(p.c[0], p.c[1], p.c[2], '#dcd3c0', g.kind === 'tree' ? 12 : 20);
    this._shake(p.c[0], p.c[1], g.kind === 'bridge' ? .5 : 2);
    if (g.kind === 'bridge') { this._gaps(); for (const k of [-1, 1]) { const q = this.at.get(g.id + k); if (q && !this.wrecks.has(q) && random() < .5) this.wreck(q, b => speed(b).map(v => v * .5)); } }
    this.news.push({ kind: g.kind, hard: 1 }); if (this.news.length > 12) this.news.shift();
  }
  /** Knock down everything within r of a point. */
  blast(x, y, z, r, power = 60) {
    for (const g of this.groups) if (g.kind !== 'bridge') { const c = g.parts[0].c, d = hypot(c[0] - x, c[1] - y); if (d < r) this.wreck(g, p => { const dx = p.c[0] - x, dy = p.c[1] - y, e = hypot(dx, dy) || 1, k = power * (1.15 - d / r); return [dx / e * k + any(6), dy / e * k + any(6), 10 + k * .5]; }); }
    this.puff(x, y, z, '#efe6d6', r * .7); this._shake(x, y, 5);
  }
  _mend(dt) {
    let done = false;
    for (const [g, w] of this.wrecks) {
      if (this.time > w.until) w.back += dt / .85;
      for (const p of g.parts) { const b = p.body; if (!b) continue;
        if (w.back) { b.from ||= { p: b.p.slice(), a: b.a.slice() }; const u = smooth(w.back); for (let k = 0; k < 3; k++) { b.p[k] = mix(b.from.p[k], p.c[k], u); b.a[k] = mix(b.from.a[k], round(b.from.a[k]), u); } b.p[2] += sin(u * PI) * 6; } else if (b.still) continue; else b.step(dt);
        this.fresh.push(p); }
      if (w.back >= 1) { for (const p of g.parts) p.body = null; this.wrecks.delete(g); done = done || g.kind === 'bridge'; }
    }
    if (done) this._gaps();
  }
  /** Put everything back at once: nobody is looking. */
  repair() { for (const g of this.wrecks.keys()) for (const p of g.parts) { p.body = null; this.fresh.push(p); } this.wrecks.clear(); this.gaps = []; this.bodies.clear(); this.gone.clear(); this.bits = []; this.cars.clear(); }
  _gaps() {
    const s = [...this.wrecks.keys()].filter(g => g.kind === 'bridge').map(g => g.s).sort((a, b) => a - b); this.gaps = [];
    for (const q of s) { const g = this.gaps[this.gaps.length - 1]; if (g && q - g[1] < 30) g[1] = q; else this.gaps.push([q, q]); }
  }
  /** Cars jump over a hole in the road: [height, tilt] at distance s. */
  leap(s) {
    for (const [a, b] of this.gaps) { const half = (b - a) / 2 + 46, u = (mod(s - (a + b) / 2 + LENGTH / 2, LENGTH) - LENGTH / 2) / half; if (abs(u) < 1) { const top = 7 + (b - a) * .1; return [top * cos(u * PI / 2) ** 2, -Math.atan(top * PI / 2 / half * sin(u * PI))]; } }
    return null;
  }

  // ---- bits
  _bit(kind, p, v, color, size, life, h = 0) {
    const cap = this.limit(); while (this.bits.length >= cap) this.bits.shift();
    const box = kind === 'wing' ? { l: .7, w: 3, hz: .5 } : kind === 'wheel' ? { l: 1.3, w: .7, hz: 1.3 } : { l: size, w: size, hz: size }, b = new Body(p, v, [any(9), any(12), any(9)], box, [h, 0, 0]);
    this.bits.push(Object.assign(b, { kind, color, size, life }));
  }
  scatter(x, y, z, n, v, colors, size = 1, wide = 2) { for (let i = 0; i < n; i++) this._bit('chip', [x + any(wide), y + any(wide), z + random() * wide], [v[0] + any(30), v[1] + any(30), 10 + random() * 34], colors[Math.floor(random() * colors.length)] || '#ffffff', size * (.35 + random() * .6), 2.4 + random() * 2.2); }

  // ---- where to draw
  /** Move a posed car by its bump and over any gap. */
  car(o) {
    const g = o.racing && this.gaps.length ? this.leap(o.s) : null; if (g) { o.z += g[0]; o.tilt += g[1]; o.wake = false; }
    const b = this.cars.get('car:' + o.id); if (!b) return; const c = cos(o.h), s = sin(o.h);
    o.x += c * b.f - s * b.r; o.y += s * b.f + c * b.r; o.z += b.z; o.h += b.a[0]; o.tilt += b.a[1]; o.roll += b.a[2]; if (b.z > .4) o.wake = false;
  }
  /** Where a thing is drawn: its script, its flight, or the way back. `stay` seconds on the ground; null: broken to bits. */
  thing(key, at_, stay = 2.4) {
    if (this.gone.has(key)) return null; const b = this.bodies.get(key); if (!b) return at_;
    const [x, y, z, h, k = 1, tilt = 0, roll = 0] = at_, foot = (p, a) => { const M = place(0, 0, 0, a[0], 1, a[1], a[2]); return [p[0] - M[8] * b.mid, p[1] - M[9] * b.mid, p[2] - M[10] * b.mid]; };
    if (b.age < stay) return [...foot(b.p, b.a), b.a[0], k, b.a[1], b.a[2]];
    b.from ||= { p: foot(b.p, b.a), a: b.a.slice() }; const u = (b.age - stay) / .8; if (u >= 1) { this.bodies.delete(key); return at_; }
    const e = smooth(u), f = b.from; return [mix(f.p[0], x, e), mix(f.p[1], y, e), mix(f.p[2], z, e) + sin(e * PI) * 4, mix(f.a[0], h + round(f.a[0] - h), e), k, mix(f.a[1], tilt + round(f.a[1]), e), mix(f.a[2], roll + round(f.a[2]), e)];
  }
}
