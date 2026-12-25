// Building shapes from flat triangles, and placing them. No WebGL in here.

/** Collects flat-shaded triangles: anchor (stays), offset (grows), colour. */
export class Mesh {
  constructor() { this.f = []; this.c = []; }
  tri(a, b, c, color, anchor = null, alpha = 255) {
    for (const p of [a, b, c]) { if (anchor) this.f.push(...anchor, p[0] - anchor[0], p[1] - anchor[1], p[2] - anchor[2]); else this.f.push(p[0], p[1], p[2], 0, 0, 0); this.c.push(color[0], color[1], color[2], alpha); }
  }
  quad(a, b, c, d, color, anchor, alpha) { this.tri(a, b, c, color, anchor, alpha); this.tri(a, c, d, color, anchor, alpha); }
  /** A box around `o`, half sizes along heading h, across it, and from z0 to z1. `taper` narrows the front. */
  box(o, h, len, wide, z0, z1, color, anchor, alpha, taper = 1, topTaper = 1) {
    const ch = Math.cos(h), sh = Math.sin(h), p = (f, r, z, k) => { const w = r * wide * (f > 0 ? taper : 1) * k; return [o[0] + ch * f * len * k - sh * w, o[1] + sh * f * len * k + ch * w, o[2] + z]; };
    const lo = [p(1, 1, z0, 1), p(1, -1, z0, 1), p(-1, -1, z0, 1), p(-1, 1, z0, 1)], hi = [p(1, 1, z1, topTaper), p(1, -1, z1, topTaper), p(-1, -1, z1, topTaper), p(-1, 1, z1, topTaper)];
    this.quad(...hi, shade(color, 1), anchor, alpha); this.quad(...lo, shade(color, .55), anchor, alpha);
    for (let i = 0; i < 4; i++) { const j = (i + 1) % 4; this.quad(lo[i], lo[j], hi[j], hi[i], shade(color, [.9, .74, .82, .68][i]), anchor, alpha); }
  }
  /** A drum with its axis across heading h. */
  wheel(o, h, r, wide, color) {
    const n = 12, ch = Math.cos(h), sh = Math.sin(h), p = (i, s) => { const a = i / n * 2 * Math.PI, f = Math.cos(a) * r; return [o[0] + ch * f - sh * s * wide, o[1] + sh * f + ch * s * wide, o[2] + Math.sin(a) * r]; };
    for (let i = 0; i < n; i++) { this.quad(p(i, 1), p(i + 1, 1), p(i + 1, -1), p(i, -1), shade(color, .8 + .5 * Math.sin((i + .5) / n * 2 * Math.PI))); for (const s of [1, -1]) this.tri(p(0, s), p(i, s), p(i + 1, s), shade(color, 1.5)); }
  }
  /** A faceted ball. */
  ball(o, r, rz, color, anchor, alpha, n = 7) {
    const p = (i, j) => { const a = i / n * 2 * Math.PI + j * .4, b = (j / 4 - .5) * Math.PI; return [o[0] + Math.cos(a) * Math.cos(b) * r, o[1] + Math.sin(a) * Math.cos(b) * r, o[2] + Math.sin(b) * rz]; };
    for (let j = 0; j < 4; j++) for (let i = 0; i < n; i++) this.quad(p(i, j), p(i + 1, j), p(i + 1, j + 1), p(i, j + 1), shade(color, .72 + j * .1 + .05 * Math.cos(i / n * 2 * Math.PI - 1)), anchor, alpha);
  }
}
export const shade = (c, k) => c.map(v => Math.min(255, v * k));

/** Place, turn by heading, tilt along it, roll about it, and scale. */
export function place(x, y, z, h, k = 1, tilt = 0, roll = 0) {
  const c = Math.cos(h), s = Math.sin(h), ct = Math.cos(tilt), st = Math.sin(tilt), cr = Math.cos(roll) * k, sr = Math.sin(roll) * k, u = [-c * st, -s * st, ct];
  return new Float32Array([c * ct * k, s * ct * k, st * k, 0, -s * cr + u[0] * sr, c * cr + u[1] * sr, u[2] * sr, 0, u[0] * cr + s * sr, u[1] * cr - c * sr, u[2] * cr, 0, x, y, z, 1]);
}
