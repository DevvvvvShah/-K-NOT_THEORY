// The world in 3D: circuit, bridges, scenery, cars, sky. Plain WebGL 2, flat colours, one camera for every shot, so the
// picture can go from the whole circuit into a cockpit without a cut. Scenery grows out of the ground as the camera
// comes down. The road's colours come from Paint; boards, gantries and the words on the road carry the live figures.

import { NAVY, PAPAYA, SKY, WHITE, clamp, mix, rgb, size, hd } from './draw.js';
import { Mesh, place } from './mesh.js';
import { GROUND } from './crash.js';
import { bakeTerrain, LAND_F, REGION } from './terrain.js';
import { POINTS, SAMPLES, LENGTH, HALF, KERB, at, beside, clearance } from './track.js';
import { SIGNS, BOARDS, GANTRIES, ROAD_WORDS, BALLOONS, TREES, drawBoard, drawBeam, drawRoadWords, drawSign, drawPoster } from './scenery.js';
import { STAGE, FANS, person, plane, planeMesh } from './shenanigans.js';
import { signPost, headlights, chip, wing, wheel } from './shapes.js';
import { MOODS } from './moods.js';
import { TREFOIL } from './knot.js';

const INNER = 9;
const TINT = 128;                          // alpha that means: multiply by the car's colour

const SOLID_V = `#version 300 es
layout(location=0) in vec3 anchor; layout(location=1) in vec3 off; layout(location=2) in vec4 color;
uniform mat4 vp, model; uniform float grow; uniform vec3 eye; out vec4 c; out float d; out vec3 q;
void main(){ vec4 w = model * vec4(anchor + off * grow, 1.); c = color; q = w.xyz - eye; d = distance(w.xyz, eye); gl_Position = vp * w; }`;
const SOLID_F = `#version 300 es
precision highp float; in vec4 c; in float d; in vec3 q; uniform vec3 tint, haze, light; uniform float fog, thick, white; out vec4 o;
void main(){ vec4 k = c; if (abs(k.a - .502) < .01) k = vec4(k.rgb * tint, 1.); if (white > .01) { vec3 n = normalize(cross(dFdx(q), dFdy(q))); k.rgb = mix(k.rgb, vec3(.95, .97, 1.), white * smoothstep(.3, .75, abs(n.z))); } k.rgb = mix(k.rgb * light, haze, fog * clamp((d * thick - 500.) / 1500., 0., .85)); o = vec4(k.rgb * k.a, k.a); }`;
const IMAGE_V = `#version 300 es
layout(location=0) in vec3 anchor; layout(location=1) in vec3 off; layout(location=2) in vec2 uv;
uniform mat4 vp, model; uniform float grow; uniform vec3 eye; out vec2 t; out float d;
void main(){ vec4 w = model * vec4(anchor + off * grow, 1.); t = uv; d = distance(w.xyz, eye); gl_Position = vp * w; }`;
const IMAGE_F = `#version 300 es
precision highp float; in vec2 t; in float d; uniform sampler2D img; uniform vec3 haze, light; uniform float fog, thick; out vec4 o;
void main(){ vec4 k = texture(img, t); if (k.a < .03) discard; k.rgb = mix(k.rgb * light, haze * k.a, fog * clamp((d * thick - 500.) / 1500., 0., .85)); o = k; }`;
const GROUND_V = `#version 300 es
layout(location=0) in vec3 anchor; uniform mat4 vp; uniform vec3 eye; out vec3 w;
void main(){ w = vec3(anchor.xy * 9000. + eye.xy, ${GROUND.toFixed(1)}); gl_Position = vp * vec4(w, 1.); }`;
const SKY_V = `#version 300 es
layout(location=0) in vec3 anchor; out vec2 p; void main(){ p = anchor.xy; gl_Position = vec4(anchor.xy, 1., 1.); }`;
const SKY_F = `#version 300 es
precision highp float; in vec2 p; uniform vec3 top, haze; uniform vec2 rise; out vec4 o;
void main(){ float h = p.y * rise.x + rise.y; o = vec4(mix(haze, top, clamp(h * 2.2, 0., 1.)), 1.); }`;

// Dots: snow, rain and sparks around the eye (mode 0), stars (1), and fireworks (2).
const DOTS_V = `#version 300 es
layout(location=0) in vec3 seed; uniform mat4 vp; uniform vec3 eye, v, at; uniform float t, size, px, span, reach; uniform int mode; out float a;
void main(){ vec3 w; float s = size * span; a = 1.;
 if (mode == 0) { vec3 B = vec3(260., 260., 130.) * span; w = mod(seed * B + v * span * t + vec3(sin(t + seed.x * 30.), cos(t * .8 + seed.y * 30.), 0.) * 3. * span - eye, B) - B * .5 + eye; if (w.z < 0.) a = 0.; }
 else if (mode == 1) { float h = seed.x * 6.2832, e = seed.y * 1.35 + .04; w = eye + vec3(cos(h) * cos(e), sin(h) * cos(e), sin(e)) * 5000.; a = .5 + .5 * sin(t * (1. + seed.z * 3.) + seed.x * 50.); s = 5. + 9. * seed.z * seed.z; }
 else { float h = seed.x * 6.2832, e = asin(seed.y * 2. - 1.), r = reach * (1. - exp(-t * 2.4)) * (.75 + .25 * seed.z); w = at + vec3(cos(h) * cos(e), sin(h) * cos(e), sin(e)) * r - vec3(0., 0., 9. * t * t) * min(1., reach / 62.); if (reach < 61.) w.z = max(w.z, at.z - 2.); a = clamp(1.7 - t * .8, 0., 1.); }
 gl_Position = vp * vec4(w, 1.); gl_PointSize = a <= 0. ? 0. : clamp(s * px / gl_Position.w, mode == 1 ? 1.4 : 1., 22.); }`;
const DOTS_F = `#version 300 es
precision highp float; in float a; uniform vec4 color; uniform float streak; out vec4 o;
void main(){ vec2 q = gl_PointCoord - .5; if (streak > .5 ? abs(q.x) > .09 : dot(q, q) > .25) discard; o = vec4(color.rgb, 1.) * color.a * a; }`;

/** Textured quads: anchor, offset, picture coordinates. */
class Pictures {
  constructor() { this.f = []; }
  quad(ps, [u0, v0, u1, v1], anchor = null) { const uv = [[u0, v1], [u1, v1], [u1, v0], [u0, v0]]; for (const i of [0, 1, 2, 0, 2, 3]) { const p = ps[i], a = anchor || p; this.f.push(...a, p[0] - a[0], p[1] - a[1], p[2] - a[2], ...uv[i]); } }
}

const IDENTITY = new Float32Array([1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]);
// ---- the picture book: one texture, one cell per board, beam, sign and road word
const BOOK = 2048, PAGE = 3072, SIGN = 200;
const SIGN_KINDS = [...new Set(SIGNS.map(s => s.kind)), 'pretzel'];
const CAPTION = 18;                       // poster cells: 0 to 17 for the fans, then one per place
/** Where a picture lives in the book: [x, y, w, h]. */
const cell = (kind, n) => ({
  board: [n % 5 * 402, Math.floor(n / 5) * 172, 400, 170], beam: [n % 2 * 1002, 1034 + Math.floor(n / 2) * 122, 1000, 120],
  road: [n % 5 * 402, 1524 + Math.floor(n / 5) * 202, 400, 200], sign: [404 + n * (SIGN + 2), 1728, SIGN, SIGN],
  poster: [n % 6 * 341, 1932 + Math.floor(n / 6) * 167, 330, 165],
}[kind]);
const uv = ([x, y, w, h]) => [(x + 1) / BOOK, (y + 1) / PAGE, (x + w - 1) / BOOK, (y + h - 1) / PAGE];

export class Scene {
  constructor(canvas) {
    this.cv = canvas; this.kpis = []; this.swap = 1; this.setMood('day', true); this.clock = 0; this.bursts = []; this.book = new Map(); this.W = 1; this.H = 1;
    canvas.addEventListener('webglcontextlost', e => { e.preventDefault(); this.ok = false; });
    canvas.addEventListener('webglcontextrestored', () => this._init());
    this._init();
  }

  _init() { try { this._build(); } catch (e) { this.ok = false; console.warn('The 3D view is not available:', e.message); } }
  _build() {
    const g = this.g = this.cv.getContext('webgl2', { antialias: true, alpha: false, powerPreference: 'high-performance' });
    this.ok = !!g; if (!g) return;
    const program = (v, f) => {
      const p = g.createProgram();
      for (const [type, src] of [[g.VERTEX_SHADER, v], [g.FRAGMENT_SHADER, f]]) { const s = g.createShader(type); g.shaderSource(s, src); g.compileShader(s); g.attachShader(p, s); }
      g.linkProgram(p); if (!g.getProgramParameter(p, g.LINK_STATUS)) throw new Error(g.getProgramInfoLog(p));
      const at_ = {}; for (let i = 0; i < g.getProgramParameter(p, g.ACTIVE_UNIFORMS); i++) { const n = g.getActiveUniform(p, i).name; at_[n] = g.getUniformLocation(p, n); }
      return { p, u: at_ };
    };
    this.solid = program(SOLID_V, SOLID_F); this.image = program(IMAGE_V, IMAGE_F); this.ground = program(GROUND_V, LAND_F); this.sky = program(SKY_V, SKY_F); this.dots = program(DOTS_V, DOTS_F);
    this.plain = this._upload(new Float32Array([-1, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0]), null, 6, [3]);
    this.cuts = []; const whole = (name, m) => this._keep(name, m);
    this.kept = {}; this.road = whole('road', this._roadMesh()); this.shadow = whole('shadow', this._shadowMesh()); this.props = whole('props', this._propMesh()); this.far = this._mesh(this._farMesh());
    this.carMesh = this._mesh(this._carMesh()); this.bareMesh = this._mesh(this._carMesh(true)); this.cubes = ['#ffd21f', PAPAYA, WHITE, '#4fe0b5', '#ff8ac2'].map(c => { const m = new Mesh(); m.box([0, 0, 0], 0, 1, 1, -1, 1, rgb(c)); return this._mesh(m); });
    this.knot = this._mesh(this._knotMesh());
    this.pictures = this._keep('pictures', this._pictureQuads(), 8); this.sprites = {}; SIGN_KINDS.forEach((k, n) => { this.sprites[k] = this._sprite(uv(cell('sign', n)), 1, 1); }); this.banner = this._sprite(uv(cell('beam', 6)), 1, .12);
    { const d = new Float32Array(900 * 3); for (let i = 0; i < d.length; i++) d[i] = Math.random(); this.seeds = this._upload(d, null, 900, [3]); }
    this._toys(); this._groups(); this._terrain();
    this.wake = { buf: g.createBuffer(), col: g.createBuffer() };
    this.tex = g.createTexture(); g.bindTexture(g.TEXTURE_2D, this.tex); g.pixelStorei(g.UNPACK_PREMULTIPLY_ALPHA_WEBGL, true);
    g.texImage2D(g.TEXTURE_2D, 0, g.RGBA, BOOK, PAGE, 0, g.RGBA, g.UNSIGNED_BYTE, null);
    g.texParameteri(g.TEXTURE_2D, g.TEXTURE_MIN_FILTER, g.LINEAR_MIPMAP_LINEAR); g.texParameteri(g.TEXTURE_2D, g.TEXTURE_WRAP_S, g.CLAMP_TO_EDGE); g.texParameteri(g.TEXTURE_2D, g.TEXTURE_WRAP_T, g.CLAMP_TO_EDGE);
    const aniso = g.getExtension('EXT_texture_filter_anisotropic'); if (aniso) g.texParameterf(g.TEXTURE_2D, aniso.TEXTURE_MAX_ANISOTROPY_EXT, 8);
    this.book.clear(); this._write(); this.painted = null;
    document.fonts?.ready.then(() => { this.book.clear(); this._write(); });
  }
  _upload(data, colors, count, sizes) {
    const g = this.g, vao = g.createVertexArray(), buf = g.createBuffer(), stride = sizes.reduce((a, b) => a + b) * 4; let col = null;
    g.bindVertexArray(vao); g.bindBuffer(g.ARRAY_BUFFER, buf); g.bufferData(g.ARRAY_BUFFER, data, g.STATIC_DRAW);
    sizes.reduce((o, n, i) => { g.enableVertexAttribArray(i); g.vertexAttribPointer(i, n, g.FLOAT, false, stride, o); return o + n * 4; }, 0);
    if (colors) { col = g.createBuffer(); g.bindBuffer(g.ARRAY_BUFFER, col); g.bufferData(g.ARRAY_BUFFER, colors, g.DYNAMIC_DRAW); g.enableVertexAttribArray(2); g.vertexAttribPointer(2, 4, g.UNSIGNED_BYTE, true, 0, 0); }
    g.bindVertexArray(null); return { vao, col, count, colors, buf };
  }
  _mesh(m) { return this._upload(new Float32Array(m.f), new Uint8Array(m.c), m.f.length / 6, [3, 3]); }
  /** Upload, and keep the numbers: parts of these meshes can move (see `cuts`). */
  _keep(name, m, stride = 6) { const q = stride === 8 ? this._images(m) : this._mesh(m); this.kept[name] = { f: new Float32Array(m.f), stride, buf: q.buf }; return q; }
  _images(p) { return this._upload(new Float32Array(p.f), null, p.f.length / 8, [3, 3, 2]); }
  _sprite(t, w, h) { const p = new Pictures(); p.quad([[0, -w, -h], [0, w, -h], [0, w, h], [0, -w, h]], t); return this._images(p); }

  // ---- geometry
  _roadMesh() {
    const m = new Mesh(), P = []; this.innerAt = [];
    for (let i = 0; i <= SAMPLES; i++) P.push(at(i / SAMPLES * LENGTH));
    const p = (i, o, dz = 0) => { const [x, y, h, z] = P[i]; return [x - Math.sin(h) * o, y + Math.cos(h) * o, z + dz]; };
    const W = HALF + KERB, navy = rgb('#16234a'), white = rgb(WHITE), papaya = rgb(PAPAYA), deck = rgb('#2b3b6d');
    for (let i = 0; i < SAMPLES; i++) {
      const j = i + 1, strip = (a, b, c, dz = 0) => m.quad(p(i, a, dz), p(j, a, dz), p(j, b, dz), p(i, b, dz), c), kerb = Math.floor(i / 3) % 2 ? white : papaya;
      const from = m.f.length / 6; this.innerAt.push(m.c.length); strip(-INNER, INNER, white);
      strip(-HALF, -INNER, navy); strip(INNER, HALF, navy); strip(-W, -HALF, kerb); strip(HALF, W, kerb);
      const z = Math.max(P[i][3], P[j][3]);
      if (z > .8) {                                                 // a floating road: sides, underside, rails
        for (const s of [-1, 1]) { m.quad(p(i, s * W), p(j, s * W), p(j, s * W, -2.6), p(i, s * W, -2.6), deck); }
        m.quad(p(i, -W, -2.6), p(j, -W, -2.6), p(j, W, -2.6), p(i, W, -2.6), rgb('#1b2850'));
      }
      if (z > 4) for (const s of [-1, 1]) { m.quad(p(i, s * (W + .3), 1.1), p(j, s * (W + .3), 1.1), p(j, s * (W + .3), 2.2), p(i, s * (W + .3), 2.2), white); if (i % 3 === 0) m.box(p(i, s * (W + .3)), P[i][2], .3, .3, 0, 2.2, navy); }
      if (z > 8) this.cuts.push({ kind: 'bridge', id: i, s: (i + .5) / SAMPLES * LENGTH, parts: [{ h: P[i][2], spans: [['road', from, m.f.length / 6]] }] });
    }
    for (let i = 0; i < SAMPLES; i += 13) {                          // piers, where no road runs below
      const [x, y, h, z] = P[i]; if (z < 5 || clearance(x, y, i / SAMPLES * LENGTH, 90) < 34) continue;
      m.box([x, y, 0], h, 1.6, 3.4, GROUND, z - 4.4, rgb('#e8eef5')); m.box([x, y, 0], h, 2, 13, z - 4.4, z - 2.6, rgb('#e8eef5'));
    }
    // chequered line
    for (let a = 0; a < 2; a++) for (let b = 0; b < 10; b++) { const o = -HALF + b * 3, q = (u, v) => { const [x, y, h, z] = at(u * 3.4); return [x - Math.sin(h) * v, y + Math.cos(h) * v, z + .12]; }; m.quad(q(a - 1, o), q(a, o), q(a, o + 3), q(a - 1, o + 3), (a + b) % 2 ? white : rgb(NAVY)); }
    return m;
  }
  _shadowMesh() {
    const m = new Mesh(), W = HALF + KERB, c = rgb(NAVY), lines = rgb('#7f9fc4');
    const p = (i, o) => { const [x, y, h, z] = at(i / SAMPLES * LENGTH), k = Math.max(0, z); return [x - Math.sin(h) * o + k * .75, y + Math.cos(h) * o + k * .9, .16]; };
    for (let i = 0; i < SAMPLES; i++) {
      const z = at(i / SAMPLES * LENGTH)[3];
      if (z > 3) m.quad(p(i, -W), p(i + 1, -W), p(i + 1, W), p(i, W), c, null, 58);
      const from = m.f.length / 6;
      if (i % 4 < 2) for (const o of [-INNER / 2, 0, INNER / 2]) { const q = (k, v) => { const [x, y, h, zz] = at(k / SAMPLES * LENGTH); return [x - Math.sin(h) * v, y + Math.cos(h) * v, zz + .1]; }; m.quad(q(i, o - .2), q(i + 1, o - .2), q(i + 1, o + .2), q(i, o + .2), lines, null, 110); }
      const cut = m.f.length / 6 > from && this.cuts.find(q => q.kind === 'bridge' && q.id === i); if (cut) cut.parts[0].spans.push(['shadow', from, m.f.length / 6]);
    }
    return m;
  }
  _propMesh() {
    const m = new Mesh(), navy = rgb(NAVY); let parts = [];
    const part = (h, build) => { const from = m.f.length / 6; build(); parts.push({ h, spans: [['props', from, m.f.length / 6]] }); }, group = (kind, id, s) => { this.cuts.push({ kind, id, s, parts }); parts = []; };
    TREES.forEach((t, n) => {
      const a = [t.x, t.y, GROUND];
      if (t.cubes) [[-4, 0, 0, PAPAYA], [4, 1, 0, WHITE], [0, 0, 7, '#ffd21f']].forEach(([dx, dy, dz, c]) => part(t.tone * 3, () => m.box([t.x + dx, t.y + dy, GROUND + dz], t.tone * 3, 3.4, 3.4, 0, 6.8, rgb(c), a)));
      else {
        part(0, () => m.box(a, 0, t.r * .13, t.r * .13, 0, t.r * 1.3, rgb('#7a5a3e'), a));
        part(0, () => m.ball([t.x, t.y, GROUND + t.r * 1.9], t.r * .95, t.r, rgb(t.tone < .5 ? '#2f8750' : '#3f9a5c'), a));
        part(0, () => m.ball([t.x + t.r * .3, t.y - t.r * .2, GROUND + t.r * 2.8], t.r * .62, t.r * .7, rgb(t.tone < .5 ? '#379459' : '#49a866'), a));
      }
      group('tree', n);
    });
    for (const b of BOARDS) {
      const a = [b.x, b.y, GROUND], ch = Math.cos(b.h), sh = Math.sin(b.h);
      part(b.h, () => m.box([b.x + ch * .8, b.y + sh * .8, b.z], b.h, .7, 20.8, 5.4, 23.4, navy, a));
      for (const s of [-13, 13]) part(b.h, () => m.box([b.x - sh * s + ch * .8, b.y + ch * s + sh * .8, 0], b.h, .6, .7, GROUND, b.z + 6, navy, a));
      group('board', b.n, b.s);
    }
    for (const q of GANTRIES) {
      const [x, y, h, z] = at(q.s), a = [x, y, z]; part(h, () => m.box([x + Math.cos(h) * .8, y + Math.sin(h) * .8, z], h, .7, 21, 18, 24.2, navy, a));
      for (const s of [-1, 1]) { const [px, py] = beside(q.s, s * 20.3); part(h, () => m.box([px, py, 0], h, .8, .8, GROUND, z + 24.6, navy, a)); }
      group('gantry', q.n, q.s);
    }
    return m;
  }
  _farMesh() {                                                       // hills and clouds, around the eye
    const m = new Mesh();
    for (const [r, amp, n, c] of [[3300, 330, 5, '#a9d3d6'], [2900, 190, 9, '#83bda6']]) for (let i = 0; i < 96; i++) {
      const p = k => { const a = k / 96 * 2 * Math.PI; return [Math.cos(a) * r, Math.sin(a) * r, amp * (.5 + .3 * Math.sin(a * n) + .2 * Math.sin(a * n * 2 + 1))]; }, a = p(i), b = p(i + 1);
      m.quad([a[0], a[1], -40], [b[0], b[1], -40], b, a, rgb(c));
    }
    for (let i = 0; i < 11; i++) {
      const a = i / 11 * 2 * Math.PI + (i % 3) * .1, z = 620 + (i * 53 % 7) * 95, k = 58 + (i % 4) * 20, X = Math.cos(a) * 3100, Y = Math.sin(a) * 3100;
      for (const [u, v, q] of [[-1.7, -.3, .8], [0, 0, 1.25], [1.5, -.25, .95], [2.8, -.45, .6]]) for (let j = 0; j < 14; j++) { const e = w => [X - Math.sin(a) * (u + Math.cos(w / 14 * 6.2832) * q) * k, Y + Math.cos(a) * (u + Math.cos(w / 14 * 6.2832) * q) * k, z + (v + Math.sin(w / 14 * 6.2832) * q) * k]; m.tri([X - Math.sin(a) * u * k, Y + Math.cos(a) * u * k, z + v * k], e(j), e(j + 1), rgb('#f8fcff')); }
    }
    return m;
  }
  _carMesh(bare = false) {                                                       // nose along x, 14 long
    const m = new Mesh(), body = [255, 255, 255], black = rgb('#151b2e'), T = TINT;
    m.box([-.6, 0, 0], 0, 4.6, 1.25, .55, 2.1, body, null, T, .72, .92); m.box([5, 0, 0], 0, 1.9, .82, .7, 1.45, body, null, T, .4);
    for (const s of [-1, 1]) m.box([-1.4, s * 1.75, 0], 0, 2.3, .72, .5, 1.75, body, null, T, .7, .9);
    m.box([-3.3, 0, 0], 0, 2.1, .42, 2, 3.2, body, null, T, 1.6, .6); if (!bare) { m.box([6.4, 0, 0], 0, .62, 3.05, .42, .72, body, null, T); m.box([-6.1, 0, 0], 0, .55, 2.5, 2.9, 3.3, body, null, T); }
    for (const s of [-1, 1]) { if (!bare) { m.box([-6.1, s * 2.5, 0], 0, .8, .1, 1.5, 3.5, black); m.box([6.4, s * 3.05, 0], 0, .7, .08, .35, 1.2, black); } if (!bare || s > 0) m.wheel([-4.6, s * 2.55, 1.3], 0, 1.3, .75, black); if (!bare || s < 0) m.wheel([4, s * 2.5, 1.2], 0, 1.2, .62, black); }
    m.ball([-.3, 0, 2.55], .62, .7, rgb(WHITE)); m.box([.95, 0, 0], 0, .12, .1, 2, 3.25, rgb(NAVY)); for (const s of [-1, 1]) m.box([0, s * .82, 0], 0, 1.2, .1, 3.05, 3.3, rgb(NAVY));
    m.box([-6.75, 0, 0], 0, .08, .3, 1.2, 1.7, rgb('#ff2a36'));
    return m;
  }
  _knotMesh() {
    const m = new Mesh(), mid = [3.5, 3.5, .5], o = rgb(PAPAYA), pale = rgb('#ff9550');
    TREFOIL.forEach((p, i) => { const q = TREFOIL[(i + 1) % 24], c = p.map((v, k) => (v + q[k]) / 2 - mid[k]), d = q.map((v, k) => v - p[k]), hot = i % 2 ? o : pale; if (d[2]) m.box([c[0], c[1], c[2]], 0, .17, .17, -.67, .67, hot); else m.box([c[0], c[1], c[2]], Math.atan2(d[1], d[0]), .67, .17, -.17, .17, hot); });
    return m;
  }
  _pictureQuads() {
    const p = new Pictures(), panel = (x, y, z, h, w, z0, z1, t, a) => { const sh = Math.sin(h) * w, ch = Math.cos(h) * w; p.quad([[x + sh, y - ch, z + z0], [x - sh, y + ch, z + z0], [x - sh, y + ch, z + z1], [x + sh, y - ch, z + z1]], t, a); };
    // boards and beams carry their words on both sides
    const cut = (kind, id, build) => { const from = p.f.length / 8; build(); const q = this.cuts.find(c => c.kind === kind && c.id === id); if (q) q.parts[0].spans.push(['pictures', from, p.f.length / 8]); };
    for (const b of BOARDS) cut('board', b.n, () => { for (const k of [0, 1]) panel(b.x + Math.cos(b.h) * 1.7 * k, b.y + Math.sin(b.h) * 1.7 * k, b.z, b.h + Math.PI * k, 20, 6, 22.8, uv(cell('board', b.n)), [b.x, b.y, GROUND]); });
    for (const q of GANTRIES) cut('gantry', q.n, () => { const [x, y, h, z] = at(q.s); for (const k of [0, 1]) panel(x + Math.cos(h) * 1.7 * k, y + Math.sin(h) * 1.7 * k, z, h + Math.PI * k, 20.4, 18.6, 23.6, uv(cell('beam', q.n)), [x, y, z]); });
    SIGNS.forEach((s, n) => { const from = p.f.length / 8; panel(s.x, s.y, s.z, s.h, 11, 0, 22, uv(cell('sign', SIGN_KINDS.indexOf(s.kind))), [s.x, s.y, GROUND]); this.cuts.push({ kind: 'sign', id: n, s: s.s, parts: [{ h: s.h, spans: [['pictures', from, p.f.length / 8]] }] }); });
    for (const r of ROAD_WORDS) {                                    // stretched along the road, so that a driver reads it
      const [u0, v0, u1, v1] = uv(cell('road', r.n)), n = 12, q = (k, o) => { const [x, y, h, z] = at(r.s + k / n * 64); return [x - Math.sin(h) * o, y + Math.cos(h) * o, z + .13]; };
      for (let k = 0; k < n; k++) p.quad([q(k, -13), q(k, 13), q(k + 1, 13), q(k + 1, -13)], [u0, mix(v1, v0, (k + 1) / n), u1, mix(v1, v0, k / n)]);
    }
    return p;
  }

  /** The model a function of shapes.js builds, made once and kept. */
  model(f) { let m = this.models.get(f); if (!m) { const q = new Mesh(); f(q); m = this._mesh(q); this.models.set(f, m); } return m; }
  /** Fans, crowd and plane. The toys themselves are looked up in STAGE at every frame. */
  _toys() {
    this.models = new Map();
    const make = f => { const m = new Mesh(); f(m); return this._mesh(m); };
    this.crowd = Array.from({ length: 8 }, (_, k) => make(m => { for (let q = 0; q < 4; q++) for (let i = 0; i < 3; i++) if ((k * 7 + q * 3 + i) % 6) person(m, 4 + q * 5, -27 + k * 7.5 + i * 2.6 - 2, Math.PI, ['papaya', 'yellow', 'pink', 'mint', 'green', 'white'][(k * 3 + q + i * 2) % 6], 3 + q * 4); }));
    const placard = (p, x, y, z, h, n) => { const sh = Math.sin(h) * 6.6, ch = Math.cos(h) * 6.6; p.quad([[x + sh, y - ch, z], [x - sh, y + ch, z], [x - sh, y + ch, z + 6.6], [x + sh, y - ch, z + 6.6]], uv(cell('poster', n))); };
    this.fans = [0, 1, 2].map(k => {
      const m = new Mesh(), p = new Pictures(), z0 = q => q.z - .4;
      for (const f of FANS) if (f.n % 3 === k) { const parts = [], part = build => { const a = m.f.length / 6, b = p.f.length / 8; build(); parts.push({ h: f.h, spans: [['fans' + k, a, m.f.length / 6], ...(p.f.length / 8 > b ? [['signs' + k, b, p.f.length / 8]] : [])] }); };
        for (const o of [-2.6, 2.6]) part(() => person(m, f.x - Math.sin(f.h) * o, f.y + Math.cos(f.h) * o, f.h + Math.PI, f.shirt, z0(f)));
        part(() => { m.box([f.x + Math.cos(f.h) * .4, f.y + Math.sin(f.h) * .4, z0(f)], f.h, .15, .2, 5, 10, rgb('#7a5a3e')); m.box([f.x + Math.cos(f.h) * .35, f.y + Math.sin(f.h) * .35, z0(f)], f.h, .12, 6.6, 9, 15.6, rgb(NAVY)); placard(p, f.x, f.y, z0(f) + 9, f.h, f.n); }); this.cuts.push({ kind: 'fan', id: f.n, s: f.s, parts }); }
      return { mesh: this._keep('fans' + k, m), img: this._keep('signs' + k, p, 8) };
    });
    this.placards = Array.from({ length: 36 - CAPTION }, (_, i) => { const p = new Pictures(); placard(p, 0, 0, 4, 0, CAPTION + i); return this._images(p); });
    this.planeMesh = make(planeMesh); const b = new Pictures(), [u0, v0, u1, v1] = uv(cell('beam', 6)); b.quad([[-58, .3, -3], [-12, .3, -3], [-12, .3, 3], [-58, .3, 3]], [u1, v0, u0, v1]); b.quad([[-58, -.3, -3], [-12, -.3, -3], [-12, -.3, 3], [-58, -.3, 3]], [u0, v0, u1, v1]); this.towed = this._images(b);
  }
  /** What can break, with the middle and the size of every part. */
  _groups() {
    for (const g of this.cuts) for (const p of g.parts) {
      const c = Math.cos(p.h), s = Math.sin(p.h), lo = [1e9, 1e9, 1e9], hi = [-1e9, -1e9, -1e9];
      for (const [name, a, b] of p.spans) { const { f, stride } = this.kept[name]; for (let i = a * stride; i < b * stride; i += stride) { const x = f[i] + f[i + 3], y = f[i + 1] + f[i + 4], q = [x * c + y * s, y * c - x * s, f[i + 2] + f[i + 5]]; for (let k = 0; k < 3; k++) { lo[k] = Math.min(lo[k], q[k]); hi[k] = Math.max(hi[k], q[k]); } } }
      const m = lo.map((v, k) => (v + hi[k]) / 2); p.c = [m[0] * c - m[1] * s, m[0] * s + m[1] * c, m[2]]; p.box = { l: (hi[0] - lo[0]) / 2, w: (hi[1] - lo[1]) / 2, hz: (hi[2] - lo[2]) / 2 }; p.body = null;
    }
    this.breakables = this.cuts;
  }
  /** Write moved parts into their meshes; a part without a body goes back where it belongs. */
  move(parts) {
    const g = this.g; if (!this.ok) return;
    for (const p of new Set(parts)) for (const [name, a, b] of p.spans) {
      const { f, stride, buf } = this.kept[name], d = f.slice(a * stride, b * stride), q = p.body;
      if (q) {
        const M = place(0, 0, 0, p.h + q.a[0], 1, q.a[1], q.a[2]), c = Math.cos(p.h), s = Math.sin(p.h);
        for (let i = 0; i < d.length; i += stride) { const x = d[i] + d[i + 3] - p.c[0], y = d[i + 1] + d[i + 4] - p.c[1], z = d[i + 2] + d[i + 5] - p.c[2], u = x * c + y * s, v = y * c - x * s; for (let k = 0; k < 3; k++) { d[i + k] = q.p[k] + M[k] * u + M[4 + k] * v + M[8 + k] * z; d[i + 3 + k] = 0; } }
      }
      g.bindBuffer(g.ARRAY_BUFFER, buf); g.bufferSubData(g.ARRAY_BUFFER, a * stride * 4, d);
    }
  }
  _near(x, y) { if (this.lush && this.cam.dist > 500) return true; const dx = x - this.eye[0], dy = y - this.eye[1]; return dx * dx + dy * dy < 640000 && dx * this.f[0] + dy * this.f[1] > -60; }
  /** Where the caption of a toy stands: read first, then the toy comes. */
  _caption(o) { const [x, y, h, z] = beside(o.s - o.room - 46, o.d * 24.5); return place(x, y, z, h); }
  /** Draw toys: the solid ones, or the see-through ones (glow). */
  _play(u, draw, t, glow) {
    const g = this.g, K = this.grow * this.swap, put = (o, m, mesh) => { const B = this.crash?.bodies.has('toy:' + o.id) && this.crash.thing('toy:' + o.id, [o.x, o.y, o.z ?? GROUND, 0], 9); if (B) { const [dx, dy, dz, dh, tilt, k, roll = 0] = m, up = place(0, 0, 0, B[3], 1, B[5], B[6]), H = o.d ? o.h + o.d * Math.PI / 2 : o.h, c = Math.cos(H), s = Math.sin(H), q = [c * dx - s * dy, s * dx + c * dy, dz]; g.uniformMatrix4fv(u.model, false, place(...[0, 1, 2].map(i => B[i] + up[i] * q[0] + up[4 + i] * q[1] + up[8 + i] * q[2]), H + dh + B[3], k * K, tilt + B[5], roll + B[6])); draw(mesh); return; }
      const H = o.d ? o.h + o.d * Math.PI / 2 : o.h, c = Math.cos(H), s = Math.sin(H), [dx, dy, dz, dh, tilt, k, roll = 0] = m; g.uniformMatrix4fv(u.model, false, place(o.x + c * dx - s * dy, o.y + s * dx + c * dy, (o.z ?? GROUND) + dz, H + dh, k * K, tilt, roll)); draw(mesh); };
    const rest = [0, 0, 0, 0, 0, 1];
    for (const o of STAGE.on) {
      if (o.march) { if (glow) continue; const [x, y, z, h, tilt, k, roll] = o.march(t); if (this._near(x, y)) { g.uniformMatrix4fv(u.model, false, place(x, y, z, h, k * K, tilt, roll)); draw(this.model(o.make)); } continue; }
      if (!this._near(o.x, o.y)) continue;
      if (!!o.glow === glow) put(o, o.moves ? o.moves(t) : rest, this.model(o.make));
      if (glow) continue;
      if (o.rider) put(o, o.rider.moves(t), this.model(o.rider.make)); if (o.top) put(o, o.top.moves(t), this.model(o.top.make));
      if (o.sign && K > .98) { g.uniformMatrix4fv(u.model, false, this._caption(o)); draw(this.model(signPost)); }
      if (o.crowd) this.crowd.forEach((m, k) => put(o, [0, 0, Math.max(0, Math.sin(t * 2.4 - k * .75)) * 2.4, 0, 0, 1], m));
    }
    if (glow) return;
    if (this.grow > .98) this.fans.forEach((f, k) => { g.uniformMatrix4fv(u.model, false, place(0, 0, Math.abs(Math.sin(t * 3.4 + k * 1.1)) * 1.3, 0)); draw(f.mesh); });
    const [x, y, z, h] = plane(t); g.uniformMatrix4fv(u.model, false, place(x, y, z, h, this.grow)); draw(this.planeMesh);
  }

  /** The chart of the land, for HD. */
  _terrain() {
    const g = this.g, { data, W, H } = bakeTerrain(); this.chart = g.createTexture(); g.activeTexture(g.TEXTURE1); g.bindTexture(g.TEXTURE_2D, this.chart); g.pixelStorei(g.UNPACK_PREMULTIPLY_ALPHA_WEBGL, false);
    g.texImage2D(g.TEXTURE_2D, 0, g.RGBA, W, H, 0, g.RGBA, g.UNSIGNED_BYTE, data); g.generateMipmap(g.TEXTURE_2D); g.texParameteri(g.TEXTURE_2D, g.TEXTURE_MIN_FILTER, g.LINEAR_MIPMAP_LINEAR); g.texParameteri(g.TEXTURE_2D, g.TEXTURE_WRAP_S, g.CLAMP_TO_EDGE); g.texParameteri(g.TEXTURE_2D, g.TEXTURE_WRAP_T, g.CLAMP_TO_EDGE);
    g.activeTexture(g.TEXTURE0);
  }

  // ---- what changes
  /** Deal new toys. In HD they can be seen from above: they shrink away first and the new ones grow. */
  deal(recast) { if (this.lush) this.dealing = recast; else recast(); }
  /** Change the weather; `now` skips the change of light. */
  setMood(name, now = false) {
    const m = MOODS[name], full = { ...m, top: rgb(m.top), haze: rgb(m.haze), grass: rgb(m.grass), thick: m.thick || 1, party: m.party || 0, fallen: m.fall ? 1 : 0, sun: m.sun || 0, white: m.white || 0, damp: m.damp || 0, veil: m.veil || 0, float: m.float || 0 }; this.moodName = name; this.goal = full;
    if (now) this.mood = structuredClone(full); else if (m.fall) this.mood.fall = m.fall;
  }
  /** Let the light follow the mood; send up fireworks. */
  tick(dt) {
    const m = this.mood, q = this.goal, e = 1 - Math.exp(-dt * .9); this.clock += dt;
    this.lush = hd(); this.rich = clamp((this.rich ?? Number(this.lush)) + (this.lush ? dt : -dt) * 1.6, 0, 1);
    this.swap = clamp(this.swap + (this.dealing ? -dt : dt) * 1.7, 0, 1); if (this.dealing && !this.swap) { this.dealing(); this.dealing = null; }
    for (const k of ['top', 'haze', 'grass', 'light']) m[k] = m[k].map((v, i) => mix(v, q[k][i], e));
    for (const k of ['stars', 'dark', 'thick', 'party', 'fallen', 'sun', 'white', 'damp', 'veil', 'float']) m[k] = mix(m[k], q[k], e);
    for (const b of this.bursts) b.t += dt; this.bursts = this.bursts.filter(b => b.t < 2.2);
  }
  firework(x, y, z, color) { if (this.bursts.length < 7) this.bursts.push({ at: [x, y, z], color: rgb(color).map(v => v / 255), t: 0, reach: 62, size: 3.4 }); }
  /** A cloud of dust. */
  puff(x, y, z, color, reach) { if (this.bursts.length > 13) this.bursts.shift(); this.bursts.push({ at: [x, y, z], color: rgb(color).map(v => v / 255), t: 0, reach, size: 1.6 + reach * .07 }); }
  setKpis(kpis) { this.kpis = kpis; if (this.ok) this._write(); }
  /** Redraw the cells whose words changed. */
  _write() {
    const g = this.g, pad = this.pad ||= document.createElement('canvas'), k = n => this.kpis[n % Math.max(1, this.kpis.length)], line = q => (q ? `${q.big} ${q.small}` : 'PanDMONium'); let any = false;
    const put = (kind, n, key, draw) => {
      const [x, y, w, h] = cell(kind, n), id = kind + n; if (this.book.get(id) === key) return;
      this.book.set(id, key); pad.width = w; pad.height = h; const c = pad.getContext('2d'); draw(c, w, h);
      g.bindTexture(g.TEXTURE_2D, this.tex); g.texSubImage2D(g.TEXTURE_2D, 0, x, y, g.RGBA, g.UNSIGNED_BYTE, pad); any = true;
    };
    for (const b of BOARDS) put('board', b.n, JSON.stringify(k(b.n)) || '', (c, w, h) => drawBoard(c, w, h, k(b.n), b.n % 3));
    for (const q of GANTRIES) { const text = q.n ? line(k(q.n * 2 - 1)) : 'PanDMONium'; put('beam', q.n, text, (c, w, h) => drawBeam(c, w, h, text, !q.n)); }
    put('beam', 6, line(k(0)), (c, w, h) => { c.fillStyle = NAVY; c.fillRect(0, 0, w, h); drawBeam(c, w, h, line(k(0)), true); });
    for (const r of ROAD_WORDS) put('road', r.n, JSON.stringify(k(r.n * 2)) || '', (c, w, h) => drawRoadWords(c, w, h, k(r.n * 2)));
    STAGE.signs.forEach((text, n) => put('poster', n, text, (c, w, h) => drawPoster(c, w, h, text, n)));
    for (const o of STAGE.on) if (o.sign) put('poster', CAPTION + o.slot, o.sign, (c, w, h) => drawPoster(c, w, h, o.sign, o.slot));
    SIGN_KINDS.forEach((s, n) => put('sign', n, s, c => drawSign(c, SIGN, s)));
    if (any) { g.bindTexture(g.TEXTURE_2D, this.tex); g.generateMipmap(g.TEXTURE_2D); }
  }
  _paint(paint) {
    if (!paint.dirty && this.painted === paint) return;
    const g = this.g, c = this.road.colors; paint.dirty = false; this.painted = paint;
    for (let i = 0; i < SAMPLES; i++) { const [r, q, b] = rgb(paint.color((i + .5) / SAMPLES)), o = this.innerAt[i]; for (let k = 0; k < 6; k++) { c[o + k * 4] = r; c[o + k * 4 + 1] = q; c[o + k * 4 + 2] = b; } }
    g.bindBuffer(g.ARRAY_BUFFER, this.road.col); g.bufferSubData(g.ARRAY_BUFFER, 0, c);
  }

  // ---- camera: { t: [x, y, z] looked at, dist, yaw, down, focal (in picture heights), roll }
  look(cam) {
    const [W, H, d] = size(this.cv), cy = Math.cos(cam.yaw), sy = Math.sin(cam.yaw), cd = Math.cos(cam.down), sd = Math.sin(cam.down);
    const f = [cd * cy, cd * sy, -sd]; let r = [-sy, cy, 0], u = [f[1] * r[2] - f[2] * r[1], f[2] * r[0] - f[0] * r[2], f[0] * r[1] - f[1] * r[0]];
    if (cam.roll) { const c = Math.cos(cam.roll), s = Math.sin(cam.roll), r2 = r.map((v, i) => v * c + u[i] * s), u2 = u.map((v, i) => v * c - r[i] * s); r = r2; u = u2; }
    const eye = cam.t.map((v, i) => v - f[i] * cam.dist), near = clamp(cam.dist * .12, .8, 200), farther = 9000, sx = 2 * cam.focal * H / W, sz = 2 * cam.focal, a = (farther + near) / (farther - near), b = -2 * farther * near / (farther - near), lift = cam.lift || 0;
    const e = [r, u, f].map(v => -(v[0] * eye[0] + v[1] * eye[1] + v[2] * eye[2]));
    const m = new Float32Array(16);
    for (let i = 0; i < 3; i++) { m[i * 4] = r[i] * sx; m[i * 4 + 1] = u[i] * sz + f[i] * lift; m[i * 4 + 2] = f[i] * a; m[i * 4 + 3] = f[i]; }
    m[12] = e[0] * sx; m[13] = e[1] * sz + e[2] * lift; m[14] = e[2] * a + b; m[15] = e[2];
    Object.assign(this, { W, H, d, eye, f, r, u, vp: m, cam }); return this;
  }
  /** World to screen: [x, y, distance ahead, pixels per unit], or null behind the camera. */
  project(x, y, z) {
    const m = this.vp, w = m[3] * x + m[7] * y + m[11] * z + m[15]; if (w < .5) return null;
    return [(1 + (m[0] * x + m[4] * y + m[8] * z + m[12]) / w) / 2 * this.W, (1 - (m[1] * x + m[5] * y + m[9] * z + m[13]) / w) / 2 * this.H, w, this.cam.focal * this.H / w];
  }

  /** actors: { cars: [{x, y, z, h, tilt, roll, k, color, hidden, wake, racing}], things (see acts.js), debris, clock } */
  draw(paint, actors) {
    const g = this.g; if (!this.ok || !this.W || !this.H) return;
    this._paint(paint);
    const c = this.cam, near = clamp((760 - c.dist) / 420, 0, 1), close = near * near * (3 - 2 * near), grow = mix(close, 1, this.rich ?? 0), fog = close, three = h => rgb(h).map(v => v / 255), M = this.mood, haze = M.haze.map(v => v / 255), light = M.light.map(v => mix(1, v, grow)), bright = light.map(v => mix(v, 1, .5));
    this.grow = grow; this.close = close; if (this.cast !== STAGE.version) { this.cast = STAGE.version; this._write(); }
    g.viewport(0, 0, this.cv.width, this.cv.height); g.disable(g.BLEND); g.disable(g.DEPTH_TEST); g.depthMask(true); g.clear(g.DEPTH_BUFFER_BIT);
    const use = (p, set = {}) => { g.useProgram(p.p); const u = p.u; if (u.vp) g.uniformMatrix4fv(u.vp, false, this.vp); if (u.eye) g.uniform3fv(u.eye, this.eye); if (u.haze) g.uniform3fv(u.haze, haze); if (u.light) g.uniform3fv(u.light, set.light || light); if (u.thick) g.uniform1f(u.thick, M.thick); if (u.fog) g.uniform1f(u.fog, set.fog ?? fog); if (u.grow) g.uniform1f(u.grow, set.grow ?? grow); if (u.model) g.uniformMatrix4fv(u.model, false, set.model || IDENTITY); if (u.white) g.uniform1f(u.white, set.white ? M.white * grow : 0); return u; };
    const draw = m => { g.bindVertexArray(m.vao); g.drawArrays(g.TRIANGLES, 0, m.count); };

    let u = use(this.sky); g.uniform3fv(u.top, M.top.map(v => v / 255)); g.uniform2f(u.rise, .5 / c.focal, -Math.tan(c.down)); draw(this.plain);
    const dots = (mode, n, set) => { const q = use(this.dots); g.enable(g.BLEND); g.blendFunc(g.ONE, g.ONE_MINUS_SRC_ALPHA); g.uniform1i(q.mode, mode); g.uniform1f(q.px, c.focal * this.cv.height); g.uniform1f(q.t, set.t); g.uniform1f(q.size, set.size || 1); g.uniform1f(q.span, set.span || 1); g.uniform1f(q.reach, set.reach || 62); g.uniform1f(q.streak, set.streak || 0); g.uniform3fv(q.v, set.v || [0, 0, 0]); g.uniform3fv(q.at, set.at || [0, 0, 0]); g.uniform4fv(q.color, set.color); g.bindVertexArray(this.seeds.vao); g.drawArrays(g.POINTS, 0, n); g.disable(g.BLEND); };
    if (grow > 0 && M.stars > .03) dots(1, 420, { t: this.clock, color: [1, 1, .94, M.stars * grow] });
    if (grow > 0) { use(this.solid, { fog: 0, grow: 1, model: place(this.eye[0], this.eye[1], 0, 0, 1) }); draw(this.far); }
    g.enable(g.DEPTH_TEST); g.depthFunc(g.LEQUAL);
    u = use(this.ground); const s = three(SKY); g.uniform3f(u.base, ...s.map((v, i) => mix(v, M.grass[i] / 255, grow))); g.uniform1f(u.party, M.party > .2 ? 1 + Math.floor(this.clock * 2.1) : 0);
    g.uniform1i(u.map, 1); g.uniform4fv(u.region, REGION); g.uniform1f(u.rich, this.rich ?? 0); g.uniform1f(u.t, this.clock); for (const k of ['white', 'veil', 'damp', 'sun']) g.uniform1f(u[k], M[k]); g.uniform1f(u.moon, M.float); g.uniform1f(u.dark, M.dark); draw(this.plain);
    // the paint on the road is the news: from above it is lit even at night
    use(this.solid, { light: light.map(v => mix(mix(v, 1, .72), v, close)) }); draw(this.road); if (grow > 0) { use(this.solid, { white: true }); draw(this.props); } use(this.solid);
    g.enable(g.BLEND); g.blendFunc(g.ONE, g.ONE_MINUS_SRC_ALPHA); g.depthMask(false);
    draw(this.shadow); this._wake(actors.cars); g.depthMask(true);

    u = use(this.solid, { light: bright });
    for (const a of actors.cars) if (!a.hidden) { g.uniformMatrix4fv(u.model, false, place(a.x, a.y, a.z, a.h, a.k, a.tilt, a.roll || 0)); g.uniform3fv(u.tint, three(a.color)); draw(a.bare ? this.bareMesh : this.carMesh); }
    for (const o of actors.things) if (o.car) { const [x, y, z, h, k, tilt, roll] = o.at; g.uniformMatrix4fv(u.model, false, place(x, y, z, h, k, tilt, roll)); g.uniform3fv(u.tint, three(o.car)); draw(this.carMesh); }
      else if (!o.glow) { const [x, y, z, h, k = 1, tilt = 0, roll = 0] = o.at; g.uniformMatrix4fv(u.model, false, place(x, y, z, h, k * grow, tilt, roll)); draw(this.model(o.mesh)); }
    if (actors.bits?.length) { const kinds = { chip, wing, wheel }; for (const b of actors.bits) { const k = Math.min(1, (b.life - b.age) * 2) * (b.kind === 'chip' ? b.size : 1); g.uniformMatrix4fv(u.model, false, place(...b.p, b.a[0], k, b.a[1], b.a[2])); g.uniform3fv(u.tint, three(b.color)); draw(this.model(kinds[b.kind])); } }
    u = use(this.solid);
    const t = actors.clock;
    if (grow > 0) { use(this.solid, { white: true }); this._play(u, draw, t / 1000, false); g.depthMask(false); use(this.solid, { light: [1, 1, 1] }); this._play(u, draw, t / 1000, true);
      for (const o of actors.things) if (o.glow) { const [x, y, z, h, k = 1, tilt = 0, roll = 0] = o.at; g.uniformMatrix4fv(u.model, false, place(x, y, z, h, k * grow, tilt, roll)); draw(this.model(o.mesh)); }
      if (M.dark > .3) for (const a of actors.cars) if (a.racing && this._near(a.x, a.y)) { g.uniformMatrix4fv(u.model, false, place(a.x, a.y, a.z, a.h, Math.min(mix(4, 1.4, close), a.k), a.hidden ? 0 : a.tilt)); draw(this.model(headlights)); }
      g.depthMask(true); use(this.solid); }
    if (grow > 0) for (const b of BALLOONS) { g.uniformMatrix4fv(u.model, false, place(b.x, b.y, b.z + Math.sin(t / 1400 + b.x) * 3, t / 2600, 11 * grow)); draw(this.knot); }
    for (const p of actors.debris) if (p.kind === 'cube') { const m = place(p.x, p.y, p.z, p.spin, 1.15, p.spin * .7); g.uniformMatrix4fv(u.model, false, m); draw(this.cubes[p.n % 5]); }
      else if (p.kind === 'confetti') for (let i = 0; i < 7; i++) { g.uniformMatrix4fv(u.model, false, place(p.x + Math.cos(i * 2.4 + p.spin * .2) * 5, p.y + Math.sin(i * 2.4) * 5, p.z + Math.cos(i * 1.7) * 3, p.spin + i, .28, p.spin * 2 + i)); draw(this.cubes[(p.n + i) % 5]); }

    if (grow > 0) {
      const v = use(this.image, { light: bright }); g.bindTexture(g.TEXTURE_2D, this.tex); g.enable(g.CULL_FACE); draw(this.pictures);
      const face = (x, y, z, k) => { const f = this.f, r = this.r, w = this.u; return new Float32Array([-f[0] * k, -f[1] * k, -f[2] * k, 0, r[0] * k, r[1] * k, r[2] * k, 0, w[0] * k, w[1] * k, w[2] * k, 0, x, y, z, 1]); };
      g.uniform1f(v.grow, 1); if (grow > .98) { this.fans.forEach((f, k) => { g.uniformMatrix4fv(v.model, false, place(0, 0, Math.abs(Math.sin(t / 1000 * 3.4 + k * 1.1)) * 1.3, 0, 1)); draw(f.img); }); for (const o of STAGE.on) if (o.sign && this.swap > .98 && this._near(o.x, o.y)) { g.uniformMatrix4fv(v.model, false, this._caption(o)); draw(this.placards[o.slot]); } }
      g.disable(g.CULL_FACE);
      { const [x, y, z, h] = plane(t / 1000); g.uniformMatrix4fv(v.model, false, place(x, y, z, h, grow)); draw(this.towed); }
      for (const b of BALLOONS) { g.uniformMatrix4fv(v.model, false, face(b.x, b.y, b.z - 34, 34 * grow)); draw(this.banner); }
      for (const p of actors.debris) if (p.kind === 'pretzel') { const m = face(p.x, p.y, p.z, 3.4), a = Math.cos(p.spin * .5), b = Math.sin(p.spin * .5); for (let i = 0; i < 3; i++) { const x = m[4 + i], y = m[8 + i]; m[4 + i] = x * a + y * b; m[8 + i] = y * a - x * b; } g.uniformMatrix4fv(v.model, false, m); draw(this.sprites.pretzel); }
    }
    if (grow > .3) {
      g.depthMask(false);
      if (M.fallen > .05 && M.fall) dots(0, 900, { t: this.clock, span: Math.max(1, c.dist / 170 * (1 - close)), v: M.fall.v, size: M.fall.size * (M.fall.streak ? 5 : 1), streak: M.fall.streak, color: [...M.fall.color.slice(0, 3), M.fall.color[3] * M.fallen * grow] });
      for (const b of this.bursts) dots(2, b.reach > 60 ? 170 : 46, { t: b.t, at: b.at, size: b.size, reach: b.reach, color: [...b.color, b.reach > 60 ? 1 : .62] });
      g.depthMask(true);
    }
    g.bindVertexArray(null);
  }
  /** A ribbon over the last stretch each car drove. */
  _wake(cars) {
    const g = this.g, f = [], c = [];
    for (const a of cars) if (a.wake && !a.hidden && (this.cam.dist > 400 || Math.hypot(a.x - this.eye[0], a.y - this.eye[1]) < 420)) {
      const col = rgb(a.color), wide = 2.1 * a.k, n = 6, step = 11 * Math.max(1, a.k * .6), p = (i, s) => { const [x, y, h, z] = at(a.s - i * step); return [x - Math.sin(h) * (a.side + s), y + Math.cos(h) * (a.side + s), z + .2]; };
      for (let i = 0; i < n; i++) { const w0 = wide * (1 - i / n), w1 = wide * (1 - (i + 1) / n), al = 130 * (1 - i / n), bl = 130 * (1 - (i + 1) / n); for (const [q, w, e] of [[p(i, -w0), 0, al], [p(i, w0), 0, al], [p(i + 1, w1), 0, bl], [p(i, -w0), 0, al], [p(i + 1, w1), 0, bl], [p(i + 1, -w1), 0, bl]]) { f.push(...q, w, 0, 0); c.push(...col, e === TINT ? e + 2 : e); } }
    }
    if (!f.length) return;
    const w = this.wake;
    if (!w.vao) { w.vao = g.createVertexArray(); g.bindVertexArray(w.vao); g.bindBuffer(g.ARRAY_BUFFER, w.buf); g.enableVertexAttribArray(0); g.vertexAttribPointer(0, 3, g.FLOAT, false, 24, 0); g.enableVertexAttribArray(1); g.vertexAttribPointer(1, 3, g.FLOAT, false, 24, 12); g.bindBuffer(g.ARRAY_BUFFER, w.col); g.enableVertexAttribArray(2); g.vertexAttribPointer(2, 4, g.UNSIGNED_BYTE, true, 0, 0); }
    g.bindVertexArray(w.vao); g.bindBuffer(g.ARRAY_BUFFER, w.buf); g.bufferData(g.ARRAY_BUFFER, new Float32Array(f), g.DYNAMIC_DRAW); g.bindBuffer(g.ARRAY_BUFFER, w.col); g.bufferData(g.ARRAY_BUFFER, new Uint8Array(c), g.DYNAMIC_DRAW);
    g.drawArrays(g.TRIANGLES, 0, f.length / 6);
  }
}
