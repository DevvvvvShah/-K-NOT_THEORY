// The land the circuit lies in: a chart of it, made once, and the shader that paints the ground from the chart in HD.
// The same land is seen from the air and from the road. SD keeps the plain ground.

import { clamp, mix } from './draw.js';
import { POINTS } from './track.js';
import { TREES, shore } from './scenery.js';

const W = 1024, H = 768, S = 4, w = W / S + 1, h = H / S + 1;
/** What the chart covers: x, y, width, height. */
export const REGION = [-360, -350, 2000, 1500];
const hash = (a, b) => { const q = Math.sin(a * 127.1 + b * 311.7) * 43758.5; return q - Math.floor(q); };
function noise(x, y) { const i = Math.floor(x), j = Math.floor(y), s = t => t * t * (3 - 2 * t), u = s(x - i), v = s(y - j); return mix(mix(hash(i, j), hash(i + 1, j), u), mix(hash(i, j + 1), hash(i + 1, j + 1), u), v); }

/** Four numbers a dot: distance to low road (0 to 80), distance to the shore (128 is the shore, more is water), slope, shade. */
export function bakeTerrain() {
  const out = new Uint8Array(W * H * 4), [X, Y, A, B] = REGION, sx = A / W, sy = B / H, wet = new Float32Array(w * h), hill = new Float32Array(w * h);
  const rise = (x, y) => noise(x / 210, y / 210) * 34 + noise(x / 74 + 9, y / 74) * 9;
  for (let j = 0; j < h; j++) for (let i = 0; i < w; i++) { const x = X + i * S * sx, y = Y + j * S * sy; wet[j * w + i] = shore(x, y); hill[j * w + i] = (rise(x - 9, y - 9) - rise(x + 9, y + 9)) * .11; }
  for (let j = 0; j < H; j++) for (let i = 0; i < W; i++) {
    const u = i / S, v = j / S, a = Math.floor(u), b = Math.floor(v), at = q => mix(mix(q[b * w + a], q[b * w + a + 1], u - a), mix(q[(b + 1) * w + a], q[(b + 1) * w + a + 1], u - a), v - b), o = (j * W + i) * 4;
    out[o] = 255; out[o + 1] = clamp(128 - at(wet) * 3, 0, 255); out[o + 2] = clamp(128 + at(hill) * 127, 0, 255); out[o + 3] = 255;
  }
  const R = Math.ceil(80 / sx);
  for (let n = 0; n < POINTS.length; n += 2) {
    const p = POINTS[n]; if (p[2] > 5) continue; const ci = Math.round((p[0] - X) / sx), cj = Math.round((p[1] - Y) / sy);
    for (let j = Math.max(0, cj - R); j < Math.min(H, cj + R); j++) for (let i = Math.max(0, ci - R); i < Math.min(W, ci + R); i++) { const d = Math.hypot(X + i * sx - p[0], Y + j * sy - p[1]) * 3.18, o = (j * W + i) * 4; if (d < out[o]) out[o] = d; }
  }
  for (const t of TREES) {                                            // shadows fall where those of the bridges fall
    const r = t.r * 1.05, x = t.x + t.r * .9, y = t.y + t.r * 1.05, ci = (x - X) / sx, cj = (y - Y) / sy, q = Math.ceil(r / sx) + 1;
    for (let j = Math.max(0, Math.floor(cj - q)); j < Math.min(H, cj + q); j++) for (let i = Math.max(0, Math.floor(ci - q)); i < Math.min(W, ci + q); i++) { const d = Math.hypot((i - ci) * sx, (j - cj) * sy), o = (j * W + i) * 4 + 3; out[o] = Math.min(out[o], 255 * clamp((d - r) / 2.4 + 1, 0, 1)); }
  }
  return { data: out, W, H };
}

export const LAND_F = `#version 300 es
precision highp float; in vec3 w; uniform vec3 base, haze, eye, light; uniform float grow, fog, thick, party; out vec4 o;
uniform sampler2D map; uniform vec4 region; uniform float rich, t, white, veil, moon, damp, dark, sun;
float hash(vec2 p){ return fract(sin(dot(p, vec2(127.1, 311.7))) * 43758.5); }
float noise(vec2 p){ vec2 i = floor(p), f = fract(p); f = f * f * (3. - 2. * f); return mix(mix(hash(i), hash(i + vec2(1., 0.)), f.x), mix(hash(i + vec2(0., 1.)), hash(i + 1.), f.x), f.y); }
vec3 land(vec2 p, float d, vec3 plain){
  vec4 q = texture(map, clamp((p - region.xy) / region.zw, .003, .997)); float road = q.r * 80., wet = q.g * 2. - 1., px = max(fwidth(p.x), fwidth(p.y));
  // fields, each with its own crop and rows; meadow in between
  mat2 turn = mat2(.94, .34, -.34, .94); vec2 f = turn * p + vec2(noise(p / 160.), noise(p / 160. + 7.)) * 26., size = vec2(190., 135.), c = floor(f / size), e = abs(fract(f / size) - .5) * size; float n = hash(c), far = smoothstep(34., 60., road);
  vec3 crop = n < .22 ? vec3(1.6, 1.06, .82) : n < .38 ? vec3(1.32, .78, .78) : n < .5 ? vec3(1.9, 1.18, .66) : n < .7 ? vec3(.74, .84, .86) : vec3(1.04, .98, .98);
  float dirn = hash(c + 3.) < .5 ? f.x : f.y, rows = sin(dirn * (n < .5 ? 1.05 : .42)) * smoothstep(3.2, .8, px), meadow = .88 + .2 * noise(p / 46.) + .1 * noise(p / 11.) * smoothstep(5., 1., px);
  vec3 k = plain * meadow; float field = far * (n < .7 ? 1. : .35);
  k = mix(k, plain * crop * (.95 + .07 * rows) * (.94 + .1 * noise(p / 90.)), field * (1. - moon));
  float hedge = smoothstep(4.5, 2., min(size.x * .5 - e.x, size.y * .5 - e.y)); k = mix(k, plain * vec3(.5, .66, .52), hedge * far * .85 * (1. - moon) * step(.25, noise(p / 8.) + .1));
  // mown stripes and gravel beside the road
  float mow = step(.5, fract((p.x + p.y * .35) / 40.)), lawn = 1. - smoothstep(30., 44., road); k = mix(k, plain * (1.03 - .09 * mow), lawn * .8);
  k = mix(k, vec3(.86, .8, .66) * (.93 + .1 * noise(p / 2.6)), smoothstep(26.5, 23., road) * .75 * (1. - moon));
  if (moon > .02) { vec2 g = floor(p / 120.), m = (g + .25 + .5 * vec2(hash(g), hash(g + 5.))) * 120.; float r = 10. + 38. * hash(g + 9.), a = length(p - m) / r; vec2 s = (p - m) / r; float ring = smoothstep(1.35, 1., a) * smoothstep(.72, .98, a), bowl = smoothstep(.98, .5, a); k *= 1. + moon * far * (ring * .24 * -(s.x + s.y) + ring * .1 - bowl * .16 + bowl * .16 * (s.x + s.y)); }
  k *= 1. + (q.b * 2. - 1.) * .3; k = mix(k, vec3(.93, .96, 1.) * (.94 + .1 * noise(p / 70.)) * (1. + (q.b * 2. - 1.) * .13 - .1 * hedge * far), white * .86);
  if (damp > .02) k = mix(k * (1. - .16 * damp), haze * .8, damp * .5 * smoothstep(.6, .74, noise(p / 24.) * .8 + noise(p / 7.) * .2) * smoothstep(2.4, 1., px) * step(20., road));
  // water
  float edge = max(fwidth(wet), .02), in_ = smoothstep(-edge, edge, wet), sand = smoothstep(-.17, -.05, wet); k = mix(k, mix(vec3(.88, .82, .62), vec3(.97), white), sand * .75 * (1. - moon));
  float wave = noise(p / vec2(15., 5.) + vec2(t * .35, t * .6)) * .6 + noise(p / vec2(6., 3.) - vec2(t * .5, 0.)) * .4; vec3 sea = mix(vec3(.14, .5, .66), vec3(.07, .33, .55), smoothstep(.05, .8, wet)); sea = mix(sea, haze, .16 + .22 * smoothstep(.56, .8, wave)); sea = mix(sea, vec3(.99), .5 * smoothstep(.12, .02, wet) * step(.35, wave));
  sea = mix(sea, vec3(.74, .87, .95) * (.93 + .09 * noise(p / 17.)), white * .9); sea = mix(sea, plain * .55, moon); k = mix(k, sea, in_);
  k *= mix(.66, 1., q.a);
  float cloud = noise(p / 260. + vec2(t * .02, t * .011)) * .65 + noise(p / 95. + vec2(t * .03, 0.)) * .35; k *= 1. - .24 * sun * smoothstep(.52, .66, cloud);
  k *= light; k += dark * vec3(1., .74, .4) * .34 * exp(-max(0., road - 18.) / 13.) * (1. - in_) * step(road, 79.);
  float fogs = noise(p / 170. + vec2(t * .03, 0.)) * .6 + noise(p / 60. - vec2(0., t * .04)) * .4; return mix(k, haze, veil * .85 * smoothstep(.36, .72, fogs));
}
void main(){
  float d = distance(w, eye), mow = step(.5, fract((w.x + w.y * .35) / 90.)); vec3 k = base * (1. - .055 * mow * grow * clamp(1.6 - d / 900., 0., 1.)) * light;
  if (rich > .01) k = mix(k, land(w.xy, d, base), rich);
  if (party > .01) { vec2 q = floor(w.xy / 34.); float n = fract(sin(dot(q, vec2(12.9, 78.2)) + floor(party) * 1.7) * 43758.5); k = mix(k, (n < .33 ? vec3(1., .54, .76) : n < .66 ? vec3(.31, .88, .71) : vec3(.48, .25, .95)) * light, .55 * grow * mix(clamp(1.4 - d / 420., 0., 1.), .7, rich * (1. - fog))); }
  o = vec4(mix(k, haze, fog * clamp((d * thick - 500.) / 1700., 0., 1.)), 1.);
}`;
