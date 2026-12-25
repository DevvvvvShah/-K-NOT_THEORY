// The workshop: small flat-shaded models. Each one is a function that adds itself to a mesh `m` (see Mesh in scene.js),
// standing on (0, 0, 0), looking along x, z up. A car is 14 long.

import { NAVY, PAPAYA, WHITE, rgb } from './draw.js';
import { TREFOIL } from './knot.js';

const C = { grass: '#5aa866', pink: '#ff8ac2', yellow: '#ffd21f', black: '#1b2238', brown: '#7a5a3e', dough: '#d99a55', water: '#4fa9d8', grey: '#9fb0c4', stone: '#8d97a8', mint: '#4fe0b5', red: '#d81e2c', green: '#a6d400', leaf: '#2f8750', violet: '#7b3ff2', skin: '#e8b48c', white: WHITE, papaya: PAPAYA, navy: NAVY, sand: '#d9c48f' };
export const c = k => rgb(C[k] || k);
const TAU = Math.PI * 2, PI = Math.PI;

/** The same mesh seen from another place: moved to (x, y, z), turned by h, scaled by k. */
export function on(m, x, y, z = 0, h = 0, k = 1) {
  const ch = Math.cos(h) * k, sh = Math.sin(h) * k, r = q => [x + q[0] * ch - q[1] * sh, y + q[0] * sh + q[1] * ch, z + q[2] * k], o = Object.create(m);
  o.tri = (a, b, d, color, anchor, alpha) => m.tri(r(a), r(b), r(d), color, anchor, alpha); return o;
}
const bx = (m, x, y, z0, z1, l, w, color, taper = 1, top = 1, h = 0) => m.box([x, y, 0], h, l, w, z0, z1, c(color), null, 255, taper, top);
const bl = (m, x, y, z, r, rz, color, n = 7) => m.ball([x, y, z], r, rz, c(color), null, 255, n);
/** A ring. `flat` lies on the ground, otherwise it stands across y. */
export function torus(m, R, r, color, flat = false, n = 20, k = 8, warp = null) {
  const p = (i, j) => { const a = i / n * TAU, b = j / k * TAU, q = warp ? warp(a, b) : [(R + Math.cos(b) * r) * Math.cos(a), (R + Math.cos(b) * r) * Math.sin(a), Math.sin(b) * r]; return flat ? q : [q[0], -q[2], q[1]]; };
  for (let i = 0; i < n; i++) for (let j = 0; j < k; j++) m.quad(p(i, j), p(i + 1, j), p(i + 1, j + 1), p(i, j + 1), c(color).map(v => v * (.8 + .2 * Math.sin(j / k * TAU + .6))));
}
export function pond(m, r) { const n = 22, p = (i, q) => [Math.cos(i / n * TAU) * r * q * (1 + .09 * Math.sin(i * 1.9)), Math.sin(i / n * TAU) * r * q * .8, .25]; for (let i = 0; i < n; i++) { m.tri([0, 0, .3], p(i, 1), p(i + 1, 1), c('water')); m.quad(p(i, 1), p(i + 1, 1), p(i + 1, 1.1), p(i, 1.1), c('sand')); } }
export function ropeKnot(m, k, color) { TREFOIL.forEach((p, i) => { const q = TREFOIL[(i + 1) % 24], a = p.map((v, j) => ((v + q[j]) / 2 - [3.5, 3.5, -1.5][j]) * k), d = q.map((v, j) => v - p[j]); if (d[2]) m.box(a, 0, .2 * k, .2 * k, -.7 * k, .7 * k, c(color)); else m.box(a, Math.atan2(d[1], d[0]), .7 * k, .2 * k, -.2 * k, .2 * k, c(color)); }); }

// ---- people and animals
export function person(m, x, y, h, shirt, z = 0) { m.box([x, y, z], h, .8, 1.2, 0, 2.6, c('navy')); m.box([x, y, z], h, .9, 1.5, 2.6, 6, c(shirt)); m.ball([x, y, z + 7.2], 1.15, 1.25, c('skin')); }
export function cow(m) {
  bx(m, 0, 0, 3, 7, 4.4, 2, 'white'); bx(m, 1.2, .2, 4.4, 7.05, 1.4, 2.05, 'black'); bx(m, -2.6, -.2, 3.4, 5.6, 1, 2.05, 'black'); bx(m, 5.6, 0, 5.6, 8.4, 1.5, 1.2, 'white'); bx(m, 7, 0, 5.5, 7, .5, 1, 'pink');
  for (const s of [-1, 1]) { bx(m, 5.2, s * 1.1, 8.4, 9.6, .3, .3, 'dough'); bx(m, 6.4, s * 1.05, 7.2, 7.8, .3, .2, 'black'); } for (const [x, y] of [[3.4, 1.3], [3.4, -1.3], [-3.4, 1.3], [-3.4, -1.3]]) bx(m, x, y, 0, 3, .55, .55, 'black'); bx(m, -1.6, 0, 2.3, 3, .9, .8, 'pink');
}
export function chuteCow(m) { cow(m); const n = 10, p = (i, r, z) => [Math.cos(i / n * TAU) * r, Math.sin(i / n * TAU) * r, z]; for (let i = 0; i < n; i++) { m.quad(p(i, 9, 20), p(i + 1, 9, 20), p(i + 1, 5, 25), p(i, 5, 25), c(i % 2 ? 'papaya' : 'white')); m.tri(p(i, 5, 25), p(i + 1, 5, 25), [0, 0, 26.6], c(i % 2 ? 'papaya' : 'white')); if (i % 3 === 0) m.quad(p(i, 9, 20), p(i, 8.8, 20), [0, 0, 7], [0, .2, 7], c('navy')); } }
export function penguin(m) { bl(m, 0, 0, 3.2, 1.7, 3.1, 'black'); bx(m, 1.15, 0, 1.2, 4.6, .6, 1, 'white'); bx(m, 1.8, 0, 4.8, 5.3, .7, .4, 'papaya'); for (const s of [-1, 1]) { bx(m, .6, s * .8, 0, .4, .9, .5, 'papaya'); bx(m, 1.25, s * .55, 5.1, 5.6, .2, .18, 'white'); } }
export function duck(m, k = 1.5) { bl(m, 0, 0, 4 * k, 5.4 * k, 4 * k, 'yellow'); bx(m, -5.2 * k, 0, 4.6 * k, 7.6 * k, 1.6 * k, 1.8 * k, 'yellow'); bl(m, 3 * k, 0, 9.4 * k, 3 * k, 3 * k, 'yellow'); bx(m, 6.4 * k, 0, 8.2 * k, 9.4 * k, 1.5 * k, 1.5 * k, 'papaya', .6); for (const s of [-1, 1]) bx(m, 5 * k, s * 1.5 * k, 10 * k, 11 * k, .4 * k, .35 * k, 'black'); }
/** The duck around its own middle, for rolling. */
export const rollingDuck = m => duck(on(m, 0, 0, -9, 0, 1), 1.5);
export function snail(m) { bx(m, 0, 0, 0, 1.8, 7, 1.7, 'dough', .8); bl(m, -1.2, 0, 5, 4, 4.2, 'papaya'); bl(m, -1.2, 0, 5, 2.5, 4.6, 'yellow'); for (const s of [-1, 1]) { bx(m, 6, s * .8, 1.8, 5.4, .22, .22, 'dough'); bl(m, 6, s * .8, 5.6, .6, .6, 'black'); } }
export function rocketSnail(m) { snail(m); for (const s of [-1, 1]) { bx(m, -2, s * 4.6, 3, 6, 5, 1.3, 'red'); bx(m, 4.6, s * 4.6, 3.4, 5.6, 1.8, 1, 'white', .2); bx(m, -7.4, s * 4.6, 3.6, 5.4, .8, 1, 'navy'); } bx(m, 5.6, 0, 6, 7.4, .9, 1.6, 'navy'); }
export function flame(m) { for (const [r, l, k] of [[1.7, 11, 'papaya'], [1, 7, 'yellow']]) { const n = 7, p = i => [0, Math.cos(i / n * TAU) * r, Math.sin(i / n * TAU) * r]; for (let i = 0; i < n; i++) m.tri(p(i), p(i + 1), [-l, 0, 0], c(k)); } }
export function serpentHead(m) { bx(m, 0, 0, -3, 3, 7, 3.4, 'mint', .7); bx(m, -7, 0, -3, 8, 1.4, .4, 'leaf', 1, .3); for (const s of [-1, 1]) { bx(m, 2, s * 2.2, 2.6, 5, 1.1, .8, 'white'); bx(m, 2.9, s * 2.2, 3.2, 4.6, .4, .5, 'black'); } bx(m, 6, 0, -1.6, -1, 1.6, 2, 'red'); }
export function serpentPart(m) { bl(m, 0, 0, 0, 4.4, 4.4, 'mint', 8); bx(m, 0, 0, 3, 7.4, 1.6, .4, 'leaf', 1, .2); }
export function cat(m) { bx(m, 0, 0, 3, 7, 5, 2, 'papaya'); bx(m, 5.6, 0, 6, 10, 2, 2.2, 'papaya'); for (const s of [-1, 1]) { bx(m, 5.6, s * 1.4, 10, 12, .7, .6, 'papaya', 1, .1); bx(m, 7.6, s * .9, 8, 9, .2, .4, 'green'); for (const x of [3.6, -3.6]) bx(m, x, s * 1.3, 0, 3, .7, .6, 'white'); } bx(m, 7.8, 0, 7.2, 7.8, .3, .5, 'pink'); bx(m, -5.4, 0, 6, 13, .5, .5, 'papaya'); bx(m, 0, 0, 7, 7.1, 1, 2.05, 'white'); }
export const giantPenguin = m => { penguin(m); bx(m, 0, 0, 6.2, 6.6, 1.6, 1.6, 'navy'); bx(m, 0, 0, 6.6, 8, 1, 1, 'navy'); };
export function tuxCouple(m) { penguin(on(m, 0, -2.4)); penguin(on(m, 0, 2.4)); bx(m, 0, -2.4, 6.2, 8, .8, .8, 'navy'); bx(m, -.6, 2.4, 1, 6.6, 1.2, 1.9, 'white', 1, .4); }
export function troll(m) { bx(m, 0, 0, 0, 5, 2, 3.4, 'brown'); bx(m, 0, 0, 5, 13, 2.8, 4.4, 'leaf'); bx(m, .6, 0, 13, 18, 2.6, 3, 'leaf'); for (const s of [-1, 1]) { bx(m, 3.2, s * 1.4, 15.4, 16.6, .3, .6, 'yellow'); bx(m, 2, s * 5.6, 4, 12, 1.2, 1.2, 'leaf'); bx(m, .6, s * 3.6, 15, 17.4, .5, 1, 'leaf'); } bl(m, 3.8, 0, 14.6, .9, 1.1, 'leaf'); bx(m, 3.2, 0, 13.4, 14, .3, 1.8, 'white'); bx(m, 3.6, 5.6, 3, 21, .5, .5, 'brown'); bl(m, 3.6, 5.6, 21, 2, 2.6, 'brown'); }

// ---- machines and monuments
export function saucer(m) { m.ball([0, 0, 0], 15, 3.4, c('grey'), null, 255, 14); bl(m, 0, 0, 2.6, 6, 5, 'mint'); for (let i = 0; i < 8; i++) bl(m, Math.cos(i * .785) * 12, Math.sin(i * .785) * 12, -1.4, 1.1, 1.1, i % 2 ? 'yellow' : 'pink'); }
export const beam = (top, bottom, h, color = 'green', alpha = 60) => m => { for (let i = 0; i < 12; i++) { const p = (k, r, z) => [Math.cos(k / 12 * TAU) * r, Math.sin(k / 12 * TAU) * r, z]; m.quad(p(i, top, h), p(i + 1, top, h), p(i + 1, bottom, 0), p(i, bottom, 0), c(color), null, alpha); } };
export const tractorBeam = beam(5, 13, 46);
export function headlights(m) { for (const s of [-1, 1]) m.quad([7, s * 1.6 - .8, .3], [7, s * 1.6 + .8, .3], [62, s * 5 + 7, .3], [62, s * 5 - 7, .3], c('yellow'), null, 44); }
export function rocket(m) { const n = 12, p = (i, r, z) => [Math.cos(i / n * TAU) * r, Math.sin(i / n * TAU) * r, z]; for (let i = 0; i < n; i++) { const k = c('white').map(v => v * (.78 + .22 * Math.cos(i / n * TAU))); m.quad(p(i, 6, 6), p(i + 1, 6, 6), p(i + 1, 6, 44), p(i, 6, 44), k); m.tri(p(i, 6, 44), p(i + 1, 6, 44), [0, 0, 60], c(i % 2 ? 'papaya' : 'red')); m.quad(p(i, 4, 0), p(i + 1, 4, 0), p(i + 1, 6, 6), p(i, 6, 6), c('navy')); } for (let i = 0; i < 4; i++) m.box([Math.cos(i * PI / 2) * 9, Math.sin(i * PI / 2) * 9, 0], i * PI / 2, 4, .6, 0, 16, c('papaya'), null, 255, .8, .7); bl(m, 0, -5.6, 34, 2.2, 2.2, 'water'); }
export function flames(m) { on(m, 0, 0).ball([0, 0, -8], 5, 9, c('yellow')); bl(m, 0, 0, -14, 7.5, 12, 'papaya'); }
export function smoke(m) { for (const [x, y, r] of [[0, 0, 5], [4, 2, 4], [-4, 1, 4], [1, -4, 3.6]]) bl(m, x, y, r * .6, r, r * .8, '#eef3f8'); }
export function standingDough(m) { torus(m, 22, 7, 'dough', false, 28, 9); torus(on(m, 0, 0, 0), 22, 7.4, 'pink', false, 28, 9, (a, b) => { const r = 22 + Math.cos(b) * 7.35, drip = Math.sin(b) > -.1 + .25 * Math.sin(a * 5) ? 1 : 0; return drip ? [r * Math.cos(a), r * Math.sin(a), Math.sin(b) * 7.4] : [22 * Math.cos(a), 22 * Math.sin(a), 0]; }); }
export const plainRing = m => torus(m, 9, 1.7, 'white', false, 24, 7);
export function trebuchet(m) { for (const s of [-1, 1]) { bx(m, 0, s * 5, 0, 2, 14, 1, 'brown'); bx(m, 0, s * 5, 2, 24, 1.2, 1, 'brown', 1, .6); } bx(m, 0, 0, 22, 24, 1, 6, 'grey'); }
export function throwArm(m) { bx(m, 8, 0, -.8, .8, 20, .8, 'brown'); bx(m, -13, 0, -9, -1, 3, 3.4, 'stone'); bx(m, 28, 0, -.6, 1, 2.6, 2.6, 'dough'); }
export function arch(m) { for (const s of [-1, 1]) bx(m, 0, s * 8, 0, 14, .8, .8, 'white'); const n = 10, p = i => [Math.cos(i / n * PI) * 8, 14 + Math.sin(i / n * PI) * 7]; for (let i = 0; i < n; i++) { const [y, z] = p(i); bl(m, 0, y, z, 1.7, 1.7, i % 2 ? 'pink' : 'white', 6); } bl(m, 0, -8, 14, 1.8, 1.8, 'pink'); ropeKnot(on(m, 0, 0, 16, PI / 2, 1.1), 1.6, 'papaya'); }
export function cloth(m) { bx(m, 0, 0, 0, 3.4, 5, 3, 'red'); }
export function suitcase(m) { bx(m, 0, 0, .4, 3.4, .8, 1.5, 'papaya'); bx(m, 0, 0, 3.4, 4.2, .2, .6, 'navy'); }
export function jack(m) { bx(m, 0, 0, 0, 1, 3, 1, 'red'); bx(m, 0, 0, 1, 4, .5, .5, 'grey'); }
export function redDot(m) { const n = 12; for (let i = 0; i < n; i++) m.tri([0, 0, .35], [Math.cos(i / n * TAU) * 2, Math.sin(i / n * TAU) * 2, .35], [Math.cos((i + 1) / n * TAU) * 2, Math.sin((i + 1) / n * TAU) * 2, .35], c('red')); }
export function siren(m) { bx(m, 0, 0, 0, .8, 1.4, 1.4, 'navy'); bl(m, 0, 0, 1.6, 1.3, 1.4, 'papaya'); }
export function discoBall(m) { const n = 12; for (let j = 0; j < 8; j++) for (let i = 0; i < n; i++) { const p = (a, b) => [Math.cos(a / n * TAU) * Math.cos((b / 8 - .5) * PI) * 9, Math.sin(a / n * TAU) * Math.cos((b / 8 - .5) * PI) * 9, Math.sin((b / 8 - .5) * PI) * 9]; m.quad(p(i, j), p(i + 1, j), p(i + 1, j + 1), p(i, j + 1), c(['white', 'grey', 'water', 'pink', 'yellow'][(i * 3 + j * 2) % 5])); } bx(m, 0, 0, 9, 90, .2, .2, 'navy'); }
export const signPost = m => { bx(m, .5, 0, -5, 5, .3, .4, 'navy'); bx(m, .35, 0, 4, 10.6, .12, 6.6, 'navy'); };
export { bx, bl };
/** Loose bits, white where they take the colour of what broke (alpha 128: see scene.js). */
export const chip = m => m.box([0, 0, 0], 0, 1, 1, -1, 1, [255, 255, 255], null, 128);
export const wing = m => m.box([0, 0, 0], 0, .6, 3, -.17, .17, [255, 255, 255], null, 128);
export const wheel = m => m.wheel([0, 0, 0], 0, 1.3, .7, c('black'));
export const crate = m => { bx(m, 0, 0, 0, 4.2, 2.1, 2.1, 'dough'); for (const z of [0, 3.6]) bx(m, 0, 0, z, z + .7, 2.25, 2.25, 'brown'); };
