// Silly things along the circuit. Nothing here needs a click or a quick eye: when the camera rides past one, the
// commentators bring it up by themselves (see `spotted` in talk.js). A toy is { id, s, x, y, room, parts, moves }.
// `parts` builds its mesh around (0, 0, 0); `moves(t)` gives [dx, dy, dz, heading, tilt, scale], t in seconds.

import { NAVY, PAPAYA, WHITE, mod, rgb } from './draw.js';
import { LENGTH, BOX, at, beside, clearance } from './track.js';
import { TREFOIL } from './knot.js';

const C = { grass: '#5aa866', pink: '#ff8ac2', yellow: '#ffd21f', black: '#1b2238', brown: '#7a5a3e', dough: '#d99a55', water: '#4fa9d8', grey: '#9fb0c4', mint: '#4fe0b5', red: '#d81e2c', green: '#a6d400', white: WHITE, papaya: PAPAYA, navy: NAVY };
const c = k => rgb(C[k]);

/** Fans hold these. A line break splits a sign into two lines. */
export const POSTERS = [
  'HONK IF\nISOTOPIC', 'MY OTHER CAR\nIS A TORUS', 'WHY KNOT?', 'THIS IS\nKNOT A DRILL', 'FORK ME!', 'HI MUM', '24 STEPS!\nNOT 23', "I'M A\nFRAYED KNOT", 'HERE FOR\nTHE BRIDGES', 'IT WORKS ON\nMY LATTICE',
  'WILL PROVE\nFOR FOOD', 'PARKING IS\nNP-HARD', 'NO LOOSE\nENDS', 'QED?\nQED!', 'GIT PUSH\nHARDER', 'LEMMA\nTHROUGH!', 'TIE GAME', 'UP AND OVER,\nTHEN UNDER',
  'BRUTE FORCE', 'SAME THING', 'ONE SIDE ONLY', 'DO NOT CUT', 'CAUTION:\nTANGLED CABLE', 'DEBUGGING\nIN PROGRESS', 'NOT A KNOT',
];
const text = t => POSTERS.findIndex(p => p.replace('\n', ' ') === t);

// ---- shapes
function person(m, x, y, h, shirt, z = 0) { m.box([x, y, z], h, .8, 1.2, 0, 2.6, c('navy')); m.box([x, y, z], h, .9, 1.5, 2.6, 6, c(shirt)); m.ball([x, y, z + 7.2], 1.15, 1.25, rgb('#e8b48c')); }
function cow(m) {
  m.box([0, 0, 0], 0, 4.4, 2, 3, 7, c('white')); m.box([1.2, .2, 0], 0, 1.4, 2.05, 4.4, 7.05, c('black')); m.box([-2.6, -.2, 0], 0, 1, 2.05, 3.4, 5.6, c('black'));
  m.box([5.6, 0, 0], 0, 1.5, 1.2, 5.6, 8.4, c('white')); m.box([7, 0, 0], 0, .5, 1, 5.5, 7, c('pink')); for (const s of [-1, 1]) m.box([5.2, s * 1.1, 0], 0, .3, .3, 8.4, 9.6, c('dough'));
  for (const [x, y] of [[3.4, 1.3], [3.4, -1.3], [-3.4, 1.3], [-3.4, -1.3]]) m.box([x, y, 0], 0, .55, .55, 0, 3, c('black')); m.box([-1.6, 0, 0], 0, .9, .8, 2.3, 3, c('pink'));
}
function torus(m, R, r, color, tilt = 0, n = 20, k = 8, warp = null) {
  const p = (i, j) => { const a = i / n * 2 * Math.PI, b = j / k * 2 * Math.PI, q = warp ? warp(a, b) : [(R + Math.cos(b) * r) * Math.cos(a), (R + Math.cos(b) * r) * Math.sin(a), Math.sin(b) * r]; return [q[0], q[1] * Math.cos(tilt) - q[2] * Math.sin(tilt), q[1] * Math.sin(tilt) + q[2] * Math.cos(tilt)]; };
  for (let i = 0; i < n; i++) for (let j = 0; j < k; j++) m.quad(p(i, j), p(i + 1, j), p(i + 1, j + 1), p(i, j + 1), color.map(v => v * (.8 + .2 * Math.sin(j / k * 2 * Math.PI + .6))));
}
function duck(m, k = 1) { m.ball([0, 0, 4 * k], 5.4 * k, 4 * k, c('yellow')); m.box([-5.2 * k, 0, 0], 0, 1.6 * k, 1.8 * k, 4.6 * k, 7.6 * k, c('yellow')); m.ball([3 * k, 0, 9.4 * k], 3 * k, 3 * k, c('yellow')); m.box([6.4 * k, 0, 0], 0, 1.5 * k, 1.5 * k, 8.2 * k, 9.4 * k, c('papaya'), null, 255, .6); for (const s of [-1, 1]) m.box([5 * k, s * 1.5 * k, 0], 0, .4 * k, .35 * k, 10 * k, 11 * k, c('black')); }
function pond(m, r) { const n = 22, p = (i, q) => [Math.cos(i / n * 6.2832) * r * q * (1 + .09 * Math.sin(i * 1.9)), Math.sin(i / n * 6.2832) * r * q * .8, .25]; for (let i = 0; i < n; i++) { m.tri([0, 0, .3], p(i, 1), p(i + 1, 1), c('water')); m.quad(p(i, 1), p(i + 1, 1), p(i + 1, 1.1), p(i, 1.1), rgb('#d9c48f')); } }
function penguin(m) { m.ball([0, 0, 3.2], 1.7, 3.1, c('black')); m.box([1.15, 0, 0], 0, .6, 1, 1.2, 4.6, c('white')); m.box([1.8, 0, 0], 0, .7, .4, 4.8, 5.3, c('papaya')); for (const s of [-1, 1]) m.box([.6, s * .8, 0], 0, .9, .5, 0, .4, c('papaya')); }
function ropeKnot(m, k, color) { TREFOIL.forEach((p, i) => { const q = TREFOIL[(i + 1) % 24], a = p.map((v, j) => ((v + q[j]) / 2 - [3.5, 3.5, -1.5][j]) * k), d = q.map((v, j) => v - p[j]); if (d[2]) m.box(a, 0, .2 * k, .2 * k, -.7 * k, .7 * k, c(color)); else m.box(a, Math.atan2(d[1], d[0]), .7 * k, .2 * k, -.2 * k, .2 * k, c(color)); }); }
function cone(m, x, y) { m.box([x, y, 0], 0, 1, 1, 0, .4, c('navy')); m.box([x, y, 0], 0, .8, .8, .4, 3.4, c('papaya'), null, 255, 1, .2); m.box([x, y, 0], 0, .62, .62, 1.5, 2.2, c('white')); }

// ---- where they stand: beside the road, clear of every stretch of it
export const TOYS = [];
function put(id, f, room, side, make, moves = null, extra = {}) {
  const s = f * LENGTH; let best = null;
  for (const ds of [0, 30, -30, 60, -60, 95, -95]) for (const d of side ? [side, -side] : [1, -1]) for (let o = 24 + room; o < 24 + room + 50 && !best; o += 8) {
    const [x, y, h] = beside(s + ds, d * o); if (clearance(x, y) > 19 + room && TOYS.every(t => Math.hypot(t.x - x, t.y - y) > t.room + room + 4)) best = { x, y, h, s: mod(s + ds, LENGTH), d };
  }
  if (!best) return null;
  // toys face the road they stand beside, against the traffic
  TOYS.push({ id, ...best, room, make, moves, ...extra }); return TOYS[TOYS.length - 1];
}
const bob = (k, n = 0) => t => [0, 0, Math.sin(t * 2 + n) * k, 0, 0, 1];

put('stand', .985, 34, 1, m => {
  for (let r = 0; r < 4; r++) m.box([4 + r * 5, 0, 0], 0, 2.5, 30, 0, 3 + r * 4, rgb('#dfe8f0')); for (const y of [-29, 29]) m.box([22, y, 0], 0, .6, .6, 0, 30, c('navy')); m.box([13, 0, 0], 0, 12, 31, 30, 31, c('papaya'));
}, null, { crowd: true });
put('snail', .085, 13, 0, m => { m.box([0, 0, 0], 0, 7, 1.7, 0, 1.8, c('dough'), null, 255, .8); m.ball([-1.2, 0, 5], 4, 4.2, c('papaya')); m.ball([-1.2, 0, 5], 2.5, 4.6, c('yellow')); for (const s of [-1, 1]) { m.box([6, s * .8, 0], 0, .22, .22, 1.8, 5.4, c('dough')); m.ball([6, s * .8, 5.6], .6, .6, c('black')); } }, t => [Math.sin(t * .1) * 5, 0, 0, 0, 0, 1], { poster: text('BRUTE FORCE') });
put('duck', .12, 24, 0, m => pond(m, 21), null, { rider: { make: m => duck(m, 1.5), moves: t => [Math.sin(t * .4) * 5, Math.cos(t * .33) * 4, Math.sin(t * 1.7) * .5, Math.sin(t * .3) * .8, Math.sin(t * 1.3) * .06, 1] }, poster: text('DEBUGGING IN PROGRESS') });
put('mug', .27, 19, 0, m => {
  const n = 18, p = (i, r, z) => [Math.cos(i / n * 6.2832) * r + 9, Math.sin(i / n * 6.2832) * r, z]; for (let i = 0; i < n; i++) { m.quad(p(i, 6, 0), p(i + 1, 6, 0), p(i + 1, 6, 14), p(i, 6, 14), c('white').map(v => v * (.8 + .2 * Math.cos(i)))); m.tri([9, 0, 13], p(i, 6, 13), p(i + 1, 6, 13), rgb('#5a3a22')); }
  const h = { quad: (a, b, d, e, k) => m.quad(...[a, b, d, e].map(q => [q[0] + 16, q[1], q[2] + 7]), k) }; torus(h, 3.8, 1, c('white'), Math.PI / 2);
  const g = { quad: (a, b, d, e, k) => m.quad(...[a, b, d, e].map(q => [q[0] - 9, q[1], q[2] + 9]), k) }; torus(g, 6, 3, c('dough'), Math.PI / 2); torus({ quad: (a, b, d, e, k) => m.quad(...[a, b, d, e].map(q => [q[0] - 9, q[1] - .5, q[2] + 9]), k) }, 6, 2.8, c('pink'), Math.PI / 2);
}, null, { poster: text('SAME THING') });
put('mobius', .3, 14, 0, m => { m.box([0, 0, 0], 0, 3, 3, 0, 3, c('grey')); }, null, { rider: { make: m => torus(m, 0, 0, c('mint'), Math.PI / 2, 40, 2, (a, b) => { const w = b / Math.PI - 1, r = 8 + w * 2.6 * Math.cos(a / 2); return [r * Math.cos(a), r * Math.sin(a), w * 2.6 * Math.sin(a / 2)]; }), moves: t => [0, 0, 14, t * .7, 0, 1] }, poster: text('ONE SIDE ONLY') });
put('cows', .362, 24, 0, m => { const w = (f, x, y, h) => { const k = Math.cos(h), s = Math.sin(h), r = q => [x + q[0] * k - q[1] * s, y + q[0] * s + q[1] * k, q[2]]; const o = Object.create(m); o.tri = (a, b, d, ...e) => m.tri(r(a), r(b), r(d), ...e); f(o); }; w(cow, -10, 6, .6); w(cow, 10, 9, 2.6); w(cow, 2, -11, -1.8); });
put('gordian', .4, 16, 0, m => { ropeKnot(m, 5, 'dough'); m.box([0, 0, 0], .5, .5, 1.3, 9, 32, c('grey')); m.box([0, 0, 0], .5, .8, 4.6, 32, 33.6, c('yellow')); m.box([0, 0, 0], .5, .7, .7, 33.6, 39, c('brown')); }, null, { poster: text('DO NOT CUT') });
put('ufo', .435, 22, 0, m => { for (let i = 0; i < 12; i++) { const p = (k, r, z) => [Math.cos(k / 12 * 6.2832) * r, Math.sin(k / 12 * 6.2832) * r, z]; m.quad(p(i, 5, 46), p(i + 1, 5, 46), p(i + 1, 13, 0), p(i, 13, 0), c('green'), null, 60); } }, null, {
  glow: true, rider: { make: cow, moves: t => { const u = mod(t * .16, 1); return [0, 0, u * 40, t * 1.4, Math.sin(t) * .3, 1 - Math.max(0, u - .8) * 4]; } },
  top: { make: m => { m.ball([0, 0, 0], 15, 3.4, c('grey'), null, 255, 14); m.ball([0, 0, 2.6], 6, 5, c('mint')); for (let i = 0; i < 8; i++) m.ball([Math.cos(i * .785) * 12, Math.sin(i * .785) * 12, -1.4], 1.1, 1.1, c(i % 2 ? 'yellow' : 'pink')); }, moves: t => [Math.sin(t) * 1.5, 0, 49 + Math.sin(t * 1.3), t * 1.6, 0, 1] } });
put('nessie', .5, 26, 0, m => { pond(m, 24); }, null, { rider: { make: m => { for (const [x, r] of [[-12, 3], [-5, 4]]) { const o = Object.create(m); o.quad = (a, b, d, e, k) => m.quad(...[a, b, d, e].map(q => [q[0] + x, q[1], q[2]]), k); torus(o, r, 1.5, c('mint'), Math.PI / 2, 14, 7); } m.box([4, 0, 0], 0, 1.5, 1.5, -2, 12, c('mint'), null, 255, 1, .8); m.box([6, 0, 0], 0, 3.2, 1.5, 11, 14.4, c('mint'), null, 255, .7); for (const s of [-1, 1]) m.box([6, s * 1.2, 0], 0, .5, .4, 13.4, 14.8, c('black')); }, moves: t => [Math.sin(t * .25) * 6, Math.cos(t * .25) * 4, Math.sin(t * .8) * 1.4, 0, 0, 1] }, poster: text('NOT A KNOT') });
put('works', .665, 15, 0, m => { for (let i = 0; i < 6; i++) cone(m, -11 + i * 4.4, 9 - (i % 2) * 2); m.ball([-4, -2, 1.6], 6, 2.6, c('brown')); person(m, 7, -3, 2.4, 'papaya'); m.box([4.6, -1.6, 0], .5, .25, .25, 0, 7.5, c('grey')); }, null, { rider: { make: m => { ropeKnot(m, 2.6, 'black'); }, moves: t => [-4, -2, -2, Math.sin(t) * .2, 0, 1] }, poster: text('CAUTION: TANGLED CABLE') });
{ const s = .745 * LENGTH; for (let i = 0; i < 9; i++) TOYS.push({ id: 'penguins', s: s + i * 9, x: 0, y: 0, room: 0, make: penguin, march: t => { const [x, y, h, z] = beside(s + mod(i * 8 - t * 5, 130), 23.5); return [x, y, z + Math.abs(Math.sin(t * 5 + i)) * .5, h + Math.PI, 0, 1, Math.sin(t * 5 + i) * .16]; } }); }
put('dish', .775, 14, 0, m => { m.box([0, 0, 0], 0, 1.4, 1.4, 0, 12, c('grey')); }, null, { rider: { make: m => { torus(m, 5, 3.6, c('white'), 1.05, 16, 6); m.box([0, 0, 0], 0, .3, .3, 0, 9, c('red')); }, moves: t => [0, 0, 14, Math.sin(t * .35) * 1.6, 0, 1] } });
put('totem', .955, 12, 0, m => { [['papaya', 0], ['white', 7], ['yellow', 14], ['mint', 21], ['pink', 28]].forEach(([k, z], i) => m.box([0, 0, 0], i * .35, 3.5 - i * .3, 3.5 - i * .3, z, z + 6.6, c(k))); }, t => [0, 0, 0, 0, Math.sin(t * 1.1) * .05, 1]);
// a cow on a gantry, for no reason
{ const [x, y, h, z] = at(.375 * LENGTH); TOYS.push({ id: 'gantrycow', s: .375 * LENGTH, x, y, h: h + Math.PI / 2, z: z + 24.2, room: 0, make: cow, moves: t => [0, Math.sin(t * .3) * 11, 0, Math.sin(t * .3 + 1.57) > 0 ? .3 : 2.8, 0, 1] }); }

// ---- fans with signs, wherever there is room
export const FANS = [];
for (let s = 60; s < LENGTH; s += 118) {
  const n = FANS.length, d = n % 2 ? 1 : -1, z = at(s)[3]; if (z > 7 || n >= 18) continue;
  const spot = [d, -d].map(k => beside(s, k * 27)).find(([x, y]) => clearance(x, y) > 23 && TOYS.every(t => Math.hypot(t.x - x, t.y - y) > t.room + 5));
  if (spot) FANS.push({ s, x: spot[0], y: spot[1], h: spot[2], z, n, shirt: ['papaya', 'yellow', 'pink', 'mint', 'green', 'red'][n % 6] });
}
export { person };

/** A plane that tows the live figures around the circuit. */
export const plane = t => { const a = t * .1, X = (BOX[0] + BOX[2]) / 2, Y = (BOX[1] + BOX[3]) / 2; return [X + Math.cos(a) * 470, Y + Math.sin(a) * 260, 118 + Math.sin(t * .5) * 6, Math.atan2(Math.cos(a) * 260, -Math.sin(a) * 470)]; };
export function planeMesh(m) { m.box([0, 0, 0], 0, 11, 2, -2, 2.4, c('red'), null, 255, .6); m.box([1.5, 0, 0], 0, 2.6, 15, 1.4, 2, c('white')); m.box([-10, 0, 0], 0, 1.4, 5, .6, 1.1, c('white')); m.box([-10, 0, 0], 0, 1.5, .4, 1, 5.6, c('red')); m.ball([2.6, 0, 2.6], 1.7, 1.6, c('navy')); m.box([-34, 0, 0], 0, 23, .12, -.1, .1, c('navy')); }

/** Is there room for a tree here? */
export const free = (x, y) => TOYS.every(t => !t.room || Math.hypot(t.x - x, t.y - y) > t.room + 9) && FANS.every(f => Math.hypot(f.x - x, f.y - y) > 13);
/** The toy a camera at distance s is about to pass, `ahead` units before it gets there. */
export const nearest = (s, ahead) => TOYS.filter(t => { const d = mod(t.s - s, LENGTH); return d > 25 && d < ahead; }).map(t => t.id);
/** What cars get up to when nobody rides in them. */
export const STUNTS = ['spin', 'wheelie', 'hop'];
