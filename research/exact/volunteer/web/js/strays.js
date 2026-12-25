// Things that have no business on a racing line, put in front of a car the camera is with. Everything here is loose: the
// car goes through it. What they say is in script.js (SMASH, one entry per id). deal(s, side) places them around distance
// s on the lap and `side` across the road. `pile`: hit one and the stack falls; `brittle`: breaks into bits of these colours.

import { beside } from './track.js';
import { bx, bl, c, penguin, cow, crate } from './shapes.js';

const cone = m => { bx(m, 0, 0, 0, .4, 1.2, 1.2, 'navy'); bx(m, 0, 0, .4, 2, .85, .85, 'papaya', 1, .72); bx(m, 0, 0, 2, 2.8, .61, .61, 'white', 1, .8); bx(m, 0, 0, 2.8, 4, .48, .48, 'papaya', 1, .3); };
const pin = m => { bl(m, 0, 0, 2.6, 1.35, 2.7, 'white', 8); bx(m, 0, 0, 4.4, 6, .6, .6, 'white', 1, .9); bx(m, 0, 0, 5, 5.5, .68, .68, 'red'); bl(m, 0, 0, 6.9, .95, 1.1, 'white', 8); };
const pane = m => { bx(m, 0, 0, .8, 8.2, .12, 6, '#bfe6f5'); for (const y of [-6, 6]) bx(m, 0, y, .6, 8.4, .25, .2, 'white'); bx(m, .16, 1.6, 2, 7, .02, .4, 'white'); bx(m, -.16, -2, 2, 7, .02, .4, 'white'); };
const orange = m => bl(m, 0, 0, 1.3, 1.3, 1.3, 'papaya', 6), melon = m => { bl(m, 0, 0, 1.7, 2.1, 1.7, 'leaf', 8); };
const stall = m => { bx(m, 0, 0, 0, 3.4, 3, 6, 'brown'); bx(m, 0, 0, 3.4, 3.8, 3.4, 6.4, 'dough'); };
const bale = m => { bx(m, 0, 0, 0, 4.4, 2.6, 4, 'yellow'); for (const y of [-2, 2]) bx(m, 0, y, -.02, 4.5, 2.66, .22, 'brown'); };
const cake = m => { bx(m, 0, 0, 0, 1, 5, 5, 'grey'); for (const [r, z, k] of [[4.4, 1, 'white'], [3.3, 4, 'pink'], [2.2, 7, 'white']]) { bx(m, 0, 0, z, z + 3, r, r, k); bx(m, 0, 0, z + 2.4, z + 3.1, r + .15, r + .15, k === 'pink' ? 'white' : 'pink'); } bl(m, 0, 0, 10.8, .9, .9, 'red'); };
const card = m => { bx(m, 0, 0, 0, 6, .12, 2.1, 'white'); bx(m, .14, 0, 1.6, 4.4, .02, .8, 'red', 1, .4); bx(m, -.14, 0, .5, 5.5, .02, 1.7, 'water'); }, tray = m => bx(m, 0, 0, 0, .25, 1.6, 4.4, 'white');
const piano = m => { bx(m, 0, 0, 0, 7, 1.8, 4, 'navy'); bx(m, -2.4, 0, 3, 3.8, 1, 3.8, 'white'); for (let i = 0; i < 9; i++) bx(m, -2.2, -3.2 + i * .8, 3.8, 4.05, .6, .2, 'black'); };

const at = (s, side, dz = 0, turn = 0, k = 1) => { const [x, y, h, z] = beside(s, side); return [x, y, z + dz, h + turn, k]; };
const loose = (mesh, where, more = {}) => ({ mesh, at: where, loose: true, ...more });
const bowl = (mesh, s, side, gap, more) => [0, 1, 2, 3].flatMap(r => Array.from({ length: r + 1 }, (_, i) => loose(mesh, at(s + r * gap, side + (i - r / 2) * gap, 0, Math.PI), more)));

export const STRAYS = {
  crates: (s, q) => [4, 3, 2, 1].flatMap((n, r) => Array.from({ length: n }, (_, i) => loose(crate, at(s, q + (i - (n - 1) / 2) * 4.7, r * 4.3, (i * 7 + r * 3) % 5 * .04), { pile: 'crates' }))),
  glass: (s, q) => [loose(pane, at(s, q), { brittle: ['#bfe6f5', '#e4f6fd', '#ffffff'] }), ...[-1, 1].map(k => loose(penguin, at(s, q + k * 7.6, 0, Math.PI, 1.15)))],
  fruit: (s, q) => [loose(stall, at(s, q), { pile: 'fruit' }), ...[4, 3, 2].flatMap((n, r) => Array.from({ length: n }, (_, i) => loose(i % 3 === 2 ? melon : orange, at(s, q + (i - (n - 1) / 2) * 2.8, 3.8 + r * 2.4), { pile: 'fruit' }))), loose(cow, at(s + 7, q + 10, 0, -Math.PI / 2, .9))],
  pins: (s, q) => bowl(pin, s, q, 3.6),
  penguinpins: (s, q) => bowl(penguin, s, q, 4.6),
  cones: (s, q) => Array.from({ length: 9 }, (_, i) => loose(cone, at(s + i * 7, q + Math.sin(i * 1.3) * 3))),
  bales: (s, q) => [[-1, 0], [0, 0], [1, 0], [-.5, 1], [.5, 1]].map(([i, r]) => loose(bale, at(s, q + i * 8.3, r * 4.5), { pile: 'bales' })).concat(loose(penguin, at(s, q, 9, Math.PI), { pile: 'bales' })),
  cake: (s, q) => [loose(cake, at(s, q), { brittle: ['#ffffff', '#ff8ac2', '#ffe3ef', '#c9772c'] }), ...[-1, 1].map(k => loose(penguin, at(s + 2, q + k * 9, 0, Math.PI)))],
  cards: (s, q) => [3, 2, 1].flatMap((n, r) => Array.from({ length: n }, (_, i) => { const y = q + (i - (n - 1) / 2) * 5, z = r * 6.2; return [-1, 1].map(k => ({ ...loose(card, [...at(s, y + k * 1.15, z), 0, k * .24], { pile: 'cards' }) })).concat(loose(tray, at(s, y, z + 5.9), { pile: 'cards' })); }).flat()),
  piano: (s, q) => [loose(piano, at(s, q, 0, Math.PI / 2), { brittle: ['#0e1a3c', '#0e1a3c', '#ffffff', '#151b2e'] }), loose(penguin, at(s - 5, q + 9, 0, -1.6)), loose(penguin, at(s + 4, q - 9, 0, 1.6))],
};
