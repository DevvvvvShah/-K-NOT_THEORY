// Silly things along the circuit. There are more toys than places: `recast` deals a new selection while the camera is
// too far away to notice. Nothing needs a click; the commentators bring up what the camera rides past (SPOTTED in
// script.js, one entry per toy). A toy: { id, room, make, moves?, rider?, top?, glow?, sign? }. `make` builds the
// model, `moves(t)` gives [dx, dy, dz, heading, tilt, scale], t in seconds.

import { mod } from './draw.js';
import { LENGTH, BOX, at, beside, clearance } from './track.js';
import { on, bx, bl, c, torus, pond, ropeKnot, person, cow, penguin, duck, snail, cat, saucer, tractorBeam } from './shapes.js';

const PI = Math.PI, sin = Math.sin, cos = Math.cos;

/** Fans hold these; a line break splits a sign into two lines. */
export const POSTERS = [
  'HONK IF\nISOTOPIC', 'MY OTHER CAR\nIS A TORUS', 'WHY KNOT?', 'THIS IS\nKNOT A DRILL', 'FORK ME!', 'HI MUM', '24 STEPS!\nNOT 23', "I'M A\nFRAYED KNOT", 'HERE FOR\nTHE BRIDGES', 'IT WORKS ON\nMY LATTICE',
  'WILL PROVE\nFOR FOOD', 'PARKING IS\nNP-HARD', 'NO LOOSE\nENDS', 'QED?\nQED!', 'GIT PUSH\nHARDER', 'LEMMA\nTHROUGH!', 'TIE GAME', 'UP AND OVER,\nTHEN UNDER', 'BRUTE FORCE\nIS A FORCE', 'MARRY ME,\nBRUTE FORCE',
  'I PAID FOR\nTHE WHOLE LAP', 'SLOW DOWN\nTREES GROWING', 'FREE THE\nGANTRY COW', 'COWS 1\nALIENS 0', 'DUCK\nSEASON', 'THE DUCK\nKNOWS', '0 SORRY\nGIVEN', 'I BRAKE FOR\nINDUCTION', 'BASE CASE\nON BOARD', 'KEEP LEFT\nOR RIGHT',
  'HONK IF\nPRIME', 'COMPOSITE\nAND PROUD', 'LEFT-HANDED\nTREFOIL', 'MERGE ME', 'LGTM', 'SEGFAULT\nTHIS WAY', 'ONE MORE\nLAP', 'CLOSED\nCURVES ONLY', 'ARE WE\nTHERE YET?', 'POLLS SAY\nKNOT', 'ASK ABOUT\nMY AXIOMS', 'NO AXIOMS\nWERE HARMED',
  'SPAGHETTI\nWESTERN FAN', 'MY SIGN IS\nPOSITIVE', 'TWIST\nAND SHOUT', 'ROPE\nFOR HOPE', 'CTRL\nALT REPEAT', 'CI IS\nGREEN', 'SEND\nMORE STEPS', 'THE SNAIL\nWAS ROBBED', 'AL + POLLY', 'SANDWICH\nWITNESS', 'WRITHE\nON!',
];

// ---- the catalogue
export const TOYS = [];
const toy = (id, room, make, extra = {}) => TOYS.push({ id, room, make, ...extra });
const calm = (dx, dy, dz, h = 0) => t => [dx, dy, dz + sin(t * 1.7) * .5, h + sin(t * .3) * .5, sin(t * 1.3) * .05, 1];

toy('snail', 13, snail, { moves: t => [sin(t * .1) * 5, 0, 0, 0, 0, 1], sign: 'BRUTE FORCE' });
toy('duck', 24, m => pond(m, 21), { rider: { make: m => duck(m), moves: t => [sin(t * .4) * 5, cos(t * .33) * 4, sin(t * 1.7) * .5, sin(t * .3) * .8, sin(t * 1.3) * .06, 1] }, sign: 'DEBUGGING\nIN PROGRESS' });
toy('mug', 19, m => {
  const n = 18, p = (i, r, z) => [cos(i / n * 2 * PI) * r + 9, sin(i / n * 2 * PI) * r, z]; for (let i = 0; i < n; i++) { m.quad(p(i, 6, 0), p(i + 1, 6, 0), p(i + 1, 6, 14), p(i, 6, 14), c('white').map(v => v * (.8 + .2 * cos(i)))); m.tri([9, 0, 13], p(i, 6, 13), p(i + 1, 6, 13), c('#5a3a22')); }
  torus(on(m, 16, 0, 7), 3.8, 1, 'white'); torus(on(m, -9, 0, 9), 6, 3, 'dough'); torus(on(m, -9, -.5, 9), 6, 2.8, 'pink');
}, { sign: 'SAME THING' });
toy('mobius', 14, m => bx(m, 0, 0, 0, 3, 3, 3, 'grey'), { rider: { make: m => torus(m, 0, 0, 'mint', false, 40, 2, (a, b) => { const w = b / PI - 1, r = 8 + w * 2.6 * cos(a / 2); return [r * cos(a), r * sin(a), w * 2.6 * sin(a / 2)]; }), moves: t => [0, 0, 14, t * .7, 0, 1] }, sign: 'ONE SIDE ONLY' });
toy('cows', 24, m => { cow(on(m, -10, 6, 0, .6)); cow(on(m, 10, 9, 0, 2.6)); cow(on(m, 2, -11, 0, -1.8)); });
toy('gordian', 16, m => { ropeKnot(m, 5, 'dough'); m.box([0, 0, 0], .5, .5, 1.3, 9, 32, c('grey')); m.box([0, 0, 0], .5, .8, 4.6, 32, 33.6, c('yellow')); m.box([0, 0, 0], .5, .7, .7, 33.6, 39, c('brown')); }, { sign: 'DO NOT CUT' });
toy('ufo', 22, tractorBeam, { glow: true, rider: { make: cow, moves: t => { const u = mod(t * .16, 1); return [0, 0, u * 40, t * 1.4, sin(t) * .3, 1 - Math.max(0, u - .8) * 4]; } }, top: { make: saucer, moves: t => [sin(t) * 1.5, 0, 49 + sin(t * 1.3), t * 1.6, 0, 1] } });
toy('nessie', 24, m => pond(m, 22), { rider: { make: m => { torus(on(m, -12, 0), 3, 1.5, 'mint', false, 14, 7); torus(on(m, -5, 0), 4, 1.5, 'mint', false, 14, 7); bx(m, 4, 0, -2, 12, 1.5, 1.5, 'mint', 1, .8); bx(m, 6, 0, 11, 14.4, 3.2, 1.5, 'mint', .7); for (const s of [-1, 1]) bx(m, 6, s * 1.2, 13.4, 14.8, .5, .4, 'black'); }, moves: t => [sin(t * .25) * 6, cos(t * .25) * 4, sin(t * .8) * 1.4, 0, 0, 1] }, sign: 'NOT A KNOT' });
toy('works', 15, m => { for (let i = 0; i < 6; i++) { const x = -11 + i * 4.4, y = 9 - (i % 2) * 2; bx(m, x, y, 0, .4, 1, 1, 'navy'); bx(m, x, y, .4, 3.4, .8, .8, 'papaya', 1, .2); bx(m, x, y, 1.5, 2.2, .62, .62, 'white'); } bl(m, -4, -2, 1.6, 6, 2.6, 'brown'); person(m, 7, -3, 2.4, 'papaya'); m.box([4.6, -1.6, 0], .5, .25, .25, 0, 7.5, c('grey')); }, { rider: { make: m => ropeKnot(m, 2.6, 'black'), moves: t => [-4, -2, -2, sin(t) * .2, 0, 1] }, sign: 'CAUTION:\nTANGLED CABLE' });
toy('dish', 14, m => bx(m, 0, 0, 0, 12, 1.4, 1.4, 'grey'), { rider: { make: m => { torus(m, 5, 3.6, 'white', false, 16, 6); bx(m, 0, 0, 0, 9, .3, .3, 'red'); }, moves: t => [0, 0, 14, sin(t * .35) * 1.6, 0, 1] } });
toy('totem', 12, m => [['papaya', 0], ['white', 7], ['yellow', 14], ['mint', 21], ['pink', 28]].forEach(([k, z], i) => m.box([0, 0, 0], i * .35, 3.5 - i * .3, 3.5 - i * .3, z, z + 6.6, c(k))), { moves: t => [0, 0, 0, 0, sin(t * 1.1) * .05, 1] });
toy('yarncat', 16, m => { bl(m, 7, 0, 6, 6.4, 6.4, 'pink', 10); for (let i = 0; i < 9; i++) bx(m, 1 - i * 1.5, 5 + sin(i) * 2.4, 0, .5, 1, .35, 'pink'); }, { rider: { make: cat, moves: t => [-7 + Math.abs(sin(t * 1.6)) * 3, 0, Math.abs(sin(t * 3.2)) * 2.4, 0, -sin(t * 3.2) * .2, 1.1] }, sign: 'NOT HELPING' });
toy('giraffe', 13, m => {
  for (const [x, y] of [[3, 1.6], [3, -1.6], [-3, 1.6], [-3, -1.6]]) bx(m, x, y, 0, 9, .7, .7, 'dough'); bx(m, 0, 0, 9, 14, 5, 2.4, 'yellow'); for (const [x, z] of [[-3, 11], [0, 12.4], [2.6, 10.6]]) bx(m, x, 0, z, z + 1.6, .9, 2.45, 'brown');
  bx(m, 4.4, 0, 13, 20, 1, 1, 'yellow'); ropeKnot(on(m, 4.4, 0, 20, .4), 1.7, 'yellow'); bx(m, 4.4, 0, 27, 34, 1, 1, 'yellow'); bx(m, 6, 0, 33, 36.4, 2.8, 1.3, 'yellow', .8); for (const s of [-1, 1]) bx(m, 4.6, s * .7, 36.4, 38.4, .25, .25, 'brown');
}, { moves: t => [0, 0, 0, sin(t * .4) * .3, 0, 1], sign: 'LONG STORY' });
toy('moai', 18, m => { for (const [y, k] of [[-11, .9], [0, 1.15], [11, 1]]) { const o = on(m, 0, y, 0, PI, k); bx(o, 0, 0, 0, 7, 3, 4, 'stone'); bx(o, .4, 0, 7, 19, 3, 3.4, 'stone', .9, .9); bx(o, 3.6, 0, 10, 15, .9, .8, 'grey'); bx(o, 3, 0, 8.2, 9, .7, 1.8, 'navy'); bx(o, 3.2, 0, 15, 16.4, 1, 3.2, 'grey'); } }, { sign: 'UNIMPRESSED' });
toy('octopus', 17, m => { bl(m, 0, 0, 12, 6, 7, 'violet', 9); for (const s of [-1, 1]) { bl(m, -5, s * 2.2, 12.6, 1.5, 1.7, 'white'); bl(m, -6.1, s * 2.2, 12.6, .7, .8, 'black'); } for (let i = 0; i < 8; i++) { const a = i / 8 * 2 * PI; for (let j = 0; j < 4; j++) bl(m, cos(a + j * .16) * (4 + j * 3.3), sin(a + j * .16) * (4 + j * 3.3), [5, 2, 1.4, 1.8][j], 1.8 - j * .3, 1.6 - j * .25, 'violet', 6); bx(m, cos(a + .5) * 15, sin(a + .5) * 15, 0, 2, 1.7, .9, i % 2 ? 'red' : 'white', 1, 1, a); } }, { moves: t => [0, 0, sin(t * 2) * .5, 0, 0, 1 + sin(t * 2) * .03], sign: 'WHICH LACE?' });
toy('spaghetti', 14, m => { const n = 18, p = (i, r, z) => [cos(i / n * 2 * PI) * r, sin(i / n * 2 * PI) * r, z]; for (let i = 0; i < n; i++) m.quad(p(i, 6, 0), p(i + 1, 6, 0), p(i + 1, 12, 7), p(i, 12, 7), c(i % 2 ? 'water' : 'white')); for (let i = 0; i < 7; i++) torus(on(m, cos(i * 2.4) * 3.4, sin(i * 2.4) * 3.4, 7.4 + i * .5, i), 5.6 - i * .4, .8, i % 3 ? 'yellow' : 'dough', true, 16, 5); bl(m, 0, 0, 13, 2.8, 2.6, 'brown'); bl(m, 3.6, 2, 11.4, 2.2, 2, 'brown'); m.box([-3, -2, 0], .3, .3, .3, 10, 24, c('grey')); }, { sign: 'LEGACY CODE' });
toy('windmill', 16, m => { bx(m, 0, 0, 0, 24, 5.5, 5.5, 'white', 1, .7); bx(m, 0, 0, 24, 29, 4.2, 4.2, 'red', 1, .2); bx(m, -4.6, 0, 0, 6, .4, 1.5, 'brown'); }, { rider: { make: m => { for (let i = 0; i < 4; i++) { const a = i * PI / 2, C = cos(a), S = sin(a), p = (u, v) => [0, u * C - v * S, u * S + v * C]; m.quad(p(1, -.4), p(15, -.4), p(15, 3), p(3, 3), c(i % 2 ? 'papaya' : 'yellow')); } bl(m, -.4, 0, 0, 1.3, 1.3, 'navy'); }, moves: t => [-5.6, 0, 21, 0, 0, 1, t * 1.6] } });
toy('knight', 12, m => { bx(m, 0, 0, 0, 3, 6, 6, 'navy'); bx(m, 0, 0, 3, 5, 4.6, 4.6, 'white'); bx(m, .6, 0, 5, 17, 3.2, 2.4, 'white', 1, .8); bx(m, -2.4, 0, 15, 20, 5.4, 2.1, 'white', 1, .8); bx(m, 3, 0, 9, 20, .7, .6, 'navy'); for (const s of [-1, 1]) { bx(m, 1.2, s * 1.2, 20, 22.6, .6, .5, 'white', 1, .2); bx(m, -3.4, s * 1.9, 18, 18.9, .5, .3, 'navy'); } }, { moves: t => { const q = Math.floor(t / 3) % 4, u = Math.min(1, mod(t, 3) * 1.4); const P = [[0, 0], [4, 2], [4, -2], [0, -4]], a = P[q], b = P[(q + 1) % 4]; return [a[0] + (b[0] - a[0]) * u, a[1] + (b[1] - a[1]) * u, sin(u * PI) * 5, 0, 0, 1]; }, sign: 'KNIGHT,\nNOT KNOT' });
toy('henge', 20, m => { for (let i = 0; i < 8; i++) { const a = i / 8 * 2 * PI, x = cos(a) * 14, y = sin(a) * 14; m.box([x, y, 0], a, 1.6, 2.6, 0, 12, c('stone')); if (i % 2 === 0) { const b = a + PI / 8; m.box([cos(b) * 13.2, sin(b) * 13.2, 0], b, 1.8, 7.4, 12, 14.4, c('grey')); } } bx(m, 0, 0, 0, 2.4, 4, 2, 'grey'); }, { rider: { make: penguin, moves: t => [0, 0, 2.4, t * .5, 0, 1.1] }, sign: 'PROOF BY\nVERY OLD STONE' });
toy('trex', 15, m => { bx(m, 0, 0, 8, 16, 6, 3, 'leaf', .8); bx(m, -5.8, 0, 15, 22, 4.4, 2.7, 'leaf', 1, .9); bx(m, -8.4, 0, 15.2, 16, 1.8, 2.4, 'white'); for (const s of [-1, 1]) { bx(m, 1.4, s * 2.6, 0, 9, 2, 1.3, 'leaf'); bx(m, -5, s * 2.9, 11.6, 12.6, 1.5, .35, 'leaf'); bx(m, -6.6, s * 2.6, 19, 20.4, .6, .3, 'yellow'); } bx(m, 9, 0, 9, 13, 5, 1.3, 'leaf', .3); bx(m, -7.4, 2.9, 10.4, 13.4, .25, 1.6, 'white'); }, { moves: t => [0, 0, Math.abs(sin(t * 2.2)) * .8, sin(t * .5) * .3, sin(t * 2.2) * .05, 1], sign: 'CANNOT TIE\nOWN SHOES' });
toy('hottub', 16, m => { const n = 14, p = (i, r, z) => [cos(i / n * 2 * PI) * r, sin(i / n * 2 * PI) * r, z]; for (let i = 0; i < n; i++) { m.quad(p(i, 11, 0), p(i + 1, 11, 0), p(i + 1, 11, 6), p(i, 11, 6), c(i % 2 ? 'brown' : 'dough')); m.tri([0, 0, 5.2], p(i, 11, 5.2), p(i + 1, 11, 5.2), c('water')); } bl(m, 13, 8, 2, 2, 2, 'yellow'); }, { rider: { make: m => { for (let i = 0; i < 3; i++) { const a = i * 2.1; const o = on(m, cos(a) * 6, sin(a) * 6, 0, a + PI); bx(o, 0, 0, 0, 4, 2, 2, 'white'); bx(o, 1.6, 0, 3, 6, 1.5, 1.2, 'white'); bx(o, 3, 0, 3, 4.4, .5, 1, 'pink'); bx(o, 1.9, 0, 5, 5.6, 1.4, 1.35, 'black'); } }, moves: t => [0, 0, 4 + sin(t * 1.5) * .5, 0, 0, 1] }, sign: 'COWS ONLY' });
toy('seesaw', 16, m => bx(m, 0, 0, 0, 5, 1.4, 3, 'navy', 1, .2), { rider: { make: m => { bx(m, 0, 0, -.5, .5, 14, 1.6, 'red'); penguin(on(m, 12, 0, .5, PI)); penguin(on(m, 9, 0, .5, PI)); cow(on(m, -10, 0, .5, 0, .8)); }, moves: t => [0, 0, 5.4, 0, sin(t * 1.1) * .3, 1] }, sign: 'EQUILIBRIUM\nPENDING' });
toy('campfire', 14, m => { for (let i = 0; i < 5; i++) { const a = i / 5 * 2 * PI; penguin(on(m, cos(a) * 9, sin(a) * 9, 0, a + PI)); m.box([cos(a) * 6, sin(a) * 6, 0], a, 2, .12, 3.4, 3.7, c('brown')); bl(m, cos(a) * 3.8, sin(a) * 3.8, 3.6, .6, .7, 'white', 5); } for (let i = 0; i < 3; i++) m.box([0, 0, 0], i * 1.05, 3.4, .5, 0, 1, c('brown')); }, { rider: { make: m => { bl(m, 0, 0, 2.4, 1.8, 3, 'papaya', 6); bl(m, 0, 0, 2.8, 1, 2.2, 'yellow', 5); }, moves: t => [0, 0, 0, t * 3, 0, 1 + sin(t * 11) * .14] } });
toy('flamingos', 15, m => { for (const [x, y, h] of [[-6, -5, .3], [4, -7, 2], [0, 5, -1], [9, 3, 2.7], [-9, 6, 0]]) { const o = on(m, x, y, 0, h); bx(o, 0, 0, 0, 6, .2, .2, 'dough'); bl(o, 0, 0, 7.6, 2.4, 1.8, 'pink'); bx(o, 1.8, 0, 8, 13, .4, .4, 'pink'); bx(o, 2.6, 0, 12.6, 14, 1, .5, 'pink'); bx(o, 3.8, 0, 12.4, 13, .5, .3, 'black'); } }, { moves: calm(0, 0, -.4), sign: 'STANDING ON\nONE LEMMA' });
toy('pirates', 24, m => pond(m, 22), { rider: { make: m => { bx(m, 0, 0, 0, 5, 10, 3.6, 'brown', .5, 1.1); bx(m, -8, 0, 5, 8, 3, 3.6, 'brown'); for (const x of [-3, 4]) { bx(m, x, 0, 5, 25, .4, .4, 'dough'); bx(m, x + .6, 0, 10, 21, .2, 5, 'white'); } bx(m, 4.7, 0, 13, 18, .1, 2, 'black'); penguin(on(m, 0, 0, 5)); person(m, -8, 0, 0, 'red', 8); }, moves: t => [sin(t * .3) * 5, cos(t * .3) * 4, sin(t * 1.2) * .6, sin(t * .2) * .9, sin(t * 1.1) * .08, 1] }, sign: 'ROPE EXPERTS' });
toy('snowman', 11, m => { bl(m, 0, 0, 4, 4.8, 4.6, 'white', 9); bl(m, 0, 0, 10.6, 3.5, 3.4, 'white', 9); bl(m, 0, 0, 15.6, 2.4, 2.4, 'white', 8); bx(m, 0, 0, 16.6, 19, 2.6, 2.6, 'papaya', 1, .8); bx(m, -2.7, 0, 16, 17, .4, 1.8, 'navy'); bx(m, -3, 0, 15, 15.6, 1.4, .3, 'papaya', .2); for (const s of [-1, 1]) m.box([0, s * 6, 0], s * 1.3, 3, .2, 11, 11.5, c('brown')); }, { moves: t => [0, 0, 0, sin(t * .5) * .4, 0, 1], sign: 'NOT MELTING' });
toy('portals', 20, m => { torus(on(m, 0, -14, 10, PI / 2), 8, 1, 'papaya', false, 20, 6); torus(on(m, 0, 14, 10, PI / 2), 8, 1, 'water', false, 20, 6); }, { rider: { make: penguin, moves: t => { const u = mod(t * .45, 1); return [0, u < .5 ? -14 - u * 20 : 24 - u * 20, 4, PI / 2, 0, u < .06 || u > .94 || Math.abs(u - .5) < .05 ? .3 : 1]; } }, sign: 'SHORTCUT\n(DISQUALIFIED)' });
toy('lighthouse', 15, m => { for (let i = 0; i < 5; i++) bx(m, 0, 0, i * 7, i * 7 + 7, 4.4 - i * .4, 4.4 - i * .4, i % 2 ? 'white' : 'red', 1, .92); bx(m, 0, 0, 35, 39, 2, 2, 'yellow'); bx(m, 0, 0, 39, 42, 2.8, 2.8, 'navy', 1, .2); }, { top: { make: m => { for (const s of [-1, 1]) m.quad([0, -.6, -.6], [0, .6, .6], [s * 60, 8, 3], [s * 60, -8, -3], c('yellow').map(v => Math.min(255, v * 1.1))); }, moves: t => [0, 0, 37, t * .9, 0, 1] }, sign: 'NO SEA HERE' });
toy('gnomes', 12, m => { for (const [x, y, k, h] of [[0, 0, 1.6, PI], [6, 6, 1, 3.6], [5, -7, 1.1, 2.6], [-4, 7, .9, 3.4]]) { const o = on(m, x, y, 0, h, k); bx(o, 0, 0, 0, 3.4, 1.5, 1.7, 'water'); bl(o, 0, 0, 4.6, 1.4, 1.4, 'skin'); bx(o, 1, 0, 2, 4.4, .6, 1.1, 'white', 1, 1.2); bx(o, 0, 0, 5.2, 9, 1.5, 1.5, 'red', 1, .1); } }, { sign: 'NEIGHBOURS' });
toy('piano', 14, m => { bx(m, 0, 0, 4, 7, 7, 5, 'navy', .8); bx(m, -7.4, 0, 4, 5, 1.2, 5, 'white'); for (let i = 0; i < 9; i++) bx(m, -7, -4 + i, 5, 5.3, .7, .22, 'black'); for (const [x, y] of [[-6, 4], [-6, -4], [5, 0]]) bx(m, x, y, 0, 4, .4, .4, 'navy'); m.box([2, 4, 0], 0, 5, .3, 7, 14, c('navy')); }, { rider: { make: duck, moves: t => [-13, 0, Math.abs(sin(t * 5)) * .8, 0, sin(t * 5) * .1, .42] }, sign: 'REQUESTS\nIN C MAJOR' });
toy('juggler', 13, m => { person(m, 0, 0, PI, 'violet'); bl(m, 0, 0, 1, 3, 1.4, 'red'); }, { rider: { make: m => { for (let i = 0; i < 4; i++) { const a = i / 4 * 2 * PI; torus(on(m, 0, cos(a) * 5, sin(a) * 6), 1.6, .5, ['yellow', 'mint', 'papaya', 'white'][i], false, 10, 5); } }, moves: t => [-1, 0, 14, 0, 0, 1, t * 2.4] }, sign: 'HOPF OR\nHOPE' });

// ---- places: beside the road, clear of every stretch of it and of the road signs
const TAKEN = [[.325, 25], [.334, 25], [.343, 25], [.06, 25], [.455, -25], [.725, 25], [.83, -25]].map(([f, d]) => beside(f * LENGTH, d));
export const SLOTS = [];
function claim(s, room, d) {
  for (let o = 24 + room; o < 24 + room + 34; o += 6) {
    const [x, y, h] = beside(s, d * o);
    if (clearance(x, y) > 19 + room && TAKEN.every(q => Math.hypot(q[0] - x, q[1] - y) > room + 14) && SLOTS.every(q => Math.hypot(q.x - x, q.y - y) > q.room + room + 12)) return { x, y, h, s: mod(s, LENGTH), d, room };
  }
  return null;
}
const stand = claim(.985 * LENGTH, 34, 1) || claim(.975 * LENGTH, 34, -1); if (stand) SLOTS.push(stand);
for (let s = 150; s < LENGTH - 200; s += 30) {
  if (at(s)[3] > 9 || SLOTS.some(q => Math.abs(q.s - s) < 185)) continue;
  const n = SLOTS.length; let best = null; for (const room of [24, 20, 16, 14]) { best = claim(s, room, n % 2 ? 1 : -1) || claim(s, room, n % 2 ? -1 : 1); if (best) break; }
  if (best) SLOTS.push(best);
}

// ---- always there
const FIXED = [];
if (stand) FIXED.push({ id: 'stand', ...stand, crowd: true, make: m => { for (let r = 0; r < 4; r++) bx(m, 4 + r * 5, 0, 0, 3 + r * 4, 2.5, 30, '#dfe8f0'); for (const y of [-29, 29]) bx(m, 22, y, 0, 30, .6, .6, 'navy'); bx(m, 13, 0, 30, 31, 12, 31, 'papaya'); } });
{ const s = .745 * LENGTH; for (let i = 0; i < 9; i++) FIXED.push({ id: 'penguins', s: s + i * 9, make: penguin, march: t => { const [x, y, h, z] = beside(s + mod(i * 8 - t * 5, 130), 23.5); return [x, y, z + Math.abs(sin(t * 5 + i)) * .5, h + PI, 0, 1, sin(t * 5 + i) * .16]; } }); }
{ const [x, y, h, z] = at(.375 * LENGTH); FIXED.push({ id: 'gantrycow', s: .375 * LENGTH, x, y, h: h + PI / 2, z: z + 24.2, make: cow, moves: t => [0, sin(t * .3) * 11, 0, sin(t * .3 + 1.57) > 0 ? .3 : 2.8, 0, 1] }); }

// ---- fans with signs, wherever there is room
export const FANS = [];
for (let s = 60; s < LENGTH; s += 118) {
  const n = FANS.length, d = n % 2 ? 1 : -1, z = at(s)[3]; if (z > 7 || n >= 18) continue;
  const spot = [d, -d].map(k => beside(s, k * 27)).find(([x, y]) => clearance(x, y) > 23 && SLOTS.every(t => Math.hypot(t.x - x, t.y - y) > t.room + 5));
  if (spot) FANS.push({ s, x: spot[0], y: spot[1], h: spot[2], z, n, shirt: ['papaya', 'yellow', 'pink', 'mint', 'green', 'red'][n % 6] });
}
export { person };

// ---- the cast of the moment
export const shuffled = a => { const b = a.slice(); for (let i = b.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [b[i], b[j]] = [b[j], b[i]]; } return b; };
/** What stands where now: { on: toys with their place, signs: texts of the fans }. */
export const STAGE = { on: [], signs: [], version: 0 };
/** Deal toys to places; those that were just on wait. */
export function recast() {
  const old = new Set(STAGE.on.map(t => t.id)), deck = [...shuffled(TOYS.filter(t => !old.has(t.id))), ...shuffled(TOYS.filter(t => old.has(t.id)))], on_ = FIXED.slice();
  SLOTS.forEach((q, i) => { if (q === stand) return; const k = deck.findIndex(t => t.room <= q.room); if (k >= 0) on_.push({ ...deck.splice(k, 1)[0], x: q.x, y: q.y, h: q.h, s: q.s, d: q.d, slot: i }); });
  STAGE.on = on_; STAGE.signs = shuffled(POSTERS).slice(0, FANS.length); STAGE.version++;
}
recast();

/** Is there room for a tree here? */
export const free = (x, y) => SLOTS.every(t => Math.hypot(t.x - x, t.y - y) > t.room + 9) && FANS.every(f => Math.hypot(f.x - x, f.y - y) > 13);
/** The toys a camera at distance s is about to pass. */
export const nearest = (s, ahead) => STAGE.on.filter(t => { const d = mod(t.s - s, LENGTH); return d > 25 && d < ahead; }).map(t => t.id);

/** A plane that tows the live figures around the circuit. */
export const plane = t => { const a = t * .1, X = (BOX[0] + BOX[2]) / 2, Y = (BOX[1] + BOX[3]) / 2; return [X + cos(a) * 470, Y + sin(a) * 260, 118 + sin(t * .5) * 6, Math.atan2(cos(a) * 260, -sin(a) * 470)]; };
export function planeMesh(m) { bx(m, 0, 0, -2, 2.4, 11, 2, 'red', .6); bx(m, 1.5, 0, 1.4, 2, 2.6, 15, 'white'); bx(m, -10, 0, .6, 1.1, 1.4, 5, 'white'); bx(m, -10, 0, 1, 5.6, 1.5, .4, 'red'); bl(m, 2.6, 0, 2.6, 1.7, 1.6, 'navy'); bx(m, -34, 0, -.1, .1, 23, .12, 'navy'); }

/** What a car does when it feels like it, with seconds: pose(u, o) changes heading h, tilt, roll, height z and size. */
const hump = u => sin(PI * u), smooth = u => u * u * (3 - 2 * u);
export const STUNTS = {
  spin: [1.15, (u, o) => { o.h += smooth(u) * 2 * PI; o.wake = false; }],
  wheelie: [1.9, (u, o) => { const a = hump(u) * .5; o.tilt += a; o.z += sin(a) * 4.6; }],
  hop: [1.05, (u, o) => { o.z += hump(u) * 9; o.tilt += cos(PI * u) * .22; }],
  barrel: [1.3, (u, o) => { o.roll = smooth(u) * 2 * PI; o.z += hump(u) * 11; }],
  backflip: [1.4, (u, o) => { o.tilt += smooth(u) * 2 * PI; o.z += hump(u) * 14; }],
  reverse: [2.6, (u, o) => { o.h += PI * smooth(Math.min(1, Math.min(u, 1 - u) * 5)); }],
  inflate: [2.8, (u, o) => { o.size = 1 + hump(u) * 1.5; }],
  shrink: [2.8, (u, o) => { o.size = 1 - hump(u) * .72; }],
  twowheels: [2.4, (u, o) => { const a = hump(u) * .62; o.roll = a; o.z += sin(a) * 2.8; }],
  shimmy: [2, (u, o) => { o.h += sin(u * 38) * .3 * hump(u); }],
};
