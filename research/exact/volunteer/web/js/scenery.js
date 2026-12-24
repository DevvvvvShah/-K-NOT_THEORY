// What stands beside the road and what is written on it: where each thing goes, and the pictures for boards and signs.

import { NAVY, PAPAYA, WHITE, mod, label } from './draw.js';
import { LENGTH, BOX, beside, bend, clearance } from './track.js';
import { TOYS, free } from './shenanigans.js';

let seed = 11;
const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;

// ---- places. Everything is { x, y, z, h, s }: foot, heading of the road there, and distance along the lap.
const spot = (s, side) => { const [x, y, h, z] = beside(s, side); return { x, y, z, h, s: mod(s, LENGTH), side }; };
export const SIGNS = [
  ...[0, 1, 2].map(n => ({ ...spot(LENGTH * .325 + n * 42, 25), kind: `move${n}`, id: 'moves' })),
  { ...spot(LENGTH * .06, 25), kind: 'unknot', id: 'unknot' }, { ...spot(LENGTH * .455, -25), kind: 'lean', id: 'lean' },
  { ...spot(LENGTH * .725, 25), kind: 'midwalk', id: 'midwalk' }, { ...spot(LENGTH * .83, -25), kind: 'limit', id: 'limit' },
];
/** Boards for the live figures, on the outside of corners, never in the way of another stretch of road. */
export const BOARDS = [];
for (let s = 90; s < LENGTH - 60; s += 118) {
  const b = bend(s), first = Math.abs(b) > 1 / 200 ? -Math.sign(b) : BOARDS.length % 2 ? 1 : -1;
  const p = [first, -first].map(d => spot(s, d * 46)).find(q => clearance(q.x, q.y, s, 160) > 62 && !TOYS.some(t => t.room && Math.sign(q.side) === t.d && mod(t.s - s, LENGTH) < 125) && SIGNS.every(g => Math.hypot(g.x - q.x, g.y - q.y) > 40) && TOYS.every(t => !t.room || Math.hypot(t.x - q.x, t.y - q.y) > t.room + 23));
  if (p) BOARDS.push({ ...p, n: BOARDS.length });
}
export const GANTRIES = [0, .235, .375, .5, .705, .8].map((f, n) => ({ ...spot(f * LENGTH, 0), n }));
/** Figures painted on the road itself. */
export const ROAD_WORDS = [.035, .125, .345, .545, .75, .97].map((f, n) => ({ s: f * LENGTH, n }));
export const BALLOONS = [{ x: 790, y: 500, z: 95 }, { x: 330, y: 560, z: 105 }, { x: 760, y: 215, z: 100 }];

export const TREES = [];
for (let tries = 0; TREES.length < 210 && tries < 4000; tries++) {
  const x = BOX[0] - 260 + rnd() * (BOX[2] - BOX[0] + 520), y = BOX[1] - 260 + rnd() * (BOX[3] - BOX[1] + 520), r = 7 + rnd() * 7;
  if (clearance(x, y) > 38 && free(x, y) && [...BOARDS, ...SIGNS].every(o => Math.hypot(o.x - x, o.y - y) > 34)) TREES.push({ x, y, r, tone: rnd(), cubes: TREES.length % 17 === 3 });
}

// ---- pictures
function sheet(g, x, y, w, h, fill, edge, lw) { g.fillStyle = edge; g.fillRect(x - lw, y - lw, w + 2 * lw, h + 2 * lw); g.fillStyle = fill; g.fillRect(x, y, w, h); }
export const STYLES = [[WHITE, NAVY, NAVY], [PAPAYA, NAVY, NAVY], [NAVY, WHITE, '#c3d3ea']];      // ground, figure, words

/** A board, filling w by h. */
export function drawBoard(g, w, h, kpi, style) {
  const [ground, figure, words] = STYLES[style];
  g.fillStyle = ground; g.fillRect(0, 0, w, h); if (!kpi) return;
  label(g, kpi.big, w / 2, h * .4, h * .56, w * .92, 900, figure); label(g, kpi.small, w / 2, h * .81, h * .2, w * .92, 650, words);
}
export function drawBeam(g, w, h, text, home) { g.fillStyle = home ? PAPAYA : NAVY; g.fillRect(0, 0, w, h); label(g, text, w / 2, h * .54, h * .62, w * .94, 900, home ? NAVY : WHITE); }
/** A placard: one or two lines. */
export function drawPoster(g, w, h, text, n) {
  const lines = text.split('\n'); g.fillStyle = NAVY; g.fillRect(0, 0, w, h); g.fillStyle = [WHITE, '#ffd21f', '#ffe3ef', '#d9f7ec'][n % 4]; g.fillRect(9, 9, w - 18, h - 18);
  lines.forEach((t, i) => label(g, t, w / 2, h * (lines.length > 1 ? .31 + i * .4 : .52), h * (lines.length > 1 ? .36 : .5), w * .86, 900));
}
/** Paint on the road: dark letters with a white edge, so that they read on every colour of road. */
export function drawRoadWords(g, w, h, kpi) {
  g.clearRect(0, 0, w, h); if (!kpi) return;
  for (const [text, y, px, weight] of [[kpi.big, h * .36, h * .5, 900], [kpi.small, h * .79, h * .2, 750]]) {
    g.save(); g.lineJoin = 'round'; g.strokeStyle = WHITE; g.lineWidth = h * .11;
    label(g, text, w / 2, y, px, w * .9, weight, NAVY); g.strokeText(text, w / 2, y); g.fillStyle = NAVY; g.fillText(text, w / 2, y); g.restore();
  }
}
/** A road sign in a square picture of side `a`, foot at the middle of the lower edge, 22 units tall. */
export function drawSign(g, a, kind) {
  const u = a / 22, x = a / 2, y = a;
  g.clearRect(0, 0, a, a); g.lineCap = 'butt'; g.lineJoin = 'round';
  const post = h => { g.fillStyle = NAVY; g.fillRect(x - .5 * u, y - h * u, u, h * u); };
  const words = (t, dy, px, max, color = NAVY, weight = 800) => label(g, t, x, y - dy * u, px * u, max * u, weight, color);
  if (kind.startsWith('move')) {
    post(6); const t = y - 17 * u, c = t + 7.6 * u, n = Number(kind[4]);
    g.beginPath(); g.moveTo(x, t); g.lineTo(x + 7.4 * u, t + 11.6 * u); g.lineTo(x - 7.4 * u, t + 11.6 * u); g.closePath(); g.fillStyle = WHITE; g.fill(); g.strokeStyle = '#d81e2c'; g.lineWidth = 1.4 * u; g.stroke();
    g.strokeStyle = NAVY; g.lineWidth = .8 * u; g.beginPath();
    if (n === 0) { g.moveTo(x - 2.4 * u, c + 2.4 * u); g.bezierCurveTo(x + 4 * u, c - 3 * u, x + .6 * u, c - 5.4 * u, x, c - 2.8 * u); g.bezierCurveTo(x - .6 * u, c - 5.4 * u, x - 4 * u, c - 3 * u, x + 2.4 * u, c + 2.4 * u); }
    else if (n === 1) { g.moveTo(x - 1.6 * u, c - 2.6 * u); g.quadraticCurveTo(x + 3 * u, c, x - 1.6 * u, c + 2.6 * u); g.moveTo(x + 1.6 * u, c - 2.6 * u); g.quadraticCurveTo(x - 3 * u, c, x + 1.6 * u, c + 2.6 * u); }
    else { g.moveTo(x - 3 * u, c + 2.2 * u); g.lineTo(x + 1.6 * u, c - 3 * u); g.moveTo(x + 3 * u, c + 2.2 * u); g.lineTo(x - 1.6 * u, c - 3 * u); g.moveTo(x - 3.4 * u, c + .9 * u); g.lineTo(x + 3.4 * u, c + .9 * u); }
    g.stroke();
  } else if (kind === 'limit') {
    post(7); g.beginPath(); g.arc(x, y - 13 * u, 7 * u, 0, 7); g.fillStyle = WHITE; g.fill(); g.strokeStyle = '#d81e2c'; g.lineWidth = 1.9 * u; g.stroke(); words('24', 12.8, 7, 10, NAVY, 900);
  } else if (kind === 'unknot') {
    post(5); sheet(g, x - 8 * u, y - 20 * u, 16 * u, 15 * u, '#1d6cff', WHITE, .7 * u);
    g.strokeStyle = WHITE; g.lineWidth = 1.3 * u; g.beginPath(); g.ellipse(x, y - 15.4 * u, 3.4 * u, 2.7 * u, 0, 0, 7); g.stroke(); words('UNKNOT', 10, 3, 14, WHITE); words('PARKING ONLY', 7, 2, 14, WHITE, 650);
  } else if (kind === 'midwalk') {
    post(5); sheet(g, x - 7.5 * u, y - 21 * u, 15 * u, 16 * u, '#ffd21f', NAVY, .8 * u); const c = y - 14.8 * u;
    g.strokeStyle = g.fillStyle = NAVY; g.lineWidth = 1.3 * u; g.lineCap = 'round'; g.beginPath(); g.arc(x + .3 * u, c - 3.9 * u, 1.3 * u, 0, 7); g.fill();
    g.beginPath(); g.moveTo(x, c - 1.8 * u); g.lineTo(x - .2 * u, c + 1.2 * u); g.lineTo(x - 2.3 * u, c + 4 * u); g.moveTo(x - .2 * u, c + 1.2 * u); g.lineTo(x + 2.3 * u, c + 3.8 * u); g.moveTo(x - 2.3 * u, c + .4 * u); g.lineTo(x, c - 1.6 * u); g.lineTo(x + 2.3 * u, c); g.stroke();
    words('MIDWALK', 7.2, 2.7, 13.4);
  } else if (kind === 'lean') {
    g.translate(x - 3 * u, y); g.rotate(.2); g.translate(-x, -y); post(7); sheet(g, x - 8.5 * u, y - 17 * u, 17 * u, 10 * u, WHITE, NAVY, .7 * u); words('LEAN CORNER', 13.6, 2.7, 15.4, NAVY, 900); words('no sorry allowed', 9.7, 2.1, 15.4, '#b3121f', 700); g.setTransform(1, 0, 0, 1, 0, 0);
  } else if (kind === 'pretzel') {
    const r = a * .36; g.translate(a / 2, a / 2); g.lineCap = 'round';
    for (const [c, w] of [['#5a2f12', .46], ['#c9772c', .34]]) {
      g.strokeStyle = c; g.lineWidth = r * w; g.beginPath(); g.moveTo(-r * .55, r * .62); g.bezierCurveTo(r * .2, r * .1, r * 1.25, -r * .2, r * .8, -r * .72); g.bezierCurveTo(r * .45, -r * 1.05, 0, -r * .6, 0, -r * .3);
      g.bezierCurveTo(0, -r * .6, -r * .45, -r * 1.05, -r * .8, -r * .72); g.bezierCurveTo(-r * 1.25, -r * .2, -r * .2, r * .1, r * .55, r * .62); g.stroke();
    }
    g.fillStyle = WHITE; for (const [p, q] of [[-.8, -.5], [.75, -.55], [.3, .28], [-.35, .3], [.95, -.2], [-.98, -.15]]) g.fillRect(p * r, q * r, r * .1, r * .1);
    g.setTransform(1, 0, 0, 1, 0, 0);
  }
}
