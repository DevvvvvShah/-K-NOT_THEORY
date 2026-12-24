// node --test web/tests/track.test.mjs
// The circuit is a trefoil: its plan has exactly three crossings, and along the lap the road goes over and under in turn.
// (A reduced alternating diagram with three crossings is the trefoil.) The lattice trefoil of the balloon is checked too.
import test from 'node:test';
import assert from 'node:assert/strict';
import { POINTS, SAMPLES, LENGTH, HALF, KERB, Race } from '../js/track.js';
import { TREFOIL } from '../js/knot.js';
import { BOARDS, SIGNS, GANTRIES } from '../js/scenery.js';
import { TOYS, FANS } from '../js/shenanigans.js';
import { SPOTTED, commentary } from '../js/talk.js';

function crossings() {
  const out = [];
  for (let i = 0; i < SAMPLES; i++) for (let j = i + 2; j < SAMPLES; j++) {
    if (i === 0 && j === SAMPLES - 1) continue;
    const a = POINTS[i], b = POINTS[i + 1], c = POINTS[j], d = POINTS[j + 1], r = [b[0] - a[0], b[1] - a[1]], s = [d[0] - c[0], d[1] - c[1]], w = r[0] * s[1] - r[1] * s[0];
    if (!w) continue;
    const t = ((c[0] - a[0]) * s[1] - (c[1] - a[1]) * s[0]) / w, u = ((c[0] - a[0]) * r[1] - (c[1] - a[1]) * r[0]) / w;
    if (t >= 0 && t < 1 && u >= 0 && u < 1) out.push({ i, j, zi: a[2], zj: c[2] });
  }
  return out;
}

test('the circuit is a trefoil', () => {
  const xs = crossings();
  assert.equal(xs.length, 3);
  const passes = xs.flatMap(x => [[x.i, x.zi > x.zj], [x.j, x.zj > x.zi]]).sort((p, q) => p[0] - q[0]).map(p => p[1]);
  for (let k = 0; k < 6; k++) assert.notEqual(passes[k], passes[(k + 1) % 6], 'over and under in turn');
  // Every crossing pairs the 1st pass with the 4th, the 2nd with the 5th, the 3rd with the 6th: no loop can be untwisted.
  const order = xs.flatMap(x => [x.i, x.j]).sort((p, q) => p - q);
  for (const x of xs) assert.equal((order.indexOf(x.j) - order.indexOf(x.i)), 3);
});
test('bridges leave room for the cars below', () => { for (const x of crossings()) assert.ok(Math.abs(x.zi - x.zj) > 19.5, `${x.zi} and ${x.zj}`); });
test('nothing stands on the road', () => {
  for (const o of [...BOARDS, ...SIGNS, ...FANS, ...TOYS.filter(t => t.room)]) for (const p of POINTS) assert.ok(Math.hypot(p[0] - o.x, p[1] - o.y) > HALF + KERB + 3 || Math.abs(p[2] - o.z) > 12, `${o.kind || 'board'} at ${o.s}`);
  for (const g of GANTRIES) for (const x of crossings()) for (const k of [x.i, x.j]) assert.ok(Math.abs(k / SAMPLES * LENGTH - g.s) > 60, 'no gantry under a bridge');
  assert.ok(BOARDS.length >= 16);
});
test('the balloon is a lattice path of 24 different points and unit steps', () => {
  assert.equal(new Set(TREFOIL.map(String)).size, 24);
  TREFOIL.forEach((p, i) => { const q = TREFOIL[(i + 1) % 24]; assert.equal(p.reduce((s, v, k) => s + Math.abs(v - q[k]), 0), 1); });
});
test('a faster run laps faster, and cars pass each other', () => {
  const r = new Race(); r.set([{ id: 'a', rate: 190, racing: true }, { id: 'b', rate: 330, racing: true }, { id: 'c', rate: 0, racing: false }]);
  let passes = 0; for (let i = 0; i < 60 * 90; i++) { r.step(1 / 60); passes += r.events.splice(0).filter(e => e.by.id === 'b').length; }
  const laps = id => r.get(id).laps; assert.ok(laps('b') > laps('a') && laps('a') >= 3); assert.equal(laps('c'), 0); assert.ok(passes >= 1);
});
test('every toy and sign has something to be said about it, and the commentators do not run dry', () => {
  for (const o of [...TOYS, ...SIGNS]) assert.ok(SPOTTED[o.id]?.length >= 2, o.id);
  const facts = { camp: 'N48', activeCamp: 'N48', unit: 'task', total: 10, verified: 4, vms: 3, nodes: 1e9, perDay: 5, eta: 3, queue: [], steps: 48, targets: 3, forks: 1, radio: [], cars: [{ owner: 'a', rate: 100, share: .5, started: true, label: '1 of 2 tasks' }] };
  const lines = new Set(); for (let i = 0; i < 60; i++) for (const l of commentary(facts).chat()) lines.add([].concat(l)[0]);
  assert.ok(lines.size >= 50, `${lines.size} different openings`);
  for (const l of [...lines, ...Object.values(SPOTTED).flat(2)]) assert.ok(!/undefined|NaN|null/.test(l) && l.length < 135, l);
});
