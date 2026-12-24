// node --test web/tests/track.test.mjs
// The circuit is a trefoil: its plan has exactly three crossings, and along the lap the road goes over and under in turn.
// (A reduced alternating diagram with three crossings is the trefoil.) The lattice trefoil of the balloon is checked too.
import test from 'node:test';
import assert from 'node:assert/strict';
import { POINTS, SAMPLES, LENGTH, HALF, KERB, Race, beside } from '../js/track.js';
import { TREFOIL } from '../js/knot.js';
import { BOARDS, SIGNS, GANTRIES } from '../js/scenery.js';
import { TOYS, SLOTS, FANS, STAGE, POSTERS, recast } from '../js/shenanigans.js';
import { ACTS } from '../js/acts.js';
import { MOODS, TURNS } from '../js/moods.js';
import { SPOTTED, SCENES, DUELS, WEATHER, SAGAS, BETS, SMASH } from '../js/script.js';
import { commentary } from '../js/talk.js';
import { Crash, CAR, boxOf, floorAt } from '../js/crash.js';
import { STRAYS } from '../js/strays.js';
import { cow } from '../js/shapes.js';
import { RIVER, LAKES, TREES, shore } from '../js/scenery.js';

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
  for (const o of [...BOARDS, ...SIGNS, ...FANS, ...SLOTS]) for (const p of POINTS) assert.ok(Math.hypot(p[0] - o.x, p[1] - o.y) > HALF + KERB + 3 || Math.abs(p[2] - o.z) > 12, `${o.kind || 'board'} at ${o.s}`);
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
const FACTS = { camp: 'N48', activeCamp: 'N48', unit: 'task', total: 10, verified: 4, vms: 3, nodes: 1e9, perDay: 5, eta: 3, queue: [], steps: 48, targets: 3, forks: 1, radio: [], cars: [{ owner: 'a', rate: 100, share: .5, started: true, label: '1 of 2 tasks', lit: 3, lights: 20 }] };
const good = l => { for (const q of [].concat(l)) if (q !== null) assert.ok(typeof q === 'string' && !/undefined|NaN|null/.test(q) && q.length < 135, String(q)); };
test('every toy and sign has something to be said about it, and the commentators do not run dry', () => {
  for (const o of [...TOYS, ...STAGE.on, ...SIGNS]) assert.ok(SPOTTED[o.id]?.length >= 2, o.id);
  const lines = new Set(); for (let i = 0; i < 60; i++) for (const l of commentary(FACTS).chat()) { good(l); lines.add([].concat(l)[0]); }
  assert.ok(lines.size >= 100, `${lines.size} different openings`);
  Object.values(SPOTTED).flat().forEach(good); Object.values(WEATHER).flat().forEach(good); Object.values(SAGAS).flat().forEach(good); DUELS.forEach(d => good(d('a', 'b')));
  for (const k of [-2, -1, 0, 1, 2]) good(BETS.tally(k)); for (const p of POSTERS) assert.ok(p.split('\n').length <= 2, p);
});
test('the world is dealt anew: other toys, all in a place that is big enough', () => {
  const seen = new Set();
  for (let i = 0; i < 12; i++) { const was = STAGE.on.filter(t => t.slot !== undefined).map(t => t.id); recast(); const on = STAGE.on.filter(t => t.slot !== undefined); assert.equal(new Set(on.map(t => t.id)).size, on.length); assert.ok(on.filter(t => !was.includes(t.id)).length >= 10); for (const t of on) { seen.add(t.id); assert.ok(t.room <= SLOTS[t.slot].room); } }
  assert.equal(seen.size, TOYS.length, 'everybody gets a turn'); for (const m of TURNS) assert.ok(MOODS[m] && WEATHER[m], m);
});
test('every cutscene has dialogue, a camera and a stage, from start to end', () => {
  assert.deepEqual(Object.keys(ACTS).sort(), Object.keys(SCENES).sort());
  for (const id of Object.keys(ACTS)) {
    const r = new Race(); r.set(['a', 'b', 'c'].map((q, i) => ({ id: q, owner: q, rate: 150 + 40 * i, racing: true, started: true, share: .4, label: '4 of 10 tasks', lit: i, lights: 20 }))); const [star, rival] = r.cars, D = 24, act = ACTS[id]({ race: r, star, rival, D });
    assert.ok(act.note); for (let i = 0; i < 8; i++) { const l = commentary(FACTS).scene(id, star, rival); assert.ok(l.length >= 6, id); good(l); }
    let most = 0;
    for (let f = 0; f <= D * 30; f++) {
      const t = f / 30; act.step?.(t); r.step(1 / 30); const v = act.cam(t);
      for (const n of [...v.t, v.dist, v.yaw, v.down, v.focal]) assert.ok(Number.isFinite(n), `${id} camera at ${t}`); assert.ok(v.dist < 420, `${id}: scenery is still there (${v.dist})`);
      const things = act.things(t).filter(Boolean); most = Math.max(most, things.length); for (const o of things) assert.ok((o.mesh || o.car) && o.at.every(Number.isFinite), `${id} thing at ${t}`);
      const o = { x: 0, y: 0, z: 0, h: 0, tilt: 0, roll: 0, size: 1 }; act.pose?.(star, o, t); assert.ok(Object.values(o).every(q => typeof q !== 'number' || Number.isFinite(q)), id);
    }
    assert.ok(most > 0 || act.pose || id === 'photo', id);
  }
});
const finite = o => o.every(q => typeof q !== 'number' || Number.isFinite(q));
test('what is hit flies, lands on the ground and goes back to its place', () => {
  const K = new Crash(), hit = { grip: 1 }, home = [40, 0, 0, 1.2, 1], box = boxOf(cow); K.world([]); let far = 0, high = 0, bumped = false;
  for (let i = 0; i < 60 * 9; i++) {
    const x = Math.min(400, -60 + i * 2.2), car = { id: 'a', x, y: 900, z: 0, h: 0, tilt: 0, roll: 0, s: 0, racing: true };
    K.step(1 / 60, [{ key: 'car:a', kind: 'car', x, y: 900, z: 0, h: 0, box: CAR, ref: hit, color: '#ff0000' }, { key: 'cow', kind: 'thing', x: home[0], y: 900, z: 0, h: home[3], box, ref: {} }]);
    const at = K.thing('cow', [home[0], 900, 0, 1.2, 1]); assert.ok(finite(at)); far = Math.max(far, Math.hypot(at[0] - 40, at[1] - 900)); high = Math.max(high, at[2]); K.car(car); assert.ok(finite(Object.values(car))); bumped ||= Math.hypot(car.x - x, car.z) > 1;
  }
  assert.ok(far > 20 && high > 4, `${far} ${high}`); assert.ok(bumped, 'the car feels it'); assert.deepEqual(K.thing('cow', [40, 900, 0, 1.2, 1]), [40, 900, 0, 1.2, 1]); assert.equal(K.cars.size, 0); assert.equal(K.bits.length, 0);
});
test('a bridge breaks under something large, cars jump the hole, and it mends', () => {
  const i0 = POINTS.findIndex(p => p[2] > 19.9), segs = Array.from({ length: 24 }, (_, k) => { const p = POINTS[i0 + k]; return { kind: 'bridge', id: i0 + k, s: (i0 + k) / SAMPLES * LENGTH, parts: [{ c: [p[0], p[1], p[2] - 1], h: 0, box: { l: 3, w: 18, hz: 1.4 }, spans: [] }] }; }), K = new Crash(); K.world(segs);
  const c = segs[12].parts[0].c; let holes = 0, leap = 0;
  for (let i = 0; i < 60 * 16; i++) { K.step(1 / 60, i < 200 ? [{ key: 'big', kind: 'thing', big: true, x: c[0] - 60 + i * .6, y: c[1], z: 0, h: 0, box: { l: 14, w: 14, z0: 0, z1: 90 }, ref: {} }] : []); holes = Math.max(holes, K.wrecks.size); leap = Math.max(leap, K.leap(segs[12].s)?.[0] || 0); for (const g of segs) if (g.parts[0].body) assert.ok(finite(g.parts[0].body.p)); }
  assert.ok(holes > 4, String(holes)); assert.ok(leap > 5); assert.equal(K.wrecks.size, 0); assert.equal(K.leap(segs[12].s), null); assert.ok(segs.every(g => !g.parts[0].body)); assert.ok(floorAt(c[0], c[1], 21) > 19);
});
test('every obstacle has its lines, and a car goes through it', () => {
  for (const id of Object.keys(STRAYS)) {
    for (const when of ['ahead', 'hit']) for (const f of SMASH[id][when]) good(f('a', 'b'));
    const K = new Crash(), s0 = 1500, lot = STRAYS[id](s0, 0); K.world([]); assert.ok(lot.length && lot.every(o => o.loose && finite(o.at))); let struck = 0;
    for (let i = 0; i < 90; i++) { const [x, y, h, z] = beside(s0 - 120 + i * 3, 0); K.step(1 / 60, [{ key: 'car:a', kind: 'car', x, y, z, h, box: CAR, ref: {}, color: '#ff0000' }, ...lot.map((o, n) => { const b = boxOf(o.mesh), k = o.at[4] ?? 1; return { key: 's' + n, kind: 'thing', loose: true, pile: o.pile, brittle: o.brittle, x: o.at[0], y: o.at[1], z: o.at[2], h: o.at[3], box: { l: b.l * k, w: b.w * k, z0: b.z0 * k, z1: b.z1 * k }, ref: o }; })]); struck = Math.max(struck, K.bodies.size + K.gone.size); }
    assert.ok(struck >= Math.min(3, lot.filter(o => o.pile || o.brittle).length || 3), `${id}: ${struck}`);
  }
  for (const f of SMASH.cars.hit) { good(f('a', 'b')); good(f('a', 'a')); }
});
test('the river runs only under raised road, and no tree stands in the water', () => {
  for (const p of POINTS) if (p[2] < 6) assert.ok(shore(p[0], p[1]) > HALF + KERB, `wet road at ${p}`);
  for (const t of TREES) assert.ok(shore(t.x, t.y) > t.r); assert.ok(RIVER.length > 50 && LAKES.length > 3);
});
