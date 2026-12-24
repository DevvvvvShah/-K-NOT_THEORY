// Cutscenes. The director deals them from a shuffled deck; the dialogue is in script.js (SCENES, one entry per act) and
// sets how long an act lasts. An act is make({ race, star, rival, D, crash }) and returns
//   cam(t)          the camera, from view(eye, target, focal)
//   things(t)       models on stage: { mesh, at: [x, y, z, heading, scale, tilt, roll], glow?, car? (a colour) }
//   step?(t)        moves the race: race.tempo (time), car.hold (0 stops a car, 1 lets it go), queue()
//   pose?(c, o, t)  changes how a car is drawn: o.x, y, z, h, tilt, roll, size, hidden
//   soft            nothing on stage is solid (crash.js); otherwise the cast is, except for the star's own car. A thing
//                   with loose: true can be hit by the rest of the cast too; crash.puff and crash.blast make a mess
//   note            the caption; mood? forces the weather; needs?(race) says whether it can be played now
// t runs in seconds from 0 to D. Nothing an act does outlives it: the director resets tempo and hold.

import { clamp, mix, mod } from './draw.js';
import { LENGTH, at, beside, bend, clearance } from './track.js';
import * as S from './shapes.js';

const { sin, cos, abs, max, min, PI, hypot, atan2, asin } = Math;
const smooth = u => { const q = clamp(u, 0, 1); return q * q * (3 - 2 * q); };
/** 0 before a, 1 after b, smooth between. */
const ramp = (t, a, b) => smooth((t - a) / (b - a));
/** Camera from an eye to a target, with the focal length in picture heights. */
export function view(eye, target, focal = 1.2, lift = -.04) { const d = target.map((v, i) => v - eye[i]), dist = max(.1, hypot(...d)); return { t: target, dist, yaw: atan2(d[1], d[0]), down: asin(clamp(-d[2] / dist, -1, 1)), focal, roll: 0, lift }; }
const P = (s, side = 0, dz = 0) => { const [x, y, h, z] = beside(s, side); return [x, y, z + dz, h]; };
const pt = (s, side, dz) => P(s, side, dz).slice(0, 3);
/** A quiet place on the road ahead of s: low, fairly straight, nothing overhead. */
function ground(s, ahead = 620) { for (let q = s + ahead; q < s + ahead + LENGTH; q += 24) if (at(q)[3] < 5 && abs(bend(q)) < 1 / 170 && clearance(...at(q).slice(0, 2), q, 150) > 75) return mod(q, LENGTH); return mod(s + ahead, LENGTH); }
/** Cars come to a stand in single file before s. */
function queue(race, s, base = 16) { race.racing.map(c => [mod(s - c.s, LENGTH), c]).filter(q => q[0] < 1300).sort((a, b) => a[0] - b[0]).forEach(([gap, c], i) => { c.hold = clamp((gap - base - i * 22) / 210, 0, 1); }); }
const go = race => { for (const c of race.cars) c.hold = 1; };
/** Do something once, at time `when`. */
const cue = (done, when, t, f) => { if (t >= when && !done.has(when)) { done.add(when); f(); } };
const QUIET = { puff() {}, blast() {} };
const DUST = '#e6dcc6';
const LOBES = { left: [250, 640], right: [1080, 470], top: [610, 215] };       // open country inside the loops

export const ACTS = {
  penguins: ({ race, star, D }) => {
    const s = ground(star.s, 520), done = D * .8;
    return { note: 'Unscheduled crossing', step: t => { race.tempo = .75; if (t < done) queue(race, s, 20); else go(race); },
      cam: t => view(pt(s + 44 - t * .9, 17 - t * .5, 6.5), pt(s - 14, -2, 3), 1.15),
      things: t => Array.from({ length: 10 }, (_, i) => { const late = i === 9 ? 5 : 0, side = -32 + (t - i * .85 - late) * (i === 9 ? 9 : 5.2), [x, y, z, h] = P(s + (i % 2) * 2.4, side); return side < -31 || side > 60 ? null : { mesh: S.penguin, at: [x, y, z + abs(sin(t * 6 + i)) * .5, h + PI / 2, 1.05, 0, sin(t * 6 + i) * .14] }; })
        .concat([3, 7].map(i => { const side = -34.6 + (t - i * .85) * 5.2, [x, y, z, h] = P(s + (i % 2) * 2.4, side); return side < -31 || side > 58 ? null : { mesh: S.suitcase, at: [x, y, z, h + PI / 2, .9] }; })) };
  },
  abduction: ({ race, star, D }) => {
    const up = t => ramp(t, D * .22, D * .42) * (1 - ramp(t, D * .74, D * .9)), ship = t => P(star.s, star.side, 52 + (1 - ramp(t, 0, D * .14)) * 120 + ramp(t, D * .92, D) * 260);
    return { note: 'Not in the rulebook', soft: true, step: t => { race.tempo = .5; star.hold = 1 - .85 * up(t); },
      pose: (c, o, t) => { if (c === star) { const u = up(t); o.z += u * 31; o.h += u * t * 1.6; o.roll = sin(t * 2) * .35 * u; o.wake = u < .05; } },
      cam: t => { const [x, y, z, h] = P(star.s - 80, 11, 15 + up(t) * 7); return view([x, y, z], [...P(star.s, star.side, 9 + up(t) * 17)].slice(0, 3), 1.05); void h; },
      things: t => { const [x, y, z, h] = ship(t); return [{ mesh: S.saucer, at: [x, y, z, h + t * 1.5, 1] }, t > D * .14 && t < D * .92 && { mesh: S.tractorBeam, at: [x, y, z - 48, 0, 1], glow: true }]; } };
  },
  duckroll: ({ race, star, D }) => {
    const gap = t => 74 - ramp(t, D * .2, D * .6) * 40 + ramp(t, D * .8, D) * 120;
    return { note: 'Do not look back', step: () => { race.tempo = .62; star.hold = 1.12; },
      cam: t => view(pt(star.s + 46, 9, 8), pt(star.s - 16, 0, 9 + sin(t * 9) * .3), 1),
      things: t => { const [x, y, z, h] = P(star.s - gap(t), sin(t * 1.3) * 4); return [{ mesh: S.rollingDuck, at: [x, y, z + 15 + abs(sin(t * 4)) * 2, h, 1.55, -t * 5.2] }]; } };
  },
  cowdrop: ({ race, star, D }) => {
    const s = ground(star.s, 560), cows = Array.from({ length: 9 }, (_, i) => ({ s: s + (i * 37 % 90) - 20, side: [-26, 27, -9, 29, 8, -30, 24, -24, 1][i], d: i * D * .055, h: i * 1.7 }));
    return { note: 'Weather: cows', step: t => { race.tempo = .5; if (t > D * .3 && t < D * .82) queue(race, s - 40); else go(race); },
      cam: t => view(pt(s - 92, -2, 5), pt(s + 10, 0, 36 - ramp(t, D * .3, D * .8) * 27), 1),
      things: t => cows.map(q => { const [x, y, z, h] = P(q.s, q.side), fall = max(0, 96 - max(0, t - q.d) * 11), walk = max(0, t - q.d - 9) * 3; return t < q.d ? null : { mesh: fall > .5 ? S.chuteCow : S.cow, at: [x - sin(h) * walk * Math.sign(q.side || 1), y + cos(h) * walk * Math.sign(q.side || 1), z + fall, h + q.h + (fall > .5 ? sin(t + q.h) * .5 : 0), 1, sin(t * 1.6 + q.h) * (fall > .5 ? .12 : 0)] }; }) };
  },
  pitstop: ({ race, star, D }) => {
    const s = ground(star.s, 420), work = t => ramp(t, D * .3, D * .36) * (1 - ramp(t, D * .76, D * .8)), where = t => (t > D * .28 && t < D * .82 ? 1 : 0);
    return { note: 'Pit stop', soft: true, step: t => { race.tempo = .7; const gap = mod(s - star.s, LENGTH); star.hold = t > D * .8 ? 1 : gap < 900 ? clamp(gap / 230, 0, 1) : 0; },
      pose: (c, o, t) => { if (c === star) { o.z += work(t) * 2.2; o.tilt += work(t) * .06; } },
      cam: t => { const a = .7 + t * .16, [x, y, z] = P(star.s, star.side, 3), r = 29; return view([x + cos(a) * r, y + sin(a) * r, z + 12], [x, y, z], 1.2); },
      things: t => !where(t) ? [] : Array.from({ length: 6 }, (_, i) => { const a = i / 6 * 2 * PI + .4, busy = work(t), [x, y, z] = P(star.s, star.side), r = 9 + (1 - busy) * 14; return { mesh: S.penguin, at: [x + cos(a) * r, y + sin(a) * r, z + abs(sin(t * 9 + i * 2)) * 1.3 * busy, a + PI + sin(t * 7 + i) * .4 * busy, 1] }; }).concat([{ mesh: S.jack, at: [...P(star.s - 9, star.side), 1] }]) };
  },
  rocketsnail: ({ race, star, D }) => {
    const rel = t => -150 + ramp(t, D * .12, D * .55) * 118 + max(0, t - D * .55) ** 2 * 46;
    return { note: 'Brute force, revised', step: () => { race.tempo = .5; },
      cam: t => view(pt(star.s - 66 + ramp(t, D * .6, D) * 16, -6, 12), pt(star.s + 22, 2, 3), 1.05),
      things: t => { const [x, y, z, h] = P(star.s + rel(t), star.side > 0 ? -7 : 8), k = 1.15 + sin(t * 31) * .2; return [{ mesh: S.rocketSnail, at: [x, y, z + abs(sin(t * 13)) * .5, h, 1.15] }, ...[-1, 1].map(q => ({ mesh: S.flame, at: [x - cos(h) * 9.4 - sin(h) * q * 5.3, y - sin(h) * 9.4 + cos(h) * q * 5.3, z + 5.2, h, k], glow: true }))]; } };
  },
  serpent: ({ race, star, D, crash = QUIET }) => {
    const s = ground(star.s, 640), leap = D / 4, done = new Set();
    return { note: 'Nessie, probably', step: t => { for (let i = 0; i < 4; i++) for (const e of [0, 1]) cue(done, i * leap + .05 + e * leap * .57, t, () => crash.puff(...pt(s + 8, (i % 2 ? 1 : -1) * (e ? -1 : 1) * -78, 0), DUST, 30)); race.tempo = .5; if (t < D * .8) queue(race, s - 50); else go(race); },
      cam: t => view(pt(s - 122, 9, 9), pt(s, 0, 16 + sin(t * .7) * 2), .95),
      things: t => { const n = 24, dir = Math.floor(t / leap) % 2 ? -1 : 1, u = (t % leap) / leap; return Array.from({ length: n }, (_, i) => { const q = u * 1.75 - i * .031; if (q < 0 || q > 1) return null; const f = v => { const [x, y, , h] = P(s + 8, dir * (-78 + v * 156)); return [x, y, sin(v * PI) * 46 - 8, h]; }, a = f(q), b = f(min(1, q + .02)), yaw = a[3] + dir * PI / 2, tilt = atan2(b[2] - a[2], hypot(b[0] - a[0], b[1] - a[1])); return { mesh: i ? S.serpentPart : S.serpentHead, at: [a[0], a[1], a[2], yaw, (i ? 1.3 - i * .036 : 1.5), tilt] }; }); } };
  },
  colossus: ({ race, star, D, crash = QUIET }) => {
    const done = new Set();
    const path = t => { const u = t / D, a = LOBES.left, b = LOBES.right; return [mix(a[0], b[0], u * .8 + .06), mix(a[1], b[1], u * .8 + .06)]; };
    return { note: 'Large pedestrian', step: t => { race.tempo = .42; const n = Math.floor(t / 1.5); if (n) cue(done, n * 1.5, t, () => { crash.puff(...path(t), 0, DUST, 34); crash.jolt += 1.6; }); },
      cam: t => { const [x, y] = path(t), a = -.2 + .55 - t * .012, shake = max(0, 1 - mod(t, 1.5) * 4) * .7; return view([x + cos(a) * 190, y + sin(a) * 190, 12 + shake + sin(t * 40) * shake * .4], [x, y, 46], 1); },
      things: t => { const [x, y] = path(t), f = atan2(LOBES.right[1] - LOBES.left[1], LOBES.right[0] - LOBES.left[0]); return [{ mesh: S.giantPenguin, at: [x, y, abs(sin(t / 1.5 * PI)) * 7, f, 13, 0, sin(t / 1.5 * PI) * .12] }]; } };
  },
  doughnut: ({ race, star, D, crash = QUIET }) => {
    const done = new Set();
    const s = ground(star.s, 760), fall = t => { const q = t - D * .1; if (q < 0) return 240; const a = 240 - 95 * q * q; if (a > 0) return a; const b = q - 1.59; return max(0, abs(sin(b * 3.4)) * 26 * Math.exp(-b * 1.3)); };
    return { note: 'Genus one', soft: true, pose: (c, o) => { const g = mod(c.s - s + LENGTH / 2, LENGTH) - LENGTH / 2; if (c.racing && abs(g) < 64) { const u = g / 64 * PI / 2; o.z += 15 * cos(u) ** 2; o.tilt -= .3 * sin(2 * u); o.wake = false; const k = 1 - cos(u) ** 2, [x, y] = P(s + g, c.side * k); o.x = x; o.y = y; } },
      step: t => { for (const [i, w] of [[0, 1.59], [1, 2.51], [2, 3.44]]) cue(done, D * .1 + w, t, () => { crash.puff(...pt(s, 0, 0), i ? DUST : '#ffd9ea', 40 - i * 10); crash.scatter?.(...pt(s, 0, 3), 16 - i * 5, [0, 0], ['#ff8ac2', '#c9772c', '#ffffff', '#ffd21f'], 1.2, 20); crash.jolt += 3 - i; }); race.tempo = .42; if (t < D * .5) queue(race, s - 60); else go(race); },
      cam: t => view(pt(s - 105 + ramp(t, D * .5, D) * 34, 7, 11), pt(s, 0, 19 + min(40, fall(t) * .3)), .95),
      things: t => { const [x, y, z, h] = P(s, 0); return [{ mesh: S.standingDough, at: [x, y, z + 24 + fall(t), h + PI / 2, 1, 0, sin(t * 3) * .04 * Math.exp(-max(0, t - D * .4) * .3)] }]; } };
  },
  launch: ({ race, D, crash = QUIET }) => {
    const done = new Set();
    const [X, Y] = LOBES.right, T = D * .6, z = t => (t < T ? 0 : 5.5 * (t - T) ** 2.1);
    return { note: 'T minus 24 steps', step: t => { race.tempo = .45; cue(done, T, t, () => crash.blast(X, Y, 1, 150, 52)); if (t > T && t < T + 3) crash.jolt = 2.2; },
      cam: t => { const a = 2.5 + t * .02, e = [X + cos(a) * 150, Y + sin(a) * 150, 9 + min(60, z(t) * .22)]; return view(e, [X, Y, 30 + min(330, z(t))], 1.05); },
      things: t => { const Z = z(t), shake = t > T - 2 ? .5 : 0; return [{ mesh: S.rocket, at: [X + sin(t * 47) * shake, Y + cos(t * 41) * shake, Z, 0, 1.25] }, t > T - 1.2 && { mesh: S.flames, at: [X, Y, Z, t * 9, 1.1 + sin(t * 37) * .25] },
        ...Array.from({ length: 12 }, (_, i) => { const q = t - T + 1 - i * .12; return q > 0 && { mesh: S.smoke, at: [X + cos(i * 2.4) * (8 + q * 9), Y + sin(i * 2.4) * (8 + q * 9), 1 + q * 1.2, i + q * .2, min(3.4, .6 + q * .8)] }; })]; } };
  },
  frozen: ({ race, star, D }) => ({ note: 'One millisecond, in full', soft: true, step: t => { race.tempo = mix(1, .012, ramp(t, 0, 1.4)) + ramp(t, D * .92, D); },
    pose: (c, o, t) => { const u = ramp(t, .3, 1.6) * (1 - ramp(t, D * .92, D)); if (c === star) { o.z += 6.5 * u; o.tilt += .3 * u; o.roll = -.22 * u; } else if (c.racing) { o.z += 1.5 * u; o.roll = .1 * u; } },
    cam: t => { const a = t / D * 2 * PI * 1.1 + 1, [x, y, z] = P(star.s, star.side, 9); return view([x + cos(a) * 38, y + sin(a) * 38, z + 4 + sin(a * .7) * 5], [x, y, z], 1.15); },
    things: t => { const [x, y, z] = P(star.s, star.side, 8); return Array.from({ length: 22 }, (_, i) => ({ mesh: i % 5 ? S.smoke : S.duck, at: [x + cos(i * 2.4) * (11 + i % 7 * 3), y + sin(i * 2.4) * (11 + i % 5 * 4), z - 6 + i * 37 % 19, i + t * .1, i % 5 ? .16 : .13, i] })); } }),
  photo: ({ race, star, rival, D }) => ({ note: 'Photo finish, no finish', soft: true, step: t => { const gap = rival ? mod(rival.s - star.s, LENGTH) : 0, near = !rival || gap < 9 || gap > LENGTH / 2; race.tempo = near ? .2 : t < 6 ? 1 : .5; if (rival) { star.hold = near ? rival.cruise / star.cruise : 2.1; rival.hold = near ? 1 : .55; } },
    cam: t => { const gap = rival ? mod(rival.s - star.s, LENGTH) : 0, s = star.s + (gap < 60 ? gap / 2 : 0); return view(pt(s + 27 - t * .7, 12.5, 4.2), pt(s + 3, 0, 2.6), 1.05); }, things: () => [] }),
  wedding: ({ race, D }) => {
    const [X, Y] = LOBES.left;
    return { note: 'Tying the knot', soft: true, mood: 'golden', step: () => { race.tempo = .7; },
      cam: t => { const a = PI + .5 - t * .05; return view([X + cos(a) * 52, Y + sin(a) * 52, 27], [X - 2, Y, 8], 1.2); },
      things: t => { const kiss = ramp(t, D * .72, D * .78); return [{ mesh: S.arch, at: [X, Y, 0, 0, 1.25] }, { mesh: S.cow, at: [X + 6, Y, 0, PI, 1.1] }, ...[-1, 1].map(q => ({ mesh: S.penguin, at: [X - 4, Y + q * (3 - kiss * 1), abs(sin(t * 3 + q)) * .3 + kiss * abs(sin(t * 8)) * 2, -q * PI / 2 * (.35 + kiss * .65), 1.35] })),
        ...Array.from({ length: 12 }, (_, i) => { const r = 13 + Math.floor(i / 4) * 6, side = (i % 4 - 1.5) * 9 + ((i % 4) < 2 ? -4 : 4); return { mesh: i % 5 === 3 ? S.duck : i % 5 === 4 ? S.cat : S.penguin, at: [X - r, Y + side, abs(sin(t * 5 + i)) * (kiss * 3 + .2), 0, i % 5 === 3 ? .45 : i % 5 === 4 ? .8 : 1] }; }),
        ...(kiss > .5 ? Array.from({ length: 26 }, (_, i) => ({ mesh: S.smoke, at: [X - 6 + cos(i * 2.4) * (i % 9) * 2.6, Y + sin(i * 2.4) * (i % 9) * 2.6, 34 - mod((t - D * .72) * 7 + i * 1.7, 34), i + t, .13] })) : [])]; } };
  },
  streaker: ({ race, star, D }) => {
    const s0 = ground(star.s, 540), s = t => s0 - 60 + t * 9, w = t => sin(t * 1.4) * 13;
    return { note: 'Pitch invasion', step: t => { race.tempo = .6; if (t < D * .86) queue(race, s0 - 110); else go(race); },
      cam: t => view(pt(s(t) + 48, 16, 10), pt(s(t) - 6, w(t) * .5, 5), 1.05),
      things: t => { const [x, y, z, h] = P(s(t), w(t)); return [{ mesh: S.plainRing, at: [x, y, z + 10.7 + abs(sin(t * 3)) * 2, h + cos(t * 1.4) * .5, 1, -t * 1.4] }, ...Array.from({ length: 5 }, (_, i) => { const d = 14 + i * 6 + sin(t * 2 + i) * 3, [a, b, q, g] = P(s(t) - d, w(t - .5 - i * .14) + (i % 2 ? 2 : -2)), trip = i === 2 && mod(t, 5) < 1; return { mesh: S.penguin, at: [a, b, q + abs(sin(t * 11 + i)) * 1.3 + (trip ? .8 : 0), g, 1, trip ? -1.4 : -.25, sin(t * 11 + i) * .16] }; })]; } };
  },
  safetysnail: ({ race, star, D }) => {
    let s = null; const speed = 26;
    return { note: 'Safety snail deployed', step: t => { race.tempo = .7; s ??= star.s + 260; const q = s + t * speed; if (t < D * .84) race.racing.map(c => [mod(q - c.s, LENGTH), c]).filter(v => v[0] < 1500).sort((a, b) => a[0] - b[0]).forEach(([gap, c], i) => { c.hold = clamp((gap - 24 - i * 22) / 150, 0, 1) + speed / max(1, c.cruise) * .8; }); else go(race); },
      cam: t => { const q = (s ?? star.s + 260) + t * speed; return view(pt(q + 40, 10, 8), pt(q - 12, 0, 4), 1.05); },
      things: t => { const q = (s ?? star.s + 260) + t * speed, [x, y, z, h] = P(q); return [{ mesh: S.snail, at: [x, y, z, h, 1.3] }, { mesh: S.siren, at: [x - cos(h) * 1.5, y - sin(h) * 1.5, z + 11.6, h, 1.1 + (mod(t, .6) < .3 ? .35 : 0)] }, { mesh: S.tractorBeam, at: [x - cos(h) * 1.5, y - sin(h) * 1.5, z + 12, t * 6, .16], glow: true }]; } };
  },
  cowdriver: ({ race, star, D }) => {
    const rel = t => -60 + ramp(t, 0, D * .3) * 62 + ramp(t, D * .82, D) * 190, side = star.side > 0 ? -6 : 7;
    return { note: 'Late entry: number 0', step: () => { race.tempo = .5; },
      cam: t => view(pt(star.s + 44, side * .2 - 3, 9), pt(star.s + rel(t) * .35 - 2, side * .5, 3.4), 1.1),
      things: t => { const [x, y, z, h] = P(star.s + rel(t), side), k = sin(t * 2.2) * .08; return [{ car: '#c6d9e6', at: [x, y, z, h + k, 1.25] }, { mesh: S.cow, at: [x - cos(h) * .8, y - sin(h) * .8, z + 1.4 + abs(sin(t * 8)) * .2, h + k, .82] }]; } };
  },
  interview: ({ race, star }) => ({ note: 'Live interview', soft: true, step: () => { race.tempo = .45; },
    pose: (c, o, t) => { if (c === star) o.tilt += sin(t * 7) * .015; },
    cam: t => { const [x, y, z, h] = P(star.s, star.side, 2.6), a = h + .55 + sin(t * .3) * .3; return view([x + cos(a) * 24, y + sin(a) * 22, z + 3.4], [x, y, z], 1.15); },
    things: t => { const [x, y, z, h] = P(star.s + 5, star.side - 6.5); return [{ mesh: S.penguin, at: [x, y, z + abs(sin(t * 12)) * .7, h + PI / 2 + .5, .95, 0, sin(t * 12) * .12] }]; } }),
  disco: ({ race, star, D }) => ({ note: 'Unplanned disco', soft: true, mood: 'disco', step: () => { race.tempo = .5; },
    pose: (c, o, t) => { if (c.racing) { o.z += abs(sin(t * 4.2 + c.s)) * 3; o.h += sin(t * 2.1) * .5; o.roll = sin(t * 4.2) * .2; } },
    cam: t => { const [x, y, z, h] = P(star.s, 0, 5), a = h + 2.4 + sin(t * .4); return view([x + cos(a) * 52, y + sin(a) * 52, z + 11], [x, y, z + 7], 1); },
    things: t => [...[-1, 1].flatMap(q => Array.from({ length: 5 }, (_, i) => { const [x, y, z, h] = P(star.s - 22 + i * 13, q * 14.5); return { mesh: i % 5 === 2 ? S.cow : S.penguin, at: [x, y, z + abs(sin(t * 4.2 + i)) * 2.6, h - q * PI / 2 + sin(t * 4.2 + i) * .8, 1, 0, sin(t * 4.2) * .25] }; })), (([x, y, z]) => ({ mesh: S.discoBall, at: [x, y, z + 34, t * 1.5, .8] }))(P(star.s + 14))] }),
  troll: ({ race, star, D }) => {
    const s = ground(star.s, 560), go_ = D * .8;
    return { note: 'Toll: one lemma', step: t => { race.tempo = .7; if (t < go_) queue(race, s - 26); else go(race); },
      cam: t => view(pt(s - 96, 13, 13), pt(s - 10, -1, 8), 1.15),
      things: t => { const away = ramp(t, D * .74, D * .82), [x, y, z, h] = P(s, -30 + (ramp(t, 0, D * .12) - away) * 27); return [{ mesh: S.troll, at: [x, y, z + abs(sin(t * 5)) * (t < D * .12 || away > .02 ? 1.6 : 0), h + PI - (away > .02 ? 1.2 : 0) + sin(t * 1.1) * .12, 1.15] }]; } };
  },
  trebuchet: ({ race, star, D, crash = QUIET }) => {
    const done = new Set();
    const [X, Y] = LOBES.top, shot = D / 5, a0 = 2.5;
    return { note: 'Bovine ballistics', step: t => { race.tempo = .45; for (let i = 0; i < 5; i++) cue(done, i * shot + .36 * shot + 3.36, t, () => { crash.puff(X - cos(a0) * 119, Y - sin(a0) * 119, 1, DUST, 26); crash.jolt += 1.5; }); },
      cam: t => { const q = max(0, (mod(t, shot) / shot - .36) * shot), f = mix(26, 92, ramp(q, .4, 3)); return view([X + 118, Y + 92, 32], [X + f * .8, Y - f * .6, 25 + sin(min(1, q / 3.4) * PI) * 14 - ramp(q, 2, 3.4) * 13], .95); },
      things: t => { const u = mod(t, shot) / shot, arm = -.62 + ramp(u, .28, .4) * 2.1 - ramp(u, .75, 1) * 2.1, q = (u - .36) * shot, out = [{ mesh: S.trebuchet, at: [X, Y, 0, a0 + PI, 1] }, { mesh: S.throwArm, at: [X, Y, 22, a0, 1, arm] }, ...[0, 1, 2].map(i => ({ mesh: S.penguin, at: [X - 16 + i * 7, Y + 20, abs(sin(t * 6 + i)) * (q > 0 ? 3 : .4), -1.4, 1.1] }))]; out.push(...[4, 3, 2, 1].flatMap((n, r) => Array.from({ length: n }, (_, i) => { const e = 112 + r * .2, v = (i - (n - 1) / 2) * 6.6; return { mesh: S.crate, loose: true, pile: 'wall', at: [X - cos(a0) * e - sin(a0) * v, Y - sin(a0) * e + cos(a0) * v, r * 6, a0, 1.4] }; })));
        if (q > 0) out.push({ mesh: S.cow, at: [X - cos(a0) * (8 + q * 33), Y - sin(a0) * (8 + q * 33), max(0, 46 + q * 30 - q * q * 13), q < 3.6 ? q * 3 : 10.8, 1.3, q < 3.6 ? q * 4 : 0] }); else out.push({ mesh: S.cow, at: [X + cos(a0) * cos(arm) * 28, Y + sin(a0) * cos(arm) * 28, 23 + sin(arm) * 28, a0, 1.1, arm] }); void star; return out; } };
  },
  laser: ({ race, star, D }) => {
    const hunt = t => -34 + sin(t * 1.9) * 7 + ramp(t, D * .7, D * .78) * 31;
    return { note: 'Who has the laser?', step: () => { race.tempo = .5; },
      cam: t => view(pt(star.s + 40, 11, 10), pt(star.s - 10, 0, 5), 1),
      things: t => { const [x, y, z, h] = P(star.s + hunt(t), star.side + sin(t * 1.3) * 4), d = P(star.s + 13 + sin(t * 3.1) * 6, sin(t * 2.3) * 9), b = abs(sin(t * 4.5)); return [{ mesh: S.cat, at: [x, y, z + b * 5, h, 2.1, (b - .5) * -.35] }, { mesh: S.redDot, at: [d[0], d[1], d[2], 0, 1], glow: true }]; } };
  },
  giant: ({ race, star, D }) => {
    const k = t => 1 + 5 * ramp(t, D * .15, D * .4) * (1 - ramp(t, D * .84, D * .97));
    return { note: 'Same shape, larger', step: () => { race.tempo = .45; }, pose: (c, o, t) => { if (c === star) o.size = k(t); else if (c.racing) o.size = 1 - .45 * ramp(t, D * .2, D * .4) * (1 - ramp(t, D * .84, D * .97)); },
      cam: t => view(pt(star.s + 60 + k(t) * 12, 15, 5 + k(t) * 2.5), pt(star.s, star.side, 2 + k(t) * 2.4), .95), things: () => [] };
  },
  conga: ({ race, star, D }) => {
    const s0 = ground(star.s, 480);
    return { note: 'A closed path of friends', step: t => { race.tempo = .6; if (t < D * .85) queue(race, s0 - 60); else go(race); },
      cam: t => view(pt(s0 + 58, 15, 14), pt(s0 - 4, 0, 4), 1), things: t => Array.from({ length: 16 }, (_, i) => { const a = -t * .55 + i / 16 * 2 * PI, [x, y, z, h] = P(s0 + sin(a) * 24, sin(2 * a) * 10.5), b = P(s0 + sin(a - .05) * 24, sin(2 * a - .1) * 10.5); return { mesh: [S.penguin, S.penguin, S.cow, S.penguin, S.duck, S.penguin, S.cat, S.penguin][i % 8], at: [x, y, z + abs(sin(t * 6 + i * .8)) * 1.4, atan2(b[1] - y, b[0] - x), [1, 1, .8, 1, .4, 1, .75, 1][i % 8], 0, sin(t * 6 + i * .8) * .15] }; void h; }) };
  },
  wrongway: ({ race, star, D }) => {
    const rel = t => 330 - t * (420 / D);
    return { note: 'Oncoming cow', step: () => { race.tempo = .45; }, pose: (c, o, t) => { const g = rel(t); if (c === star && g > -10 && g < 90) { o.h += .35 * sin(clamp((90 - g) / 100, 0, 1) * PI); } },
      cam: t => view(pt(star.s - 34, star.side * .5, 11), pt(star.s + 40, 0, 4), 1), things: t => [0, 1, 2].map(i => { const [x, y, z, h] = P(star.s + rel(t) + i * 34, (star.side > 0 ? -7 : 7) + sin(t * 3 + i) * 1.5); return { mesh: S.cow, at: [x, y, z + abs(sin(t * 9 + i)) * 2.4, h + PI, 1.3, sin(t * 9 + i) * .18] }; }) };
  },
};
/** Made of air, or in the way on purpose: nothing bumps into these. */
export const GHOSTS = new Set([S.smoke, S.flame, S.flames, S.redDot, S.tractorBeam, S.jack, S.siren, S.discoBall, S.trebuchet, S.throwArm, S.saucer, S.rocket, S.arch]);
/** Acts that need two cars near each other. */
export const NEEDS_PAIR = ['photo'];
