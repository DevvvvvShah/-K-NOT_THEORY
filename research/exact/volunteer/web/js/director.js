// The broadcast: picks shots, goes from car to car, sits down in the cockpit and gets out again, and runs the subtitles.
// One camera does it all and never cuts. The visitor can ask for a shot or a car, and hand back with "Live".

import { clamp, mix, mod, loop, pace, reduced } from './draw.js';
import { LENGTH, BOX, Race, at, beside, bend, slope, turn } from './track.js';
import { Paint } from './paint.js';
import { Scene } from './scene.js';
import { Glass } from './cockpit.js';
import { SIGNS, BALLOONS } from './scenery.js';
import { FANS, STUNTS, nearest } from './shenanigans.js';

const LENGTHS = { wide: 7500, chase: 7500, heli: 6500, duel: 7000, onboard: 15000 };
const EYE = 3.4, METRES = .4;
const STUNT_S = { spin: 1.15, wheelie: 1.9, hop: 1.05 };
const ease = u => { const e = u * u * (3 - 2 * u); return e * e * (3 - 2 * e); };

export class Director {
  /** ui: { stage, scene, glass, caption, foot, subtitle, onShot(shot, mode), onCar(id) }; talk(): the commentators. */
  constructor(ui, talk) {
    this.ui = ui; this.talk = talk;
    this.race = new Race(); this.paint = new Paint(); this.scene = new Scene(ui.scene); this.glass = new Glass(ui.glass);
    this.mode = 'live'; this.lock = null; this.paused = false; this.clock = 0; this.turn = 0; this.shot = { kind: 'wide' }; this.until = LENGTHS.wide;
    this.cam = null; this.move = null; this.shotAt = 0; this.seat = 0; this.steer = 0; this.debris = []; this.spawn = 0; this.count = 0;
    this.said = []; this.queue = []; this.lineUntil = 900; this.voice = 0;
    this.told = new Map(); this.stuntAt = 9000; this.rainAt = 26000;
    this.wake = loop(ui.stage, (t, ms) => this._frame(t, ms / 1000));
    new ResizeObserver(() => this.wake()).observe(ui.stage);
    document.fonts?.ready.then(() => this.wake());
    ui.scene.addEventListener('webglcontextrestored', () => this.wake());
    setInterval(() => { if (reduced() && !this.paused && document.visibilityState !== 'hidden') { this.clock += 1000; this._speak(); } }, 1000);
    window.matchMedia?.('(prefers-reduced-motion: reduce)').addEventListener('change', () => { this.move = null; this.debris = []; this.live(); });
    this._bind();
  }

  setRuns(cars) {
    this.race.set(cars);
    if (this.lock && !this.race.get(this.lock)) this.lock = null;
    if (this.shot.car && !this.race.get(this.shot.car)) this.live();
    this.wake();
  }

  // ---- what the visitor can ask for
  live() { this.mode = 'live'; this._next(); }
  /** Stay with one car (null: all cars again). */
  follow(id) { this.lock = id; this.mode = 'live'; this.turn = 0; this._next(); }
  ask(mode) {
    if (mode === 'live') { this.live(); return; }
    this.mode = mode;
    const car = this.lock || this.shot.car || this._pick()?.id;
    this._go(mode === 'wide' || !car || !this.scene.ok ? { kind: 'wide' } : { kind: mode, car });
  }
  pause(on = !this.paused) { this.paused = on; this.wake(); return on; }

  // ---- shots
  /** The car that has waited longest for the camera. */
  _pick() { const on = this.race.racing.length ? this.race.racing : this.race.cars; return on.slice().sort((a, b) => (a.seen || 0) - (b.seen || 0))[0]; }
  _next() {
    const n = this.turn++, lock = this.lock && this.race.get(this.lock);
    if (!this.race.cars.length || !this.scene.ok || (reduced() && !lock)) { this._go({ kind: 'wide' }); return; }
    if (lock) { this._go({ kind: reduced() ? 'heli' : ['chase', 'onboard', 'heli'][n % 3], car: lock.id }); return; }
    // wide, chase a car, ride with it, then a duel if two cars are close, and on to the next car
    const step = n % 4, battle = this.race.battle(), fresh = kind => { const c = this._pick(); c.seen = this.clock + 1; this.star = c.id; this._go({ kind, car: c.id }); };
    if (step === 0 && n) this._go({ kind: 'wide' });
    else if (step <= 1) fresh('chase');
    else if (step === 2 && this.race.get(this.star)) this._go({ kind: this.race.get(this.star).racing ? 'onboard' : 'heli', car: this.star });
    else if (battle && battle.gap < 330) this._go({ kind: 'duel', car: battle.chase.id, other: battle.lead.id });
    else fresh('heli');
  }
  _go(shot, ms = shot.kind === 'onboard' ? 2300 : 2000) {
    this.shot = shot; this.until = this.clock + (LENGTHS[shot.kind] || 1e12); this.head = undefined; this.shotAt = this.clock;
    this.move = this.cam && ms && !reduced() ? { from: this.cam, seat: this.seat, t0: performance.now(), ms } : null;
    this._intro(shot, this.race.get(shot.car));
    this.ui.onShot(shot, this.mode); this.wake();
  }
  _aspect() { const e = this.ui.stage; return [Math.max(1, e.clientWidth), Math.max(1, e.clientHeight)]; }
  /** The camera a shot wants right now. */
  _want() {
    const [W, H] = this._aspect(), tall = H > W * 1.1, c = this.race.get(this.shot.car), k = this.shot.kind;
    const still = reduced(), age = still ? 0 : (this.clock - this.shotAt) / 1000;
    if (!c || k === 'wide') {
      const focal = 1.9, down = 1.0, wide = BOX[2] - BOX[0] + 50, deep = BOX[3] - BOX[1] + 50, [a, b] = tall ? [deep, wide] : [wide, deep], top = this.ui.caption.offsetHeight, foot = H - this.ui.foot.offsetHeight - 26, room = Math.max(120, foot - top);
      return { t: [(BOX[0] + BOX[2]) / 2, (BOX[1] + BOX[3]) / 2, 0], dist: Math.max(a * 1.13 * focal * H / W, b * Math.sin(down) * 1.08 * focal * H / room), yaw: (tall ? 0 : -Math.PI / 2) + Math.sin(age / 4) * .09, down, focal, roll: 0, lift: 1 - (top + foot) / H };
    }
    const [x, y, h, z] = this.race.place(c), lag = this.head ?? h;
    if (k === 'onboard') {
      const down = .035 - Math.atan(slope(c.s + 10)), eye = [x, y, z + EYE], d = 40;
      return { t: [eye[0] + Math.cos(down) * Math.cos(lag) * d, eye[1] + Math.cos(down) * Math.sin(lag) * d, eye[2] - Math.sin(down) * d], dist: d, yaw: lag, down, focal: Math.max(.8, .62 * W / H), roll: still ? 0 : this.steer * .05, lift: tall ? .2 : .16 };
    }
    if (k === 'chase' && c.racing) {                                 // on the road behind the car, low enough to pass under the bridges
      const [u, v, , w] = beside(c.s - (tall ? 80 : 62), c.side * .4), aim = [x, y, z + 4], eye = [u, v, w + 12.5], d = aim.map((q, i) => q - eye[i]), dist = Math.hypot(...d);
      return { t: aim, dist, yaw: Math.atan2(d[1], d[0]), down: Math.asin(-d[2] / dist), focal: 1.05, roll: 0, lift: -.12 };
    }
    if (k === 'chase') return { t: [x, y, z + 3], dist: 74, yaw: lag, down: .3, focal: 1.15, roll: 0, lift: .02 };
    if (k === 'duel') {
      const o = this.race.get(this.shot.other) || c, [u, v, , w] = this.race.place(o), gap = Math.hypot(u - x, v - y);
      return { t: [(x + u) / 2, (y + v) / 2, (z + w) / 2 + 3], dist: clamp(gap * 1.5, 80, 420) * (tall ? 1.5 : 1), yaw: lag + 2.3, down: .34, focal: 1.3, roll: 0, lift: .04 };
    }
    return { t: [x, y, z], dist: tall ? 330 : 260, yaw: (tall ? 0 : -Math.PI / 2) + age * .11, down: .72, focal: 1.4, roll: 0, lift: .05 };
  }
  _camera(t, dt) {
    const c = this.race.get(this.shot.car);
    if (c) { const h = at(c.s + (this.shot.kind === 'onboard' ? 18 : 0))[2]; this.head = this.head === undefined || !c.racing ? h : this.head + turn(this.head, h) * (1 - Math.exp(-dt * (this.shot.kind === 'onboard' ? 9 : 3.4))); this.steer += (clamp(bend(c.s + 24) * 42, -.85, .85) - this.steer) * (1 - Math.exp(-dt * 7)); }
    const to = this._want(), sit = this.shot.kind === 'onboard' && c ? 1 : 0;
    if (!this.move) { this.cam = to; this.seat = sit; return; }
    const { from, t0, ms } = this.move, u = clamp((t - t0) / ms, 0, 1), e = ease(u), gap = Math.hypot(...to.t.map((v, i) => v - from.t[i]));
    // Distance changes geometrically and the aim is weighed by it, so the target stays in frame; long trips pull back on the way.
    const dist = Math.exp(mix(Math.log(from.dist), Math.log(to.dist), e)), p = Math.abs(from.dist - to.dist) < 1e-3 * from.dist ? e : (from.dist - dist) / (from.dist - to.dist), climb = Math.sin(Math.PI * u) ** 2 * clamp(gap / Math.max(from.dist, to.dist) - .5, 0, 7);
    const m = k => mix(from[k], to[k], e);
    this.cam = { t: from.t.map((v, i) => mix(v, to.t[i], p)), dist: dist * (1 + climb * .55), yaw: from.yaw + turn(from.yaw, to.yaw) * e, down: mix(m('down'), Math.max(.7, m('down')), clamp(climb, 0, 1)), focal: m('focal'), roll: m('roll'), lift: m('lift') };
    this.seat = sit ? clamp((u - .72) / .28, 0, 1) : clamp(this.move.seat * (1 - u / .22), 0, 1);
    if (u >= 1) this.move = null;
  }

  // ---- subtitles
  _intro(shot, c) {
    const lines = this.talk().shots(shot.kind, c, this.race.get(shot.other));
    if (lines.length) { this.queue = lines.slice(0, 2); if (this.clock > this.lineUntil - 1400) this.lineUntil = this.clock; }
  }
  /** Something worth a word that the car is about to pass, if it was not mentioned lately. */
  _sight() {
    const c = this.race.get(this.shot.car); if (this.seat < 1 || !c || Math.random() < .2) return null;
    const ahead = q => { const d = mod(q - c.s, LENGTH); return d > 25 && d < 400; }, ids = [...nearest(c.s, 400), ...SIGNS.filter(q => ahead(q.s)).map(q => q.id)];
    if (FANS.some(q => ahead(q.s))) ids.push('fans');
    if (BALLOONS.length && Math.random() < .15) ids.push('balloon'); if (this.debris.some(p => p.kind === 'pretzel')) ids.push('pretzel');
    const id = ids.filter(i => this.clock - (this.told.get(i) ?? -1e9) > 80000).sort(() => Math.random() - .5)[0];
    if (!id) return null;
    this.told.set(id, this.clock); return this.talk().spotted(id);
  }
  _speak() {
    if (this.clock < this.lineUntil) return;
    if (!this.queue.length) {
      const pass = this.race.events.splice(0).reverse().find(e => e.by.rate > e.of.rate), fresh = l => l && !this.said.includes([].concat(l)[0]);
      const next = (pass && Math.random() < .6 ? this.talk().pass(pass.by, pass.of) : null) || this._sight() || this.talk().chat().find(fresh);
      if (next) { this.queue = [].concat(next); this.said.push(this.queue[0]); if (this.said.length > 70) this.said.shift(); }
    }
    const text = this.queue.shift();
    if (!text) { this.said = this.said.slice(-10); this.lineUntil = this.clock + 1200; return; }
    this.voice = 1 - this.voice;
    const span = document.createElement('span'); span.textContent = text; this.ui.subtitle.replaceChildren(span); this.ui.subtitle.dataset.voice = this.voice ? 'a' : 'b';
    this.lineUntil = this.clock + 1300 + text.length * 46;
  }
  /** Break in: what just happened cannot wait. */
  _shout(text) { if (text && this.clock > this.lineUntil - 2600) { this.queue = [text]; this.lineUntil = this.clock; } }

  // ---- shenanigans: now and then a car shows off where the camera can see it, and cubes fall from the sky
  _antics() {
    const me = this.race.get(this.shot.car);
    if (this.clock > this.stuntAt) {
      this.stuntAt = this.clock + 12000 + Math.random() * 14000;
      const seen = this.race.racing.filter(c => (this.seat > 0 ? c !== me && mod(c.s - me.s, LENGTH) > 30 && mod(c.s - me.s, LENGTH) < 330 : this.shot.kind !== 'wide' && (c === me || c.id === this.shot.other))), c = seen[Math.floor(Math.random() * seen.length)];
      if (c && !this.move) { c.stunt = { kind: STUNTS[Math.floor(Math.random() * STUNTS.length)], at: this.clock }; this._shout(this.talk().stunt(c.stunt.kind, c)); } else this.stuntAt = this.clock + 2500;
    }
    if (this.seat >= 1 && me?.racing && this.clock > this.rainAt) {
      this.rainAt = this.clock + 45000 + Math.random() * 40000; this._shout(this.talk().stunt('cubes'));
      for (let i = 0; i < 34; i++) { const s = me.s + 120 + i * 24, [x, y, , z] = beside(s, (Math.random() - .5) * 60); this.debris.push({ kind: 'cube', n: i, s, x, y, z: z + 45 + Math.random() * 50, floor: z + 1.2, fall: 0, spin: Math.random() * 6, turn: (Math.random() - .5) * 9, dx: 0, dy: 0 }); }
    }
  }
  _pose(c, o) {
    if (!c.stunt) return;
    const u = (this.clock - c.stunt.at) / 1000 / STUNT_S[c.stunt.kind]; if (u >= 1) { c.stunt = null; return; }
    if (c.stunt.kind === 'spin') { o.h += u * u * (3 - 2 * u) * 2 * Math.PI; o.wake = false; } else if (c.stunt.kind === 'wheelie') { const a = Math.sin(Math.PI * u) * .5; o.tilt += a; o.z += Math.sin(a) * 4.6; } else { o.z += Math.sin(Math.PI * u) * 9; o.tilt += Math.cos(Math.PI * u) * .22; }
  }

  // ---- things in the air, only while someone sits in the car
  _air(dt) {
    const c = this.race.get(this.shot.car);
    if (this.seat < 1 || !c || !c.racing || reduced()) { this.debris = []; this.spawn = 1; return; }
    this.spawn -= dt;
    if (this.spawn <= 0) {
      this.spawn = .5 + Math.random() * .8; const n = ++this.count, s = c.s + 300, side = (Math.random() - .5) * 34, [x, y, , z] = beside(s, side);
      this.debris.push({ kind: n % 7 === 4 ? 'pretzel' : n % 3 === 0 ? 'confetti' : 'cube', n, s, x, y, z: z + 4 + Math.random() * 9, spin: Math.random() * 6, turn: (Math.random() - .5) * 7, dx: (Math.random() - .5) * 9, dy: (Math.random() - .5) * 9 });
    }
    for (const p of this.debris) { p.x += p.dx * dt; p.y += p.dy * dt; p.spin += p.turn * dt; if (p.floor === undefined) p.z += Math.sin(this.clock / 300 + p.n) * dt * 2; else { p.fall -= 60 * dt; p.z += p.fall * dt; if (p.z < p.floor) { p.z = p.floor; p.fall *= -.45; p.turn *= .6; } } }
    this.debris = this.debris.filter(p => mod(p.s - c.s + 60, LENGTH) > 56 && mod(p.s - c.s + 60, LENGTH) < 1400);
  }

  // ---- frames
  _frame(t, dt) {
    pace(dt * 1000);
    const still = reduced();
    if (!this.paused) {
      this.clock += dt * 1000;
      if (!still) { this.race.step(dt); this._air(dt); this._antics(); this._speak(); }
      if (this.mode === 'live' && !still && this.clock > this.until) this._next();
    }
    this.paint.step(dt); this._camera(t, this.paused ? 0 : dt);
    const S = this.scene, inside = this.shot.kind === 'onboard' && this.seat > .5 || (this.move && this.seat > .5), me = this.race.get(this.shot.car);
    this.glass.begin();
    const placed = this.race.cars.map(c => { const [x, y, h, z] = this.race.place(c); return { id: c.id, owner: c.owner, color: c.color, x, y, z, h, s: c.s, side: c.side, tilt: c.racing ? Math.atan(slope(c.s)) : 0, k: 1, wake: c.racing && !still }; });
    this.race.cars.forEach((c, i) => this._pose(c, placed[i]));
    if (S.ok) {
      S.look(this.cam); const plates = [];
      for (const c of placed) {
        c.hidden = inside && c.id === me?.id; const p = S.project(c.x, c.y, c.z); if (!p) continue;
        c.k = clamp(46 / (14 * p[3]), 1, 5.5); if (c.hidden) continue;
        const head = S.project(c.x, c.y, c.z + 5 * c.k), px = 7 * c.k * p[3];
        if (head && head[0] > -60 && head[0] < S.W + 60 && head[1] > -20 && head[1] < S.H && (!inside || p[2] < 420)) plates.push({ ...c, x: head[0], y: head[1], size: px, metres: inside && p[2] < 260 ? Math.round(p[2] * METRES) : 0 });
      }
      S.draw(this.paint, { cars: placed, debris: this.debris, clock: this.clock });
      this.glass.plates(plates, me?.id);
      if (me) this.glass.cockpit(me, ease(this.seat), this.steer, this.clock);
    } else this.glass.plates(this.glass.flat(this.paint, placed), me?.id);
    window.__show = { mode: this.mode, kind: this.shot.kind, car: this.shot.car || null, inside: this.seat >= 1, laps: this.race.cars.map(x => x.laps + mod(x.s, LENGTH) / LENGTH), cam: this.cam, moving: !!this.move, paused: this.paused, webgl: S.ok };
    return !still || !!this.move || this.paint.sweep < 1;
  }

  /** The picture belongs to the director: it cannot be dragged or zoomed. A click on a car follows it. */
  _bind() {
    const cv = this.ui.glass;
    cv.addEventListener('pointermove', e => { cv.style.cursor = this.glass.carAt(e.offsetX, e.offsetY) ? 'pointer' : ''; });
    cv.addEventListener('click', e => { const id = this.glass.carAt(e.offsetX, e.offsetY); if (id) this.ui.onCar(id); });
  }
}
