// The broadcast: picks shots, goes from car to car, sits down in the cockpit and gets out again, and runs the subtitles.
// One camera does it all and never cuts. The visitor can follow one car, and let it go again.

import { clamp, mix, mod, loop, pace, reduced, hd } from './draw.js';
import { LENGTH, BOX, Race, at, beside, bend, slope, turn } from './track.js';
import { Paint } from './paint.js';
import { Scene } from './scene.js';
import { Glass } from './cockpit.js';
import { SIGNS, BALLOONS } from './scenery.js';
import { FANS, STAGE, STUNTS, nearest, recast, shuffled } from './shenanigans.js';
import { ACTS, NEEDS_PAIR, GHOSTS } from './acts.js';
import { Crash, CAR, GROUND, boxOf } from './crash.js';
import { STRAYS } from './strays.js';
import { SAGAS } from './script.js';
import { TURNS } from './moods.js';
import { lineMs } from './talk.js';

const SAGA_KEY = 'pandmonium-sagas';
const LENGTHS = { wide: 7500, chase: 7500, heli: 6500, duel: 7000, onboard: 15000 };
const EYE = 3.4, METRES = .4;
const ROUND = ['chase', 'onboard', 'heli'];         // shots of a car the visitor follows
const ease = u => { const e = u * u * (3 - 2 * u); return e * e * (3 - 2 * e); };

export class Director {
  /** ui: { stage, scene, glass, caption, foot, subtitle, onShot(shot), onCar(id) }; talk(): the commentators. */
  constructor(ui, talk) {
    this.ui = ui; this.talk = talk;
    this.race = new Race(); this.paint = new Paint(); this.scene = new Scene(ui.scene); this.glass = new Glass(ui.glass);
    this.crash = this.scene.crash = new Crash({ puff: (...a) => this.scene.puff(...a), limit: () => (hd() ? 170 : 70) }); this.strays = []; this.strayAt = 14000; this.strayDeck = []; this.slow = 0; this.toysDealt = 0;
    this.lock = null; this.clock = 0; this.turn = 0; this.shot = { kind: 'wide' }; this.until = LENGTHS.wide;
    this.cam = null; this.move = null; this.shotAt = 0; this.seat = 0; this.steer = 0; this.debris = []; this.spawn = 0; this.count = 0;
    this.said = []; this.queue = []; this.lineUntil = 900; this.voice = 0;
    this.told = new Map(); this.stuntAt = 9000; this.rainAt = 40000;
    this.act = null; this.actAt = globalThis.__acts === false ? 1e15 : 24000;   /* the page test turns cutscenes off to check shots */ this.deck = []; this.moodAt = 45000; this.moods = []; this.stale = false;
    this.bet = null; this.betAt = 50000; this.owed = 0; this.sagaAt = 65000; this.sparkAt = 0;
    try { this.sagas = JSON.parse(localStorage.getItem(SAGA_KEY) || '{}') || {}; } catch { this.sagas = {}; }
    this.wake = loop(ui.stage, (t, ms) => this._frame(t, ms / 1000));
    new ResizeObserver(() => this.wake()).observe(ui.stage);
    document.fonts?.ready.then(() => this.wake());
    ui.scene.addEventListener('webglcontextrestored', () => this.wake());
    setInterval(() => { if (reduced() && document.visibilityState !== 'hidden') { this.clock += 1000; this._speak(); } }, 1000);
    window.matchMedia?.('(prefers-reduced-motion: reduce)').addEventListener('change', () => { this.move = null; this.debris = []; this._next(); });
    this._bind();
  }

  setRuns(cars) {
    this.race.set(cars);
    if (this.lock && !this.race.get(this.lock)) this.lock = null;
    if (this.shot.car && !this.race.get(this.shot.car)) { this._endAct(); this._next(); }
    this.wake();
  }

  /** Stay with one car, from a given shot (null: all cars again). */
  follow(id, first = 'chase') { this.queue = []; this.lock = id; this.turn = id ? Math.max(0, ROUND.indexOf(first)) : 0; this._endAct(); this._next(); }

  // ---- shots
  /** The car that has waited longest for the camera. */
  _pick() { const on = this.race.racing.length ? this.race.racing : this.race.cars; return on.slice().sort((a, b) => (a.seen || 0) - (b.seen || 0))[0]; }
  _next() {
    const n = this.turn++, lock = this.lock && this.race.get(this.lock);
    if (!this.race.cars.length || !this.scene.ok || (reduced() && !lock)) { this._go({ kind: 'wide' }); return; }
    if (this.clock > this.actAt && this.shot.kind !== 'wide' && !reduced() && this.race.racing.length && this.play(this._deal())) return;
    if (lock) { this._go({ kind: reduced() && ROUND[n % 3] === 'chase' ? 'heli' : ROUND[n % 3], car: lock.id }); return; }
    // wide, chase a car, ride with it, then a duel if two cars are close, and on to the next car
    const step = n % 4, battle = this.race.battle(), fresh = kind => { const c = this._pick(); c.seen = this.clock + 1; this.star = c.id; this._go({ kind, car: c.id }); };
    if (step === 0 && n) this._go({ kind: 'wide' });
    else if (step <= 1) fresh('chase');
    else if (step === 2 && this.race.get(this.star)) this._go({ kind: this.race.get(this.star).racing ? 'onboard' : 'heli', car: this.star });
    else if (battle && battle.gap < 330) this._go({ kind: 'duel', car: battle.chase.id, other: battle.lead.id });
    else fresh('heli');
  }
  /** The next act of the deck; everything is played once before anything comes back. */
  _deal() {
    if (!this.deck.length) this.deck = shuffled(Object.keys(ACTS));
    const b = this.race.battle(), i = this.deck.findIndex(id => !NEEDS_PAIR.includes(id) || (b && b.gap < 260)); return i < 0 ? null : this.deck.splice(i, 1)[0];
  }
  /** Play a cutscene. Its dialogue sets its length. */
  play(id, version = null) {
    if (!id || !ACTS[id]) return false;
    const b = NEEDS_PAIR.includes(id) && this.race.battle(), star = b ? b.chase : this.race.get(this.lock) || this._pick(); if (!star) return false;
    const rival = b ? b.lead : null, lines = version || this.talk().scene(id, star, rival), ms = lines.reduce((n, l) => n + (l ? lineMs(l) : 0), 0) + 900;
    star.seen = this.clock + 1; star.stunt = null; this._endAct();
    this.act = { id, at: this.clock, ...ACTS[id]({ race: this.race, star, rival, D: ms / 1000, crash: this.crash }), star }; this.strays = []; this.acts = (this.acts || 0) + 1;
    if (this.act.mood) { this.before = this.scene.moodName; this.scene.setMood(this.act.mood); }
    this._go({ kind: 'act', car: star.id, other: rival?.id, note: this.act.note }, 1500); this.until = this.clock + ms;
    this.queue = lines.slice(); this.voice = 0; this.lineUntil = this.clock; return true;
  }
  _endAct() {
    if (!this.act) return;
    this.act = null; this.race.tempo = 1; for (const c of this.race.cars) c.hold = 1;
    if (this.before) { this.scene.setMood(this.before); this.before = null; }
    this.actAt = this.clock + 13000 + Math.random() * 17000;
  }
  _go(shot, ms = shot.kind === 'onboard' ? 2300 : 2000) {
    this.shot = shot; this.until = this.clock + (LENGTHS[shot.kind] || 1e12); this.head = undefined; this.shotAt = this.clock;
    this.move = this.cam && ms && !reduced() ? { from: this.cam, seat: this.seat, t0: performance.now(), ms } : null;
    if (shot.kind !== 'act') this._intro(shot, this.race.get(shot.car));
    if (shot.kind === 'wide') this.stale = true;
    this.ui.onShot(shot); this.wake();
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
    if (k === 'act' && this.act) { const v = this.act.cam((this.clock - this.act.at) / 1000); return tall ? { ...v, dist: v.dist * 1.3, focal: v.focal * .92 } : v; }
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
    if (this.queue.length) return;                                  // let them finish: the punchline comes last
    const lines = this.talk().shots(shot.kind, c, this.race.get(shot.other));
    if (lines.length) { this.queue = lines.slice(); if (lines.length > 2) this.voice = 0; if (this.clock > this.lineUntil - 1400) this.lineUntil = this.clock; }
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
      if (this.act) return;                                         // the scene has said what it had to say
      const pass = this.race.events.splice(0).reverse().find(e => e.by.rate > e.of.rate), fresh = l => l && !this.said.includes([].concat(l)[0]);
      const next = (pass && Math.random() < .5 ? this.talk().pass(pass.by, pass.of) : null) || this._sight() || this._saga() || this._wager() || this.talk().chat().find(fresh);
      if (next) { this.queue = [].concat(next); if (this.queue.length > 1) this.voice = 0; this.said.push(this.queue[0]); if (this.said.length > 90) this.said.shift(); }
    }
    let text = this.queue.shift(); while (text === null) { this.voice = 1 - this.voice; text = this.queue.shift(); }
    if (!text) { this.said = this.said.slice(-10); this.lineUntil = this.clock + 1200; return; }
    this.voice = 1 - this.voice;
    const span = document.createElement('span'); span.textContent = text; this.ui.subtitle.replaceChildren(span); this.ui.subtitle.dataset.voice = this.voice ? 'a' : 'b';
    this.lineUntil = this.clock + lineMs(text);
  }
  /** The next instalment of one of the long stories. */
  _saga() {
    if (this.clock < this.sagaAt) return null;
    const open = Object.keys(SAGAS).filter(k => (this.sagas[k] || 0) < SAGAS[k].length); if (!open.length) { this.sagas = {}; return null; }
    const begun = open.filter(k => this.sagas[k]), k = begun.length && Math.random() < .7 ? begun[Math.floor(Math.random() * begun.length)] : open[Math.floor(Math.random() * open.length)], n = this.sagas[k] || 0;
    this.sagas[k] = n + 1; try { localStorage.setItem(SAGA_KEY, JSON.stringify(this.sagas)); } catch { /* private window */ }
    this.sagaAt = this.clock + 60000 + Math.random() * 40000; return SAGAS[k][n];
  }
  /** Al bets that a quicker car will pass the one ahead within half a minute. The race decides. */
  _wager() {
    if (this.bet || this.clock < this.betAt) return null;
    const on = this.race.racing, pairs = on.flatMap(a => on.filter(b => a !== b && a.owner !== b.owner && a.cruise > b.cruise * 1.03).map(b => [mod(b.s - a.s, LENGTH), a, b])).filter(q => q[0] > 120 && q[0] < 1500);
    if (!pairs.length) { this.betAt = this.clock + 9000; return null; }
    const [, a, b] = pairs[Math.floor(Math.random() * pairs.length)]; this.bet = { a, b, until: this.clock + 34000 }; return this.talk().bet('open', a, b);
  }
  _settle() {
    const q = this.bet; if (!q || this.act) return;
    const won = this.race.events.some(e => e.by === q.a && e.of === q.b); if (!won && this.clock < q.until) return;
    this.bet = null; this.betAt = this.clock + 70000 + Math.random() * 50000; this.owed += won ? -1 : 1;
    this.queue = this.talk().bet(won ? 'won' : 'lost', q.a, q.b, this.owed); this.voice = 0; this.lineUntil = Math.min(this.lineUntil, this.clock + 900);
  }
  /** Break in: what just happened cannot wait. */
  _shout(text) { if (text && !this.act && !this.queue.length && this.clock > this.lineUntil - 2600) { this.queue = [text]; this.lineUntil = this.clock; } }

  /** Say this now, unless somebody is telling a joke. */
  _cut(lines) { if (!lines || this.act || (this.queue.length && !this.strayTalk)) return; this.queue = [].concat(lines); this.voice = this.queue.length > 1 ? 0 : this.voice; this.lineUntil = Math.min(this.lineUntil, this.clock + 350); }

  // ---- collisions
  /** Something loose on the road ahead of the car we are with. */
  _stray(me) {
    this.strays = this.strays.filter(q => this.clock - q.born < 9000);
    if (this.clock < this.strayAt || this.strays.length || !me?.racing || this.move || this.queue.length || !(this.seat >= 1 || this.shot.kind === 'chase') || this.until - this.clock < 3600) return;
    const free = Math.min(...this.race.racing.filter(c => c !== me).map(c => mod(c.s - me.s, LENGTH)), LENGTH), reach = Math.min(me.v * 1.7, free - 50); if (reach < me.v * .85 || me.v < 60) return;      // nobody else gets there first
    this.strayAt = this.clock + 15000 + Math.random() * 14000; if (!this.strayDeck.length) this.strayDeck = shuffled(Object.keys(STRAYS));
    const id = this.strayDeck.pop(), n = this.strayN = (this.strayN || 0) + 1, side = clamp(me.side, -7, 7), lot = STRAYS[id](mod(me.s + reach, LENGTH), side);
    this.strays = lot.map((q, i) => ({ ...q, what: id, key: `stray:${n}:${i}`, born: this.clock })); this.strayTalk = true; this._cut(this.talk().smash(id, me, 'ahead'));
  }
  /** Everything solid, as crash.js wants it. */
  _movers(placed, things) {
    const out = [];
    for (const c of placed) { const q = c.size; out.push({ key: 'car:' + c.id, kind: 'car', x: c.x, y: c.y, z: c.z, h: c.h, tilt: c.tilt, roll: c.roll, box: { l: CAR.l * q, w: CAR.w * q, z0: 0, z1: CAR.z1 * q }, big: q > 1.7, friend: this.act?.star.id === c.id, ref: this.race.get(c.id), color: c.color }); }
    for (const o of things) {
      if (o.glow || GHOSTS.has(o.mesh) || (this.act?.soft && !o.loose)) continue;
      const [x, y, z, h, k = 1, tilt = 0, roll = 0] = o.at, b = o.car ? CAR : boxOf(o.mesh), ct = Math.abs(Math.cos(tilt)), st = Math.abs(Math.sin(tilt)), cr = Math.abs(Math.cos(roll)), sr = Math.abs(Math.sin(roll)), hz = (b.z1 - b.z0) / 2 * k, mid = (b.z1 + b.z0) / 2 * k * Math.cos(tilt) * Math.cos(roll), l = b.l * k * ct + hz * st, w = b.w * k * cr + hz * sr, up = b.l * k * st + b.w * k * sr + hz * ct * cr;
      out.push({ key: o.key, kind: 'thing', x, y, z, h, tilt, roll, box: { l, w, z0: mid - up, z1: mid + up }, big: l * w * up > 230 && !o.loose, loose: !!o.loose, pile: o.pile, brittle: o.brittle, what: o.what, ref: o, color: o.car });
    }
    for (const o of STAGE.on) if (!o.march && o.x !== undefined && this.scene._near(o.x, o.y)) { const r = o.room ? o.room * .55 : 4; out.push({ key: 'toy:' + o.id, kind: 'toy', x: o.x, y: o.y, z: o.z ?? GROUND, h: 0, box: { l: r, w: r, z0: 0, z1: o.room ? 14 : 7 }, ref: o }); }
    return out;
  }
  /** Let everything bump into everything, and say so. */
  _collide(dt, placed, things) {
    const K = this.crash, S = this.scene; K.world(S.breakables || []); if (this.toysDealt !== STAGE.version) { this.toysDealt = STAGE.version; for (const k of [...K.bodies.keys()]) if (k.startsWith('toy:')) K.bodies.delete(k); }
    if (!S.cam || S.close < .5) { if (S.close === 0 && (K.wrecks.size || K.bodies.size)) { K.repair(); S.move(K.fresh); K.fresh.length = 0; } for (const c of placed) K.car(c); return things; }
    K.step(dt * clamp(this.race.tempo * 1.5, .02, 1), this._movers(placed, things), S.eye || this.cam.t); S.move(K.fresh);
    for (const c of placed) { c.bare = this.race.get(c.id).bare > K.time; K.car(c); }
    const me = this.shot.car, told = K.news.splice(0);
    if (!this.act) for (const n of told) {
      if (n.car?.id !== me && n.other?.id !== me) continue;
      if (n.kind !== 'cars' && n.hard > .25 && this.clock > this.slow + 2500) this.slow = this.clock + 620;       // a moment to enjoy it
      if (n.kind === 'cars') { if (this.clock - (this.told.get('cars') ?? -1e9) > 25000) { this.told.set('cars', this.clock); this._cut(this.talk().smash('cars', n.car, 'hit', n.other)); } }
      else if (n.what && this.strayTalk) { const line = this.talk().smash(n.what, n.car, 'hit'); this._cut(line); this.strayTalk = false; }
    }
    return things.map(o => { const q = K.thing(o.key, o.at); return q && { ...o, at: q }; }).filter(Boolean);
  }

  // ---- shenanigans: now and then a car shows off where the camera can see it, and cubes fall from the sky
  _antics() {
    const me = this.race.get(this.shot.car), S = this.scene;
    if (S.mood.stars > .5 && this.clock > this.sparkAt && this.cam) {                                  // fireworks, when it is dark
      this.sparkAt = this.clock + 500 + Math.random() * 2600; const a = this.cam.yaw + (Math.random() - .5) * 1.3, r = 260 + Math.random() * 240;
      S.firework(this.cam.t[0] + Math.cos(a) * r, this.cam.t[1] + Math.sin(a) * r, 95 + Math.random() * 80, ['#ffd21f', '#ff8ac2', '#4fe0b5', '#ff7a21', '#ffffff'][Math.floor(Math.random() * 5)]);
    }
    if (this.clock > this.moodAt && !this.act && this.shot.kind === 'wide' && !this.move) {             // the weather turns while the camera is far away
      const day = S.moodName !== 'day' && Math.random() < .5; if (!this.moods.length) this.moods = shuffled(TURNS);
      const next = day ? 'day' : this.moods.pop(); if (next !== S.moodName) { S.setMood(next); const say = this.talk().weather(next); if (say) { this.queue = [].concat(say); if (this.queue.length > 1) this.voice = 0; } }
      this.moodAt = this.clock + 55000 + Math.random() * 45000;
    }
    this._settle(); if (this.act) return;
    this._stray(me);
    if (this.clock > this.stuntAt) {
      this.stuntAt = this.clock + 9000 + Math.random() * 11000; const kinds = Object.keys(STUNTS);
      const seen = this.race.racing.filter(c => (this.seat > 0 ? c !== me && mod(c.s - me.s, LENGTH) > 30 && mod(c.s - me.s, LENGTH) < 330 : this.shot.kind !== 'wide' && (c === me || c.id === this.shot.other))), c = seen[Math.floor(Math.random() * seen.length)];
      if (c && !this.move) { c.stunt = { kind: kinds[Math.floor(Math.random() * kinds.length)], at: this.clock }; this._shout(this.talk().stunt(c.stunt.kind, c)); } else this.stuntAt = this.clock + 2500;
    }
    if (this.seat >= 1 && me?.racing && this.clock > this.rainAt) {
      this.rainAt = this.clock + 45000 + Math.random() * 40000; this._shout(this.talk().stunt('cubes'));
      for (let i = 0; i < 34; i++) { const s = me.s + 120 + i * 24, [x, y, , z] = beside(s, (Math.random() - .5) * 60); this.debris.push({ kind: 'cube', n: i, s, x, y, z: z + 45 + Math.random() * 50, floor: z + 1.2, fall: 0, spin: Math.random() * 6, turn: (Math.random() - .5) * 9, dx: 0, dy: 0 }); }
    }
  }
  _pose(c, o) {
    if (this.scene.mood.float > .5 && c.racing && this.scene.moodName === 'moon') { const u = Math.sin(this.clock / 620 + c.cruise); if (u > 0) { o.z += u * 6; o.tilt += Math.cos(this.clock / 620 + c.cruise) * .12; } }
    if (this.act?.pose) this.act.pose(c, o, (this.clock - this.act.at) / 1000);
    if (!c.stunt) return;
    const [secs, pose] = STUNTS[c.stunt.kind], u = (this.clock - c.stunt.at) / 1000 / secs; if (u >= 1) c.stunt = null; else pose(u, o);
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
    this.clock += dt * 1000;
    if (!this.act) this.race.tempo = this.clock < this.slow ? .3 : 1;
    if (this.act && !still) this.act.step?.((this.clock - this.act.at) / 1000);
    if (!still) { this.race.step(dt); this._air(dt); this._antics(); this._speak(); }
    if (!still && this.clock > this.until && (!this.queue.length || (!this.act && this.clock > this.until + 14000))) { this._endAct(); this._next(); }
    if (this.stale && this.scene.close === 0 && this.shot.kind === 'wide') { this.stale = false; this.scene.deal(recast); }        // nobody can see the scenery now
    this.scene.tick(dt);
    this.paint.step(dt); this._camera(t, dt);
    const S = this.scene, inside = this.shot.kind === 'onboard' && this.seat > .5 || (this.move && this.seat > .5), me = this.race.get(this.shot.car);
    this.glass.begin();
    const placed = this.race.cars.map(c => { const [x, y, h, z] = this.race.place(c); return { id: c.id, owner: c.owner, color: c.color, x, y, z, h, s: c.s, side: c.side, tilt: c.racing ? Math.atan(slope(c.s)) : 0, roll: 0, size: 1, k: 1, racing: c.racing && !still, wake: c.racing && !still }; });
    this.race.cars.forEach((c, i) => this._pose(c, placed[i]));
    let things = [];
    if (S.ok && !still) {
      if (this.act) this.act.things((this.clock - this.act.at) / 1000).forEach((o, i) => { if (o) things.push({ ...o, key: `act${this.acts}:${i}` }); });
      for (const o of this.strays) things.push({ ...o, at: [...o.at.slice(0, 4), (o.at[4] ?? 1) * clamp((this.clock - o.born) / 300, .05, 1), ...o.at.slice(5)] });
      things = this._collide(dt, placed, things);
    }
    if (S.ok) {
      const J = this.crash.jolt, q = this.cam, j = J * Math.min(.5, q.dist / 160), T = this.clock;
      S.look(J > .05 && !still ? { ...q, t: [q.t[0] + Math.sin(T * .071) * j, q.t[1] + Math.sin(T * .083 + 1) * j, q.t[2] + Math.sin(T * .097 + 2) * j], roll: q.roll + Math.sin(T * .061) * J * .007 } : q); const plates = [];
      for (const c of placed) {
        c.hidden = inside && c.id === me?.id; const p = S.project(c.x, c.y, c.z); if (!p) continue;
        c.k = clamp(46 / (14 * p[3]), 1, 5.5) * c.size; if (c.hidden) continue;
        const head = S.project(c.x, c.y, c.z + 5 * c.k), px = 7 * c.k * p[3];
        if (head && head[0] > -60 && head[0] < S.W + 60 && head[1] > -20 && head[1] < S.H && (!inside || p[2] < 420) && (!this.act || c.id === me?.id || c.id === this.shot.other)) plates.push({ ...c, x: head[0], y: head[1], size: px, metres: inside && p[2] < 260 ? Math.round(p[2] * METRES) : 0 });
      }
      S.draw(this.paint, { cars: placed, things, bits: still ? [] : this.crash.bits, debris: this.debris, clock: this.clock });
      this.glass.plates(plates, me?.id);
      if (me) this.glass.cockpit(me, ease(this.seat), this.steer, this.clock);
    } else this.glass.plates(this.glass.flat(this.paint, placed), me?.id);
    window.__show = { kind: this.shot.kind, act: this.act?.id || null, mood: this.scene.moodName, wrecks: this.crash.wrecks.size, bodies: this.crash.bodies.size + this.crash.cars.size, land: S.rich, car: this.shot.car || null, inside: this.seat >= 1, laps: this.race.cars.map(x => x.laps + mod(x.s, LENGTH) / LENGTH), cam: this.cam, moving: !!this.move, webgl: S.ok };
    return !still || !!this.move || this.paint.sweep < 1;
  }

  /** The picture belongs to the director: it cannot be dragged or zoomed. A click on a car follows it. */
  _bind() {
    const cv = this.ui.glass;
    cv.addEventListener('pointermove', e => { cv.style.cursor = this.glass.carAt(e.offsetX, e.offsetY) ? 'pointer' : ''; });
    cv.addEventListener('click', e => { const id = this.glass.carAt(e.offsetX, e.offsetY); if (id) this.ui.onCar(id); });
  }
}
