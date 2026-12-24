// What lies on the glass, on a 2D canvas over the scene: the name plates of the cars, and the cockpit around the driver.
// Without WebGL 2 the same canvas shows a plain map of the race.

import { NAVY, PAPAYA, SKY, WHITE, FONT, clamp, mod, reduced, label, size, widthOf, car } from './draw.js';
import { POINTS, SAMPLES, BOX, HALF } from './track.js';

export class Glass {
  constructor(canvas) { this.cv = canvas; this.g = canvas.getContext('2d'); this.hits = []; this.lifts = new Map(); this.at = 0; }
  begin() { const [W, H, d] = size(this.cv, true); this.W = W; this.H = H; this.g.setTransform(d, 0, 0, d, 0, 0); this.g.clearRect(0, 0, W, H); this.hits = []; }

  /** A plate hangs over its car. When plates meet, one makes room by gliding up, and glides back later: it never jumps.
   *  cars: [{id, owner, color, x, y, size, metres}], x and y on screen above the car. */
  plates(cars, focus) {
    const g = this.g, { W, H } = this, small = W < 600, h = small ? 26 : 30, px = small ? 13 : 15, taken = [], now = performance.now(), ease = reduced() ? 1 : 1 - Math.exp(-Math.min(100, now - this.at) / 160), lifts = new Map();
    this.at = now;
    for (const c of cars) {
      this.hits.push([c.id, c.x, c.y + c.size * .6, Math.max(26, c.size)]);
      const name = small && c.owner.length > 11 ? c.owner.slice(0, 10) + '…' : c.owner, text = c.metres ? `${name}  ${c.metres} m` : name, w = widthOf(g, text, 700) * px + 36;
      const x = clamp(c.x - w / 2, 8, W - w - 8), home = clamp(c.y - h - 6, 8, H - h - 8); let y = home;
      for (let i = 0; i < 12; i++) { const o = taken.find(q => x < q[0] + q[2] + 4 && x + w + 4 > q[0] && Math.abs(y - q[1]) < h + 3); if (!o) break; y = o[1] - h - 4; }
      taken.push([x, y, w]);
      const was = this.lifts.get(c.id) ?? y - home, lift = was + (y - home - was) * ease, on = c.id === focus;
      lifts.set(c.id, lift); y = home + lift;
      g.fillStyle = on ? NAVY : WHITE; g.fillRect(x, y, w, h); g.fillStyle = c.color; g.fillRect(x + 8, y + h / 2 - 5, 10, 10);
      g.fillStyle = on ? WHITE : NAVY; g.textAlign = 'left'; g.textBaseline = 'middle'; g.font = `700 ${px}px ${FONT}`; g.fillText(text, x + 25, y + h / 2 + 1);
    }
    this.lifts = lifts;
  }
  carAt(x, y) { return this.hits.find(h => Math.hypot(h[1] - x, h[2] - y) < h[3])?.[0] || null; }

  /** The cockpit slides up as `seat` goes from 0 to 1. steer is the turn of the wheel, -1 to 1. */
  cockpit(c, seat, steer, t) {
    if (seat <= 0) return;
    const g = this.g, { W, H } = this, still = reduced(), tall = H > W, sh = still ? 0 : Math.sin(t / 38) * H * .0014;
    const R = Math.min(W * (tall ? .3 : .15), H * .23), ww = Math.min(W * .1, H * .15), wx = Math.min(W * .33, H * .52);
    g.save(); g.translate(0, (1 - seat) * H * .75);
    for (const s of [-1, 1]) {                                      // front wheels steer with the road
      const x = W / 2 + s * wx, y = H * .74 + sh;
      g.strokeStyle = NAVY; g.lineWidth = H * .013; g.beginPath(); g.moveTo(W / 2, H * .8 + sh); g.lineTo(x, y + H * .03); g.moveTo(W / 2, H * .86 + sh); g.lineTo(x, y + H * .09); g.stroke();
      g.save(); g.translate(x, y + H * .05); g.transform(1, 0, steer * -.28, 1, 0, 0);
      g.fillStyle = '#141a2c'; g.beginPath(); g.roundRect(-ww / 2, -H * .13, ww, H * .26, ww * .22); g.fill(); g.fillStyle = c.color; g.fillRect(-ww / 2, -H * .08, ww, H * .011);
      if (!still) { g.fillStyle = 'rgb(255 255 255 / .1)'; for (let i = 0; i < 4; i++) g.fillRect(-ww / 2, (mod(i * .055 + c.s * .03, .22) - .11) * H, ww, H * .008); }
      g.restore();
    }
    const nose = Math.min(W * .1, H * .17), tip = nose * .24, top = H * .66 + sh;
    g.fillStyle = c.color; g.beginPath(); g.moveTo(W / 2 - tip, top); g.quadraticCurveTo(W / 2, top - H * .025, W / 2 + tip, top); g.lineTo(W / 2 + nose, H * 1.02); g.lineTo(W / 2 - nose, H * 1.02); g.fill();
    g.fillStyle = 'rgb(14 26 60 / .22)'; g.beginPath(); g.moveTo(W / 2, top - H * .012); g.lineTo(W / 2 + tip, top); g.lineTo(W / 2 + nose, H * 1.02); g.lineTo(W / 2, H * 1.02); g.fill();
    g.restore();
    g.save(); g.translate(0, (seat - 1) * H * .6);                  // the halo comes down from above
    g.strokeStyle = NAVY; g.lineCap = 'round'; g.lineWidth = Math.min(W * .024, 22); g.beginPath(); g.moveTo(-W * .03, H * .5); g.quadraticCurveTo(W / 2, -H * .1, W * 1.03, H * .5); g.stroke();
    g.lineWidth = Math.min(W * .008, 7); g.beginPath(); g.moveTo(W / 2, H * .2); g.lineTo(W / 2, H * .68); g.stroke(); g.lineCap = 'butt'; g.restore();
    this._wheel(W / 2, H - Math.max(R * 1.45, (tall ? 178 : 156) + R * .66) + sh * 2 + (1 - seat) * H * .75, R, c, steer, t);
  }
  /** The steering wheel shows the run: node rate, share of the slice, and one light per VM. */
  _wheel(x, y, R, c, steer, t) {
    const g = this.g, n = c.lights || 20, w = R * 1.68 / n, soft = '#3b496d', pale = '#c6d9e6';
    g.save(); g.translate(x, y); g.rotate(steer * .75);
    g.fillStyle = NAVY; g.beginPath(); g.roundRect(-R * 1.3, -R * .62, R * 2.6, R * 1.3, R * .34); g.fill(); g.fillStyle = WHITE; g.beginPath(); g.roundRect(-R * .92, -R * .5, R * 1.84, R * 1.04, R * .12); g.fill();
    for (let i = 0; i < n; i++) { g.fillStyle = i < c.lit ? NAVY : c.racing && !reduced() && mod(t / 70 - i, n) < 5 ? PAPAYA : pale; g.fillRect(-R * .84 + i * w, -R * .43, w * .76, R * .09); }
    label(g, c.rate > 0 ? c.rate.toLocaleString('en') : '–', 0, -R * .08, R * .4, R * .82, 900); label(g, 'knodes/s', 0, R * .17, R * .12, R, 600, soft);
    label(g, c.started ? `${Math.floor(c.share * 100)}%` : '–', -R * .66, -R * .1, R * .21, R * .44, 850); label(g, 'of slice', -R * .66, R * .09, R * .11, R * .46, 600, soft);
    label(g, `${c.lit}/${n}`, R * .66, -R * .1, R * .21, R * .44, 850); label(g, c.unit || 'VMs', R * .66, R * .09, R * .11, R * .46, 600, soft);
    g.fillStyle = pale; g.fillRect(-R * .84, R * .34, R * 1.68, R * .1); g.fillStyle = c.color; g.fillRect(-R * .84, R * .34, R * 1.68 * clamp(c.share, 0, 1), R * .1);
    for (const s of [-1, 1]) {                                      // gloves
      const gx = s * R * 1.16 - R * .2; g.fillStyle = c.color; g.strokeStyle = NAVY; g.lineWidth = R * .035; g.beginPath(); g.roundRect(gx, -R * .3, R * .4, R * .66, R * .17); g.fill(); g.stroke();
      for (let i = 1; i < 4; i++) { g.beginPath(); g.moveTo(gx, -R * .3 + i * R * .165); g.lineTo(gx + R * .32, -R * .3 + i * R * .165); g.stroke(); }
    }
    g.restore();
  }

  /** The race on a flat map, lower road first, for browsers without WebGL 2. */
  flat(paint, cars) {
    const g = this.g, { W, H } = this, k = Math.min(W / (BOX[2] - BOX[0] + 90), (H - 320) / (BOX[3] - BOX[1] + 90)), X = p => (p[0] - (BOX[0] + BOX[2]) / 2) * k + W / 2, Y = p => (p[1] - (BOX[1] + BOX[3]) / 2) * k + H / 2 - 10;
    g.fillStyle = SKY; g.fillRect(0, 0, W, H); g.lineCap = 'butt';
    for (const over of [false, true]) for (const [wide, color] of [[HALF * 2 + 8, () => PAPAYA], [HALF * 2, () => NAVY], [18, i => paint.color((i + .5) / SAMPLES)]]) for (let i = 0; i < SAMPLES; i += 4) {
      if ((POINTS[i][2] > 14) !== over) continue;
      const a = POINTS[i], b = POINTS[Math.min(SAMPLES, i + 5)]; g.strokeStyle = color(i); g.lineWidth = wide * k; g.beginPath(); g.moveTo(X(a), Y(a)); g.lineTo(X(b), Y(b)); g.stroke();
    }
    for (const c of cars) car(g, X([c.x]), Y([0, c.y]), c.h, .9, c.color);
    return cars.map(c => ({ ...c, x: X([c.x]), y: Y([0, c.y]) - 22, size: 24 }));
  }
}
