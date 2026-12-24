// What is painted on the road: the state of the search. Task 0 is at the start line; white is verified in the ledger,
// a fork's colour is what its run has reported, a dark tint of it is the rest of its slice, dark blue is open.

import { WHITE, OPEN, DISPUTED, clamp, reduced, blend } from './draw.js';

const inside = (ivs, n) => {
  let a = 0, b = ivs.length - 1;
  while (a <= b) { const m = (a + b) >> 1; if (n < ivs[m][0]) b = m - 1; else if (n >= ivs[m][1]) a = m + 1; else return true; }
  return false;
};

export class Paint {
  constructor() { this.total = 0; this.done = []; this.disputed = []; this.runs = []; this.shown = new Map(); this.flash = new Map(); this.sweep = 1; this.dirty = true; }

  /** runs: [{id, color, intervals, reported}] */
  set({ id, total, done, disputed, runs }) {
    if (id !== this.camp || (!this.total && total)) {
      this.camp = id; this.shown.clear(); this.flash.clear();
      if (total && !reduced()) this.sweep = 0;
    }
    Object.assign(this, { total, done, disputed, runs, dirty: true });
    for (const r of runs) {
      const was = this.shown.get(r.id);
      if (was === undefined || reduced()) this.shown.set(r.id, r.reported);
      else if (r.reported > was && !this.flash.has(r.id)) this.flash.set(r.id, { from: was, al: 1 });
    }
    for (const k of [...this.shown.keys()]) if (!runs.some(r => r.id === k)) { this.shown.delete(k); this.flash.delete(k); }
  }
  /** Ease new reports in and let their flash fade. */
  step(dt) {
    if (this.sweep < 1) { this.sweep = Math.min(1, this.sweep + dt * clamp(1.6 * (1 - this.sweep), .15, 1.6)); this.dirty = true; }
    for (const r of this.runs) {
      const s = this.shown.get(r.id), f = this.flash.get(r.id);
      if (s < r.reported) { const n = s + (r.reported - s) * (1 - Math.exp(-dt / .45)); this.shown.set(r.id, r.reported - n < .5 ? r.reported : n); this.dirty = true; }
      else if (f) { f.al -= dt / 2.2; if (f.al <= 0) this.flash.delete(r.id); this.dirty = true; }
    }
  }
  /** Colour of the road at a fraction of the lap. */
  color(f) {
    if (!this.total) return OPEN;
    const n = Math.floor(f * this.total);
    if (inside(this.disputed, n)) return DISPUTED;
    if (inside(this.done, n)) return f <= this.sweep ? WHITE : OPEN;
    for (const r of this.runs) {
      let before = 0;
      for (const [lo, hi] of r.intervals) {
        if (n >= lo && n < hi) {
          const i = before + n - lo, got = i < (this.shown.get(r.id) || 0), fl = this.flash.get(r.id);
          return !got ? blend(OPEN, r.color, .36) : fl && i >= fl.from ? blend(r.color, WHITE, clamp(fl.al, 0, 1)) : r.color;
        }
        before += hi - lo;
      }
    }
    return OPEN;
  }
}
