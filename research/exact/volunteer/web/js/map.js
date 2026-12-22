// High-DPI Interactive Zoomable Canvas 2D Search-Space Coverage Map.
// Replaces 349,447 DOM <div> elements with a single <canvas> (<1.5ms render) supporting
// both range mode (arbitrary [0, T) intervals) and legacy WU mode, with crosshair hover
// inspection and wheel/button zoom.

import { complementIntervals, forkColor, parseAssignmentRanges, LIVE } from './telemetry.js';

export class CoverageMap {
  constructor(canvas, minimapCanvas, hudEl, controlsEl) {
    this.canvas = canvas;
    this.ctx = canvas.getContext('2d');
    this.mini = minimapCanvas;
    this.mctx = minimapCanvas?.getContext('2d') || null;
    this.hud = hudEl;
    this.controls = controlsEl;

    this.total = 0;
    this.isRange = false;
    this.doneIntervals = [];     // [[lo, hi], ...]
    this.activeIntervals = [];   // [{ lo, hi, owner, color }, ...]
    this.disputedIntervals = []; // [[lo, hi], ...]

    // Zoom viewport in [0, 1] normalized task-space
    this.viewStart = 0;
    this.viewEnd = 1;

    this.width = 900;
    this.height = 148;
    this.miniHeight = 20;
    this.dpr = Math.min(window.devicePixelRatio || 1, 2);
    this.hoverPos = null; // { x, y, taskLo, taskHi }

    this._bindEvents();
    this.resize();
  }

  _bindEvents() {
    window.addEventListener('resize', () => { this.resize(); this.render(); }, { passive: true });
    if (typeof ResizeObserver !== 'undefined' && this.canvas.parentElement) {
      this._ro = new ResizeObserver(() => { this.resize(); this.render(); });
      this._ro.observe(this.canvas.parentElement);
    }

    this.canvas.addEventListener('pointermove', e => {
      const rect = this.canvas.getBoundingClientRect();
      this.hoverPos = { x: e.clientX - rect.left, y: e.clientY - rect.top };
      this._updateHud();
      this.render();
    });

    this.canvas.addEventListener('pointerleave', () => {
      this.hoverPos = null;
      this._updateHud();
      this.render();
    });

    this.canvas.addEventListener('wheel', e => {
      if (this.total <= 64) return;
      e.preventDefault();
      const rect = this.canvas.getBoundingClientRect();
      const rel = Math.max(0, Math.min(1, (e.clientX - rect.left) / Math.max(1, rect.width)));
      const factor = e.deltaY < 0 ? 0.65 : 1.5;
      this.zoomAt(rel, factor);
    }, { passive: false });

    // Click minimap to center zoomed viewport
    if (this.mini) {
      this.mini.addEventListener('pointerdown', e => {
        const rect = this.mini.getBoundingClientRect();
        const rel = Math.max(0, Math.min(1, (e.clientX - rect.left) / Math.max(1, rect.width)));
        const span = this.viewEnd - this.viewStart;
        if (span >= 0.999) return;
        let ns = rel - span / 2;
        let ne = rel + span / 2;
        if (ns < 0) { ne -= ns; ns = 0; }
        if (ne > 1) { ns -= (ne - 1); ne = 1; }
        this.viewStart = Math.max(0, ns);
        this.viewEnd = Math.min(1, ne);
        this._updateHud();
        this.render();
      });
    }

    if (this.controls) {
      this.controls.addEventListener('click', e => {
        const btn = e.target.closest('button[data-zoom]');
        if (!btn) return;
        const act = btn.dataset.zoom;
        if (act === 'in') this.zoomAt(0.5, 0.5);
        else if (act === 'out') this.zoomAt(0.5, 2.0);
        else if (act === 'reset') { this.viewStart = 0; this.viewEnd = 1; this._updateHud(); this.render(); }
      });
    }
  }

  zoomAt(relX, factor) {
    const span = this.viewEnd - this.viewStart;
    const center = this.viewStart + relX * span;
    const minSpan = Math.max(1 / Math.max(1, this.total), 0.005);
    const nextSpan = Math.max(minSpan, Math.min(1, span * factor));
    let ns = center - relX * nextSpan;
    let ne = ns + nextSpan;
    if (ns < 0) { ne -= ns; ns = 0; }
    if (ne > 1) { ns -= (ne - 1); ne = 1; }
    this.viewStart = Math.max(0, ns);
    this.viewEnd = Math.min(1, ne);
    this._updateHud();
    this.render();
  }

  resize() {
    const parent = this.canvas.parentElement;
    if (!parent) return;
    const cs = getComputedStyle(parent);
    const padX = (parseFloat(cs.paddingLeft) || 0) + (parseFloat(cs.paddingRight) || 0);
    const w = Math.max(240, Math.floor(parent.clientWidth - padX));
    const h = w < 640 ? 116 : 144;
    this.width = w;
    this.height = h;
    this.dpr = Math.min(window.devicePixelRatio || 1, 2);

    this.canvas.width = Math.round(w * this.dpr);
    this.canvas.height = Math.round(h * this.dpr);
    this.canvas.style.height = `${h}px`;

    if (this.mini) {
      this.mini.width = Math.round(w * this.dpr);
      this.mini.height = Math.round(this.miniHeight * this.dpr);
      this.mini.style.height = `${this.miniHeight}px`;
    }
  }

  setData({ ledger, control }) {
    if (!ledger) {
      this.total = 0;
      this.doneIntervals = [];
      this.activeIntervals = [];
      this.disputedIntervals = [];
      this.render();
      return;
    }

    this.isRange = ledger.mode === 'range' || Array.isArray(ledger.remaining);
    this.total = Number(ledger.total_tasks || ledger.n_wus) || 0;

    if (this.isRange) {
      this.doneIntervals = complementIntervals(this.total, ledger.remaining || []);
      this.disputedIntervals = [];
    } else {
      const open = new Set([...(ledger.need0 || []), ...(ledger.need1 || []).map(x => x[0])]);
      const disp = new Set(ledger.disputed || []);
      this.doneIntervals = [];
      this.disputedIntervals = [];
      let dStart = null;
      for (let w = 0; w < this.total; w++) {
        if (disp.has(w)) {
          this.disputedIntervals.push([w, w + 1]);
          if (dStart !== null) { this.doneIntervals.push([dStart, w]); dStart = null; }
        } else if (!open.has(w)) {
          if (dStart === null) dStart = w;
        } else if (dStart !== null) {
          this.doneIntervals.push([dStart, w]);
          dStart = null;
        }
      }
      if (dStart !== null) this.doneIntervals.push([dStart, this.total]);
    }

    this.activeIntervals = [];
    for (const a of control?.assignments || []) {
      if (!LIVE.includes(a.state)) continue;
      const color = forkColor(a.owner);
      const { intervals } = parseAssignmentRanges(a);
      for (const [lo, hi] of intervals) {
        this.activeIntervals.push({ lo, hi, owner: a.owner, color });
      }
    }

    this._updateHud();
    this.render();
  }

  _gridDims() {
    // Pack visible slice [vLo, vHi) into a crisp 2D matrix of cells.
    const vLo = Math.floor(this.viewStart * this.total);
    const vHi = Math.max(vLo + 1, Math.ceil(this.viewEnd * this.total));
    const span = Math.max(1, vHi - vLo);
    if (span <= 240) {
      const cols = Math.min(span, Math.max(10, Math.floor(this.width / 18)));
      const rows = Math.max(1, Math.ceil(span / cols));
      return { vLo, vHi, span, cols, rows, cells: span };
    }
    const cols = Math.max(60, Math.min(200, Math.floor(this.width / 6)));
    const rows = this.width < 640 ? 16 : 20;
    return { vLo, vHi, span, cols, rows, cells: cols * rows };
  }

  _cellState(cLo, cHi) {
    // Check active first so live forks pop clearly
    for (const a of this.activeIntervals) {
      if (a.lo < cHi && a.hi > cLo) return { kind: 'going', owner: a.owner, color: a.color };
    }
    for (const [lo, hi] of this.disputedIntervals) {
      if (lo < cHi && hi > cLo) return { kind: 'disp' };
    }
    let covered = 0;
    for (const [lo, hi] of this.doneIntervals) {
      if (lo >= cHi) break;
      if (hi > cLo) covered += Math.min(hi, cHi) - Math.max(lo, cLo);
    }
    const frac = covered / Math.max(1, cHi - cLo);
    if (frac >= 0.99) return { kind: 'done', frac: 1 };
    if (frac > 0) return { kind: 'partial', frac };
    return { kind: 'open', frac: 0 };
  }

  _updateHud() {
    if (!this.hud) return;
    if (!this.total) {
      this.hud.textContent = 'Waiting for campaign ledger…';
      return;
    }
    const { vLo, vHi, span, cols, rows, cells } = this._gridDims();
    const zoomPct = Math.round(1 / Math.max(0.001, this.viewEnd - this.viewStart));
    const unit = this.isRange ? 'tasks' : 'WUs';

    if (!this.hoverPos) {
      this.hud.textContent = `Viewing ${vLo.toLocaleString('en')}–${vHi.toLocaleString('en')} of ${this.total.toLocaleString('en')} ${unit}` +
        (zoomPct > 1 ? ` (${zoomPct}× zoom)` : '') + ' · Hover to inspect, scroll to zoom';
      return;
    }

    const cellW = this.width / cols;
    const cellH = this.height / rows;
    const col = Math.max(0, Math.min(cols - 1, Math.floor(this.hoverPos.x / cellW)));
    const row = Math.max(0, Math.min(rows - 1, Math.floor(this.hoverPos.y / cellH)));
    const idx = row * cols + col;
    if (idx >= cells) return;

    const cLo = Math.floor(vLo + (idx * span) / cells);
    const cHi = Math.max(cLo + 1, Math.floor(vLo + ((idx + 1) * span) / cells));
    const st = this._cellState(cLo, cHi);
    const label = cHi - cLo === 1
      ? `${this.isRange ? 'Task' : 'WU'} #${cLo.toLocaleString('en')}`
      : `${this.isRange ? 'Tasks' : 'WUs'} [${cLo.toLocaleString('en')}, ${cHi.toLocaleString('en')})`;
    const stateText = st.kind === 'going' ? `Active (${st.owner})`
      : st.kind === 'done' ? 'Verified in ledger'
      : st.kind === 'partial' ? `${Math.round(st.frac * 100)}% verified`
      : st.kind === 'disp' ? 'Disputed'
      : 'Open frontier';
    this.hud.textContent = `${label} · ${stateText}`;
  }

  render() {
    const ctx = this.ctx;
    if (!ctx) return;
    const styles = getComputedStyle(document.documentElement);
    const colOpen = styles.getPropertyValue('--open').trim() || '#d6dad9';
    const colDone = styles.getPropertyValue('--done').trim() || '#1b1f22';
    const colDisp = styles.getPropertyValue('--disp').trim() || '#c8321e';
    const colPaint = styles.getPropertyValue('--paint').trim() || '#f4c400';

    ctx.save();
    ctx.scale(this.dpr, this.dpr);
    ctx.clearRect(0, 0, this.width, this.height);

    if (!this.total) {
      ctx.fillStyle = colOpen;
      ctx.fillRect(0, 0, this.width, this.height);
      ctx.restore();
      return;
    }

    const { vLo, vHi, span, cols, rows, cells } = this._gridDims();
    const cellW = this.width / cols;
    const cellH = this.height / rows;
    const gap = cellW > 5 && cellH > 5 ? 1 : 0.5;

    for (let i = 0; i < cells; i++) {
      const col = i % cols;
      const row = Math.floor(i / cols);
      const x = col * cellW;
      const y = row * cellH;
      const cLo = Math.floor(vLo + (i * span) / cells);
      const cHi = Math.max(cLo + 1, Math.floor(vLo + ((i + 1) * span) / cells));
      const st = this._cellState(cLo, cHi);

      if (st.kind === 'going') {
        ctx.fillStyle = st.color;
        ctx.fillRect(x, y, Math.max(1, cellW - gap), Math.max(1, cellH - gap));
        if (cellW >= 6 && cellH >= 6) {
          ctx.strokeStyle = colPaint;
          ctx.lineWidth = 1;
          ctx.strokeRect(x + 0.5, y + 0.5, Math.max(1, cellW - gap - 1), Math.max(1, cellH - gap - 1));
        }
      } else if (st.kind === 'done') {
        ctx.fillStyle = colDone;
        ctx.fillRect(x, y, Math.max(1, cellW - gap), Math.max(1, cellH - gap));
      } else if (st.kind === 'partial') {
        ctx.fillStyle = colOpen;
        ctx.fillRect(x, y, Math.max(1, cellW - gap), Math.max(1, cellH - gap));
        ctx.fillStyle = colDone;
        ctx.globalAlpha = 0.25 + st.frac * 0.7;
        ctx.fillRect(x, y, Math.max(1, cellW - gap), Math.max(1, cellH - gap));
        ctx.globalAlpha = 1;
      } else if (st.kind === 'disp') {
        ctx.fillStyle = colDisp;
        ctx.fillRect(x, y, Math.max(1, cellW - gap), Math.max(1, cellH - gap));
      } else {
        ctx.fillStyle = colOpen;
        ctx.fillRect(x, y, Math.max(1, cellW - gap), Math.max(1, cellH - gap));
      }
    }

    // Hover crosshair highlight
    if (this.hoverPos) {
      const col = Math.max(0, Math.min(cols - 1, Math.floor(this.hoverPos.x / cellW)));
      const row = Math.max(0, Math.min(rows - 1, Math.floor(this.hoverPos.y / cellH)));
      ctx.strokeStyle = colPaint;
      ctx.lineWidth = 2;
      ctx.strokeRect(col * cellW + 0.5, row * cellH + 0.5, Math.max(2, cellW - gap), Math.max(2, cellH - gap));
    }

    ctx.restore();
    this._renderMinimap(colOpen, colDone, colDisp, colPaint);
  }

  _renderMinimap(colOpen, colDone, colDisp, colPaint) {
    if (!this.mctx || !this.total) return;
    const ctx = this.mctx;
    const w = this.width;
    const h = this.miniHeight;

    ctx.save();
    ctx.scale(this.dpr, this.dpr);
    ctx.clearRect(0, 0, w, h);

    ctx.fillStyle = colOpen;
    ctx.fillRect(0, 2, w, h - 4);

    // Verified blocks
    ctx.fillStyle = colDone;
    for (const [lo, hi] of this.doneIntervals) {
      const x0 = (lo / this.total) * w;
      const x1 = Math.max(x0 + 1, (hi / this.total) * w);
      ctx.fillRect(x0, 2, x1 - x0, h - 4);
    }

    // Disputed blocks
    ctx.fillStyle = colDisp;
    for (const [lo, hi] of this.disputedIntervals) {
      const x0 = (lo / this.total) * w;
      const x1 = Math.max(x0 + 1, (hi / this.total) * w);
      ctx.fillRect(x0, 2, x1 - x0, h - 4);
    }

    // Active fork slices
    for (const a of this.activeIntervals) {
      ctx.fillStyle = a.color;
      const x0 = (a.lo / this.total) * w;
      const x1 = Math.max(x0 + 2, (a.hi / this.total) * w);
      ctx.fillRect(x0, 2, x1 - x0, h - 4);
    }

    // Zoom viewport bracket
    if (this.viewEnd - this.viewStart < 0.999) {
      const vx0 = this.viewStart * w;
      const vx1 = this.viewEnd * w;
      ctx.fillStyle = 'rgba(0, 0, 0, 0.35)';
      ctx.fillRect(0, 0, vx0, h);
      ctx.fillRect(vx1, 0, w - vx1, h);
      ctx.strokeStyle = colPaint;
      ctx.lineWidth = 2;
      ctx.strokeRect(vx0 + 1, 1, Math.max(4, vx1 - vx0 - 2), h - 2);
    }

    ctx.restore();
  }
}
