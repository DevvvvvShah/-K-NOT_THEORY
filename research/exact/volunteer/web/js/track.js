// 60fps Canvas 2D Telemetry Pit Wall live race track.
// Dedicated horizontal lanes per fork, spring-damped overtaking physics, slipstream wakes,
// checkpoint burst particles, avatar badges, and interactive hover/click telemetry.

import { TRACK_GATES, DOING, forkColor, big, clock, pl, formatRanges } from './telemetry.js';

const AVATAR_CACHE = new Map();

function getAvatarImage(owner, onLoad) {
  const key = String(owner).toLowerCase();
  if (AVATAR_CACHE.has(key)) return AVATAR_CACHE.get(key);
  const entry = { img: new Image(), ready: false, failed: false };
  entry.img.referrerPolicy = 'no-referrer';
  entry.img.onload = () => { entry.ready = true; onLoad?.(); };
  entry.img.onerror = () => { entry.failed = true; };
  entry.img.src = `https://github.com/${encodeURIComponent(owner)}.png?size=64`;
  AVATAR_CACHE.set(key, entry);
  return entry;
}

export class RaceTrack {
  constructor(canvas, tooltipEl, { onSelect } = {}) {
    this.canvas = canvas;
    this.ctx = canvas.getContext('2d');
    this.tooltip = tooltipEl;
    this.onSelect = onSelect;
    this.reduced = window.matchMedia?.('(prefers-reduced-motion: reduce)').matches || false;

    this.racers = new Map();   // id -> animated state
    this.order = [];           // sorted ids
    this.particles = [];       // checkpoint burst sparks
    this.hoverId = null;
    this.pointer = { x: -1, y: -1, inside: false };
    this.width = 900;
    this.height = 240;
    this.dpr = Math.min(window.devicePixelRatio || 1, 2);

    this.rafId = null;
    this.lastTime = 0;
    this.visible = true;
    this.needsStaticDraw = true;

    this._bindEvents();
    this._observeVisibility();
    this.resize();
  }

  _bindEvents() {
    this._onResize = () => { this.resize(); this._requestDraw(); };
    window.addEventListener('resize', this._onResize, { passive: true });
    if (typeof ResizeObserver !== 'undefined' && this.canvas.parentElement) {
      this._ro = new ResizeObserver(() => { this.resize(); this._requestDraw(); });
      this._ro.observe(this.canvas.parentElement);
    }

    this.canvas.addEventListener('pointermove', e => {
      const rect = this.canvas.getBoundingClientRect();
      this.pointer.x = e.clientX - rect.left;
      this.pointer.y = e.clientY - rect.top;
      this.pointer.inside = true;
      this._updateHover();
      if (this.reduced) this.render(performance.now());
    });

    this.canvas.addEventListener('pointerleave', () => {
      this.pointer.inside = false;
      this.hoverId = null;
      this.canvas.style.cursor = 'default';
      if (this.tooltip) this.tooltip.hidden = true;
      if (this.reduced) this.render(performance.now());
    });

    this.canvas.addEventListener('click', () => {
      if (this.hoverId && this.onSelect) this.onSelect(this.hoverId);
    });
  }

  _observeVisibility() {
    if (typeof IntersectionObserver !== 'undefined') {
      this._io = new IntersectionObserver(entries => {
        this.visible = entries.some(e => e.isIntersecting);
        if (this.visible) this._startLoop();
        else this._stopLoop();
      }, { threshold: 0.01 });
      this._io.observe(this.canvas);
    }
    document.addEventListener('visibilitychange', () => {
      if (document.visibilityState === 'hidden') this._stopLoop();
      else if (this.visible) this._startLoop();
    });
  }

  resize() {
    const parent = this.canvas.parentElement;
    if (!parent) return;
    const w = Math.max(280, Math.floor(parent.clientWidth));
    const lanes = Math.max(2, Math.min(10, this.order.length || 2));
    const laneH = w < 640 ? 40 : 46;
    const h = Math.max(196, 48 + lanes * laneH + 26);
    if (w !== this.width || h !== this.height) {
      this.width = w;
      this.height = h;
      this.dpr = Math.min(window.devicePixelRatio || 1, 2);
      this.canvas.width = Math.round(w * this.dpr);
      this.canvas.height = Math.round(h * this.dpr);
      this.canvas.style.height = `${h}px`;
    }
  }

  /** Update target data from latest poll or 1-second tick. */
  setData(items, flashingIds = new Set()) {
    const keep = new Set();
    // Sort: live leader first, then by owner so lane order reflects the live race!
    const sorted = [...items].sort((p, q) =>
      Number(q.live) - Number(p.live) || q.tel.x - p.tel.x || p.a.owner.localeCompare(q.a.owner));

    this.order = sorted.map(it => it.a.id);
    this.resize();

    sorted.forEach((it, idx) => {
      const id = it.a.id;
      keep.add(id);
      const prev = this.racers.get(id);
      const color = forkColor(it.a.owner);
      const avatar = getAvatarImage(it.a.owner, () => { this.needsStaticDraw = true; });

      if (!prev) {
        this.racers.set(id, {
          id,
          a: it.a,
          tel: it.tel,
          live: it.live,
          mine: it.mine,
          color,
          avatar,
          x: it.tel.x,
          vx: 0,
          targetX: it.tel.x,
          lane: idx,
          targetLane: idx,
          flash: 0,
          rank: idx + 1,
        });
      } else {
        const jumped = it.tel.x - prev.targetX > 0.012 || flashingIds.has(id);
        prev.a = it.a;
        prev.tel = it.tel;
        prev.live = it.live;
        prev.mine = it.mine;
        prev.color = color;
        prev.targetX = it.tel.x;
        prev.targetLane = idx;
        prev.rank = idx + 1;
        if (jumped) {
          prev.flash = 1;
          if (!this.reduced) this._spawnBurst(prev);
        }
      }
    });

    for (const id of [...this.racers.keys()]) {
      if (!keep.has(id)) this.racers.delete(id);
    }

    this.needsStaticDraw = true;
    this._requestDraw();
  }

  _spawnBurst(racer) {
    const padL = this._padL();
    const padR = this._padR();
    const px = padL + racer.x * (this.width - padL - padR);
    const py = this._laneY(racer.lane);
    for (let i = 0; i < 14; i++) {
      const ang = (Math.PI * 2 * i) / 14 + (Math.random() - 0.5) * 0.3;
      const spd = 28 + Math.random() * 75;
      this.particles.push({
        x: px, y: py,
        vx: Math.cos(ang) * spd,
        vy: Math.sin(ang) * spd,
        life: 1,
        color: i % 2 === 0 ? '#f4c400' : racer.color,
        r: 1.8 + Math.random() * 2.2,
      });
    }
  }

  _padL() { return this.width < 640 ? 18 : 28; }
  _padR() { return this.width < 640 ? 18 : 28; }
  _topY() { return 36; }
  _laneH() { return this.width < 640 ? 40 : 46; }
  _laneY(lane) { return this._topY() + 26 + lane * this._laneH(); }

  _updateHover() {
    const padL = this._padL();
    const trackW = this.width - padL - this._padR();
    let best = null;
    let bestDist = 28;

    for (const r of this.racers.values()) {
      const rx = padL + r.x * trackW;
      const ry = this._laneY(r.lane);
      const d = Math.hypot(this.pointer.x - rx, this.pointer.y - ry);
      const inLaneBar = Math.abs(this.pointer.y - ry) < this._laneH() * 0.44 &&
        this.pointer.x >= padL && this.pointer.x <= rx + 110;
      if (d < bestDist || (inLaneBar && !best)) {
        best = r;
        bestDist = d;
      }
    }

    this.hoverId = best ? best.id : null;
    this.canvas.style.cursor = best ? 'pointer' : 'default';

    if (this.tooltip) {
      if (!best) {
        this.tooltip.hidden = true;
      } else {
        const { a, tel } = best;
        const stageLabel = tel.stage >= 0 ? DOING[tel.stage] : a.state;
        const detail = tel.isRange
          ? `${tel.vmsDone}/${tel.vmsTotal} VMs · ${tel.tasksDone.toLocaleString('en')}/${tel.tasksTotal.toLocaleString('en')} tasks`
          : `${Object.values(a.parts || {}).filter(p => p.state === 'done').length}/${Object.keys(a.parts || {}).length} parts`;
        const speed = tel.mnodesPerSec > 0 ? ` · ${Math.round(tel.mnodesPerSec * 1000)} Knodes/s` : '';
        const nodes = tel.nodesDone > 0 ? ` · ${big(tel.nodesDone)} nodes` : '';
        this.tooltip.innerHTML = '';
        const head = document.createElement('div');
        head.className = 'tt-head';
        const sw = document.createElement('i');
        sw.style.background = best.color;
        const nm = document.createElement('strong');
        nm.textContent = a.campaign ? `${a.owner} · ${a.campaign}` : a.owner;
        const st = document.createElement('span');
        st.textContent = stageLabel;
        head.append(sw, nm, st);

        const body = document.createElement('div');
        body.className = 'tt-body';
        body.textContent = `${detail}${nodes}${speed} · ${clock(tel.elapsed)}`;

        const slice = document.createElement('div');
        slice.className = 'tt-slice';
        slice.textContent = tel.isRange ? `Slice ${formatRanges(a.wus)}` : `WUs ${formatRanges(a.wus)}`;

        this.tooltip.append(head, body, slice);
        this.tooltip.hidden = false;

        // Position tooltip cleanly inside container
        const ttW = this.tooltip.offsetWidth || 240;
        const left = Math.min(this.width - ttW - 8, Math.max(8, this.pointer.x + 14));
        const top = Math.max(6, this.pointer.y - 68);
        this.tooltip.style.transform = `translate(${Math.round(left)}px, ${Math.round(top)}px)`;
      }
    }
  }

  _requestDraw() {
    if (this.reduced) {
      this.render(performance.now());
      return;
    }
    this._startLoop();
  }

  _startLoop() {
    if (this.rafId !== null || this.reduced || !this.visible) return;
    this.lastTime = performance.now();
    const tick = now => {
      this.rafId = null;
      if (!this.visible || document.visibilityState === 'hidden') return;
      const dt = Math.min(0.05, (now - this.lastTime) / 1000);
      this.lastTime = now;
      this._step(dt);
      this.render(now);
      if (this.racers.size > 0 || this.particles.length > 0) {
        this.rafId = requestAnimationFrame(tick);
      }
    };
    this.rafId = requestAnimationFrame(tick);
  }

  _stopLoop() {
    if (this.rafId !== null) {
      cancelAnimationFrame(this.rafId);
      this.rafId = null;
    }
  }

  _step(dt) {
    // Critically damped spring for x and lane
    const stiffness = 28;
    const damping = 9.5;
    for (const r of this.racers.values()) {
      const dx = r.targetX - r.x;
      r.vx += (dx * stiffness - r.vx * damping) * dt;
      r.x += r.vx * dt;
      if (Math.abs(dx) < 0.0002 && Math.abs(r.vx) < 0.0002) {
        r.x = r.targetX;
        r.vx = 0;
      }
      r.lane += (r.targetLane - r.lane) * Math.min(1, dt * 8);
      if (r.flash > 0) r.flash = Math.max(0, r.flash - dt * 1.1);
    }
    for (let i = this.particles.length - 1; i >= 0; i--) {
      const p = this.particles[i];
      p.x += p.vx * dt;
      p.y += p.vy * dt;
      p.vx *= 0.94;
      p.vy *= 0.94;
      p.life -= dt * 1.6;
      if (p.life <= 0) this.particles.splice(i, 1);
    }
  }

  render(now) {
    const ctx = this.ctx;
    if (!ctx) return;
    const w = this.width;
    const h = this.height;
    const padL = this._padL();
    const padR = this._padR();
    const trackW = w - padL - padR;
    const topY = this._topY();
    const laneH = this._laneH();

    ctx.save();
    ctx.scale(this.dpr, this.dpr);
    ctx.clearRect(0, 0, w, h);

    // Subtle asphalt sector shading for Compute sprint zone
    const cStart = padL + TRACK_GATES[2].x * trackW;
    const cEnd = padL + TRACK_GATES[3].x * trackW;
    ctx.fillStyle = 'rgba(244, 196, 0, 0.032)';
    ctx.fillRect(cStart, topY + 2, cEnd - cStart, h - topY - 18);

    // Compute sector sub-ticks (25%, 50%, 75%)
    ctx.save();
    ctx.strokeStyle = 'rgba(185, 188, 184, 0.10)';
    ctx.lineWidth = 1;
    ctx.setLineDash([2, 4]);
    for (const frac of [0.25, 0.5, 0.75]) {
      const sx = cStart + frac * (cEnd - cStart);
      ctx.beginPath();
      ctx.moveTo(sx, topY + 14);
      ctx.lineTo(sx, h - 18);
      ctx.stroke();
      ctx.fillStyle = 'rgba(185, 188, 184, 0.42)';
      ctx.font = '700 10px "Barlow Condensed", sans-serif';
      ctx.textAlign = 'center';
      ctx.fillText(`S${Math.round(frac * 4)}`, sx, topY + 11);
    }
    ctx.restore();

    // Primary stage gates
    const narrow = w < 540;
    TRACK_GATES.forEach((g, idx) => {
      const gx = padL + g.x * trackW;
      ctx.save();
      ctx.strokeStyle = idx === 2 || idx === 4 ? 'rgba(244, 196, 0, 0.32)' : 'rgba(185, 188, 184, 0.22)';
      ctx.lineWidth = 1;
      ctx.setLineDash(idx === 4 ? [] : [4, 4]);
      ctx.beginPath();
      ctx.moveTo(gx, topY + 2);
      ctx.lineTo(gx, h - 16);
      ctx.stroke();

      // On narrow mobile screens, omit the cramped Setup text label so Sent & Compute never collide
      if (!(narrow && idx === 1)) {
        ctx.fillStyle = idx === 2 ? '#f4c400' : '#b9bcb8';
        ctx.font = narrow ? '700 11px "Barlow Condensed", sans-serif' : '700 12px "Barlow Condensed", sans-serif';
        ctx.textAlign = idx === 0 ? 'left' : idx === TRACK_GATES.length - 1 ? 'right' : (narrow && idx === 2 ? 'left' : 'center');
        const lx = narrow && idx === 2 ? gx + 4 : gx;
        ctx.fillText(g.label.toUpperCase(), lx, 16);
      }
      ctx.restore();
    });

    // Draw lanes and racers
    const list = [...this.racers.values()];
    const pulse = this.reduced ? 0.5 : (Math.sin(now / 420) * 0.5 + 0.5);

    for (const r of list) {
      const ly = this._laneY(r.lane);
      const rx = padL + r.x * trackW;
      const isHover = this.hoverId === r.id;

      // Lane background rail
      ctx.save();
      ctx.fillStyle = isHover ? 'rgba(255, 255, 255, 0.045)' : 'rgba(255, 255, 255, 0.015)';
      ctx.fillRect(padL, ly - laneH * 0.36, trackW, laneH * 0.72);

      // Dashed asphalt centerline
      ctx.strokeStyle = 'rgba(185, 188, 184, 0.14)';
      ctx.lineWidth = 2;
      ctx.setLineDash([10, 10]);
      ctx.beginPath();
      ctx.moveTo(padL, ly);
      ctx.lineTo(padL + trackW, ly);
      ctx.stroke();
      ctx.setLineDash([]);

      // Slipstream / progress wake from start gate to racer
      const wakeGrad = ctx.createLinearGradient(padL, ly, rx, ly);
      wakeGrad.addColorStop(0, 'rgba(0,0,0,0)');
      wakeGrad.addColorStop(0.55, r.color + '44');
      wakeGrad.addColorStop(1, r.mine ? '#f4c400dd' : r.color + 'dd');
      ctx.strokeStyle = wakeGrad;
      ctx.lineWidth = isHover || r.mine ? 5 : 4;
      ctx.lineCap = 'round';
      ctx.beginPath();
      ctx.moveTo(padL, ly);
      ctx.lineTo(Math.max(padL + 2, rx), ly);
      ctx.stroke();

      // Animated telemetry pulse packet traveling along live compute wake
      if (r.live && r.tel.stage === 2 && !this.reduced && rx - padL > 40) {
        const t = ((now / 1600) + (r.rank * 0.27)) % 1;
        const px = padL + t * (rx - padL);
        ctx.fillStyle = '#f4c400';
        ctx.globalAlpha = Math.sin(t * Math.PI) * 0.75;
        ctx.beginPath();
        ctx.arc(px, ly, 2.2, 0, Math.PI * 2);
        ctx.fill();
        ctx.globalAlpha = 1;
      }

      // Flash ring on checkpoint arrival
      if (r.flash > 0) {
        ctx.strokeStyle = '#f4c400';
        ctx.globalAlpha = r.flash * 0.85;
        ctx.lineWidth = 2.5;
        ctx.beginPath();
        ctx.arc(rx, ly, 16 + (1 - r.flash) * 18, 0, Math.PI * 2);
        ctx.stroke();
        ctx.globalAlpha = 1;
      }

      // Racer disc (avatar + ring)
      const rad = w < 640 ? 12 : 14;
      ctx.globalAlpha = r.live ? 1 : 0.45;

      // Subtle shadow with vertical offset + soft blur
      ctx.save();
      ctx.shadowColor = 'rgba(0,0,0,0.48)';
      ctx.shadowBlur = 8;
      ctx.shadowOffsetY = 3;
      ctx.fillStyle = '#262b2f';
      ctx.beginPath();
      ctx.arc(rx, ly, rad, 0, Math.PI * 2);
      ctx.fill();
      ctx.restore();

      // Clip avatar inside disc
      if (r.avatar.ready) {
        ctx.save();
        ctx.beginPath();
        ctx.arc(rx, ly, rad - 1.5, 0, Math.PI * 2);
        ctx.clip();
        ctx.drawImage(r.avatar.img, rx - rad, ly - rad, rad * 2, rad * 2);
        ctx.restore();
      } else {
        ctx.fillStyle = r.color;
        ctx.beginPath();
        ctx.arc(rx, ly, rad - 1.5, 0, Math.PI * 2);
        ctx.fill();
        ctx.fillStyle = '#f1efe9';
        ctx.font = '700 11px "Barlow Condensed", sans-serif';
        ctx.textAlign = 'center';
        ctx.textBaseline = 'middle';
        ctx.fillText(r.a.owner.slice(0, 2).toUpperCase(), rx, ly + 0.5);
      }

      // Outer team border (double yellow ring for YOU)
      ctx.strokeStyle = r.mine ? '#f4c400' : r.color;
      ctx.lineWidth = r.mine || isHover ? 3 : 2.5;
      ctx.beginPath();
      ctx.arc(rx, ly, rad, 0, Math.PI * 2);
      ctx.stroke();

      // Live heartbeat dot on leading edge
      if (r.live) {
        ctx.fillStyle = r.tel.stage === 2 ? '#f4c400' : '#f1efe9';
        ctx.globalAlpha = 0.55 + pulse * 0.45;
        ctx.beginPath();
        ctx.arc(rx + rad - 1, ly - rad + 2, 3, 0, Math.PI * 2);
        ctx.fill();
        ctx.globalAlpha = 1;
      }

      // Inline telemetry label beside racer (flips left when near finish line)
      const flipLeft = rx > padL + trackW * 0.72;
      const pctText = r.tel.stage === 2
        ? (r.tel.isRange
            ? (r.tel.vmsDone > 0 ? `${r.tel.vmsDone}/20 VMs` : `${Math.round(r.tel.computeFrac * 100)}%`)
            : `${Math.round(r.tel.computeFrac * 100)}%`)
        : (r.tel.stage >= 0 ? TRACK_GATES[r.tel.stage].label : r.a.state);

      const speedText = r.tel.mnodesPerSec > 0 ? ` · ${Math.round(r.tel.mnodesPerSec * 1000)}K/s` : '';
      const labelMain = r.a.campaign ? `${r.a.owner} · ${r.a.campaign}` : r.a.owner;
      const labelSub = `${pctText}${speedText}`;

      ctx.font = '700 13px "Barlow Condensed", sans-serif';
      const wMain = ctx.measureText(labelMain).width;
      ctx.font = '400 12px "Barlow Condensed", sans-serif';
      const wSub = ctx.measureText(labelSub).width;
      const pillW = Math.max(wMain, wSub) + 12;
      const pillH = 28;
      const px = flipLeft ? rx - rad - 8 - pillW : rx + rad + 8;
      const py = ly - pillH / 2;

      // Crisp pit-wall tag background
      ctx.fillStyle = r.mine ? '#f4c400' : 'rgba(27, 31, 34, 0.90)';
      ctx.strokeStyle = isHover ? '#f4c400' : (r.mine ? '#f4c400' : 'rgba(185, 188, 184, 0.24)');
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.roundRect(px, py, pillW, pillH, 3);
      ctx.fill();
      ctx.stroke();

      ctx.textAlign = 'left';
      ctx.textBaseline = 'top';
      ctx.fillStyle = r.mine ? '#1b1f22' : '#f1efe9';
      ctx.font = '700 13px "Barlow Condensed", sans-serif';
      ctx.fillText(labelMain, px + 6, py + 2);

      ctx.fillStyle = r.mine ? '#2c3135' : '#b9bcb8';
      ctx.font = '400 11px "Barlow Condensed", sans-serif';
      ctx.fillText(labelSub, px + 6, py + 15);

      ctx.restore();
    }

    // Draw burst particles
    for (const p of this.particles) {
      ctx.save();
      ctx.globalAlpha = Math.max(0, p.life);
      ctx.fillStyle = p.color;
      ctx.beginPath();
      ctx.arc(p.x, p.y, p.r, 0, Math.PI * 2);
      ctx.fill();
      ctx.restore();
    }

    ctx.restore();
  }
}
