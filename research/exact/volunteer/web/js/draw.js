// Shared helpers: colours, small maths, text on canvas, the top view of a car, and a frame loop that runs only when seen.

export const NAVY = '#0e1a3c', PAPAYA = '#ff7a21', SKY = '#a5d5ee', WHITE = '#ffffff', OPEN = '#24366b', DISPUTED = '#b3121f';
export const FONT = '"Mona Sans", system-ui, sans-serif';
export const mod = (a, n) => ((a % n) + n) % n;
export const clamp = (x, a, b) => Math.max(a, Math.min(b, x));
export const mix = (a, b, t) => a + (b - a) * t;
const calm = globalThis.matchMedia?.('(prefers-reduced-motion: reduce)');
export const reduced = () => calm?.matches || false;
const channels = new Map();
/** '#rrggbb' as [r, g, b], 0 to 255. */
export function rgb(hex) {
  let c = channels.get(hex);
  if (!c) { c = [1, 3, 5].map(i => parseInt(hex.slice(i, i + 2), 16)); if (channels.size > 500) channels.clear(); channels.set(hex, c); }
  return c;
}
export const blend = (a, b, t) => { const x = rgb(a), y = rgb(b); return '#' + x.map((v, i) => Math.round(mix(v, y[i], t)).toString(16).padStart(2, '0')).join(''); };

// HD draws every pixel of the screen, SD about a third of them. Until the visitor chooses, a device that cannot keep up
// in HD is moved to SD.
let quality = 'hd', chosen = false, slow = 0, tell = () => {};
export function setQuality(q, byVisitor = true) { quality = q === 'sd' ? 'sd' : 'hd'; chosen ||= byVisitor; slow = 0; tell(quality); }
export const hd = () => quality === 'hd';
export function onQuality(f) { tell = f; }
export function pace(ms) {
  if (chosen || quality === 'sd') return;
  slow = clamp(slow + (ms > 24 ? 1 : -.35), 0, 60);
  if (slow >= 60) setQuality('sd', false);
}
/** Match a canvas's backing store to its element. `words`: keep text sharp in SD too. Returns [width, height, pixel ratio]. */
export function size(canvas, words = false) {
  const full = Math.min(window.devicePixelRatio || 1, 2), d = quality === 'hd' ? full : words ? Math.min(full, 1) : .6, W = canvas.clientWidth, H = canvas.clientHeight;
  const w = Math.max(1, Math.round(W * d)), h = Math.max(1, Math.round(H * d));
  if (canvas.width !== w || canvas.height !== h) { canvas.width = w; canvas.height = h; }
  return [W, H, d];
}

const widths = new Map();
let fontReady = false;
globalThis.document?.fonts?.ready.then(() => { fontReady = true; widths.clear(); });
/** Width of a text at 1 px. Measuring is slow, so widths are kept. */
export function widthOf(g, text, weight) {
  const key = weight + text; let w = widths.get(key);
  if (w === undefined || !fontReady) { g.font = `${weight} 100px ${FONT}`; w = g.measureText(text).width / 100; if (widths.size > 400) widths.clear(); widths.set(key, w); }
  return w;
}
/** Fill `text` centred on (x, y), shrunk to fit `max`. */
export function label(g, text, x, y, px, max, weight = 800, color = NAVY) {
  const fit = Math.min(px, max / widthOf(g, text, weight));
  g.fillStyle = color; g.textAlign = 'center'; g.textBaseline = 'middle'; g.font = `${weight} ${fit.toFixed(1)}px ${FONT}`; g.fillText(text, x, y);
}

// One car, seen from above, nose to the right, about 56 by 24 units.
const BODY = 'M-22-4-12-8 3-7 10-3 27-1.8V1.8L10 3 3 7-12 8-22 4z';
const WINGS = 'M-28-10h6v20h-6zM24-12h5v24h-5z';
const WHEELS = 'M-20-13h12v7h-12zM-20 6h12v7h-12zM9-12h10v6H9zM9 6h10v6H9z';
let shapes = null;
export function car(g, x, y, angle, k, color) {
  shapes ||= [WHEELS, WINGS, BODY].map(d => new Path2D(d));
  g.save(); g.translate(x, y); g.rotate(angle); g.scale(k, k);
  g.fillStyle = NAVY; g.fill(shapes[0]); g.strokeStyle = NAVY; g.lineWidth = 2.6; g.lineJoin = 'round'; g.stroke(shapes[1]); g.stroke(shapes[2]);
  g.fillStyle = color; g.fill(shapes[1]); g.fill(shapes[2]);
  g.restore();
}
export const carSvg = color => `<svg viewBox="-30 -14 61 28" aria-hidden="true"><path d="${WHEELS}" fill="${NAVY}"/><path d="${WINGS}${BODY}" fill="${color}" stroke="${NAVY}" stroke-width="1.6" stroke-linejoin="round"/><ellipse cx="-1" rx="6" ry="3.6" fill="${NAVY}"/><circle cx="-2" r="2.4" fill="#fff"/></svg>`;

/** Call step(now, dt) every frame while `el` is on screen, the tab is visible and step returns true. */
export function loop(el, step) {
  let raf = 0, last = 0, seen = true;
  const tick = now => { raf = 0; const dt = clamp(now - last, 0, 50); last = now; if (step(now, dt)) wake(); };
  const wake = () => { if (!raf && seen && document.visibilityState !== 'hidden') raf = requestAnimationFrame(tick); };
  new IntersectionObserver(es => { seen = es[es.length - 1].isIntersecting; wake(); }).observe(el);
  document.addEventListener('visibilitychange', wake);
  return wake;
}
