// Shared constants, encoding, crypto, and HTTP response helpers (Layer 1: pure, zero internal imports).

export const enc = new TextEncoder();
export const dec = new TextDecoder();

export const ID_RE = /^[0-9a-f]{32}$/;
export const REPO_RE = /^[A-Za-z0-9-]{1,39}\/[A-Za-z0-9._-]{1,100}$/;
export const CAMPAIGN_ID_RE = /^[A-Za-z0-9-]{1,40}$/;

export const CORS = {
  'Access-Control-Allow-Origin': '*',
  'Access-Control-Allow-Methods': 'GET, OPTIONS',
  'Access-Control-Allow-Headers': 'Content-Type',
};

export const ADMIN_HEADERS = {
  'Cache-Control': 'no-store',
  'X-Frame-Options': 'DENY',
  'Referrer-Policy': 'no-referrer',
  'X-Content-Type-Options': 'nosniff',
};

export const now = env => (env.CLOCK ? env.CLOCK() : Date.now());
export const iso = ms => new Date(ms).toISOString().replace(/\.\d+Z$/, 'Z');

export function json(obj, status = 200, extra = {}) {
  return new Response(JSON.stringify(obj), {
    status,
    headers: { 'Content-Type': 'application/json', ...extra },
  });
}

export function b64urlToBytes(s) {
  const str = String(s);
  const b = atob(str.replace(/-/g, '+').replace(/_/g, '/').padEnd(Math.ceil(str.length / 4) * 4, '='));
  return Uint8Array.from(b, c => c.charCodeAt(0));
}

export function bytesToB64url(bytes) {
  let s = '';
  for (const b of bytes) s += String.fromCharCode(b);
  return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}

export const hex = bytes => [...bytes].map(b => b.toString(16).padStart(2, '0')).join('');

export function hexToBytes(h) {
  if (!/^([0-9a-f]{2})+$/i.test(h)) return null;
  return Uint8Array.from(h.match(/../g), x => parseInt(x, 16));
}

export function randomId() {
  return hex(crypto.getRandomValues(new Uint8Array(16)));
}

export async function sha256Hex(s) {
  const buf = await crypto.subtle.digest('SHA-256', enc.encode(String(s)));
  return hex(new Uint8Array(buf));
}

/** Constant-time equality of two strings via SHA-256 digest comparison without early exit. */
export async function sameSecret(a, b) {
  const [x, y] = await Promise.all([a, b].map(async s => new Uint8Array(await crypto.subtle.digest('SHA-256', enc.encode(String(s))))));
  let d = 0;
  for (let i = 0; i < x.length; i++) d |= x[i] ^ y[i];
  return d === 0;
}

export function timingSafeEq(a, b) {
  if (typeof a !== 'string' || typeof b !== 'string' || a.length !== b.length) return false;
  let diff = 0;
  for (let i = 0; i < a.length; i++) diff |= a.charCodeAt(i) ^ b.charCodeAt(i);
  return diff === 0;
}

export function readCookie(request, name) {
  const raw = request.headers.get('Cookie') || '';
  for (const part of raw.split(';')) {
    const i = part.indexOf('=');
    if (i < 0) continue;
    if (part.slice(0, i).trim() === name) return part.slice(i + 1).trim();
  }
  return '';
}

export const intOr = (v, lo, hi) => {
  const n = Number(v);
  return Number.isInteger(n) && n >= lo && n <= hi ? n : NaN;
};
