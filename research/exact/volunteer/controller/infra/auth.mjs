// Webhook HMAC, GitHub OIDC, Cloudflare Access JWT, and ADMIN_TOKEN auth (Layer 2).

import { b64urlToBytes, dec, enc, hexToBytes, now, readCookie, sha256Hex, timingSafeEq } from '../lib/util.mjs';
import { request } from './net.mjs';

export const OIDC_ISSUER = 'https://token.actions.githubusercontent.com';
export const JWKS_URL = `${OIDC_ISSUER}/.well-known/jwks`;
export const AUDIENCE = 'knot-controller';
export const ADMIN_COOKIE = 'pandmonium_admin';

const JWKS_TTL_MS = 3600 * 1000;
const JWKS_FORCE_GAP_MS = 60 * 1000;

let jwksCache = { t: 0, tried: 0, keys: null };
let accessKeys = { team: '', t: 0, tried: 0, keys: null };

export function resetAuthCaches() {
  jwksCache = { t: 0, tried: 0, keys: null };
  accessKeys = { team: '', t: 0, tried: 0, keys: null };
}

export async function signatureOk(env, header, raw) {
  const m = /^sha256=([0-9a-f]{64})$/i.exec(header || '');
  if (!m || !env.WEBHOOK_SECRET) return false;
  const key = await crypto.subtle.importKey('raw', enc.encode(env.WEBHOOK_SECRET), { name: 'HMAC', hash: 'SHA-256' }, false, ['verify']);
  return crypto.subtle.verify('HMAC', key, hexToBytes(m[1]), raw);
}

async function jwks(env, force) {
  const t = now(env);
  if (!force && jwksCache.keys && t - jwksCache.t < JWKS_TTL_MS) return jwksCache.keys;
  if (force && jwksCache.keys && t - jwksCache.tried < JWKS_FORCE_GAP_MS) return jwksCache.keys;
  jwksCache.tried = t;
  const r = await request(env, JWKS_URL, { headers: { 'User-Agent': 'pandmonium-controller' } });
  if (!r.ok) throw new Error(`jwks status ${r.status}`);
  jwksCache = { t, tried: t, keys: (await r.json()).keys || [] };
  return jwksCache.keys;
}

export async function verifyOidc(env, token) {
  const parts = String(token || '').split('.');
  if (parts.length !== 3) return null;
  let head, claims;
  try {
    head = JSON.parse(dec.decode(b64urlToBytes(parts[0])));
    claims = JSON.parse(dec.decode(b64urlToBytes(parts[1])));
  } catch { return null; }
  if (head.alg !== 'RS256' || typeof head.kid !== 'string') return null;
  let jwk = (await jwks(env, false)).find(k => k.kid === head.kid);
  if (!jwk) jwk = (await jwks(env, true)).find(k => k.kid === head.kid);
  if (!jwk) return null;
  const key = await crypto.subtle.importKey('jwk', { kty: jwk.kty, n: jwk.n, e: jwk.e, alg: 'RS256', ext: true },
    { name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256' }, false, ['verify']);
  const ok = await crypto.subtle.verify('RSASSA-PKCS1-v1_5', key, b64urlToBytes(parts[2]), enc.encode(`${parts[0]}.${parts[1]}`));
  if (!ok) return null;
  const t = Math.floor(now(env) / 1000);
  const aud = Array.isArray(claims.aud) ? claims.aud : [claims.aud];
  if (claims.iss !== OIDC_ISSUER || !aud.includes(AUDIENCE)) return null;
  if (!Number.isFinite(claims.exp) || claims.exp <= t) return null;
  if (Number.isFinite(claims.nbf) && claims.nbf > t + 60) return null;
  return claims;
}

async function teamKeys(env, force) {
  const team = String(env.ACCESS_TEAM);
  const t = now(env);
  const same = accessKeys.keys && accessKeys.team === team;
  if (!force && same && t - accessKeys.t < JWKS_TTL_MS) return accessKeys.keys;
  if (force && same && t - accessKeys.tried < JWKS_FORCE_GAP_MS) return accessKeys.keys;
  accessKeys = { ...accessKeys, tried: t };
  const r = await request(env, `https://${team}.cloudflareaccess.com/cdn-cgi/access/certs`);
  if (!r.ok) throw new Error(`access certs: status ${r.status}`);
  accessKeys = { team, t, tried: t, keys: (await r.json()).keys || [] };
  return accessKeys.keys;
}

export async function accessUser(env, request) {
  if (!env.ACCESS_TEAM || !env.ACCESS_AUD || !/^[a-z0-9-]{1,63}$/.test(env.ACCESS_TEAM)) return null;
  const token = request.headers.get('Cf-Access-Jwt-Assertion') || '';
  const parts = token.split('.');
  if (parts.length !== 3) return null;
  let head, claims;
  try {
    head = JSON.parse(dec.decode(b64urlToBytes(parts[0])));
    claims = JSON.parse(dec.decode(b64urlToBytes(parts[1])));
  } catch { return null; }
  if (head.alg !== 'RS256' || typeof head.kid !== 'string') return null;
  let jwk = (await teamKeys(env, false)).find(k => k.kid === head.kid);
  if (!jwk) jwk = (await teamKeys(env, true)).find(k => k.kid === head.kid);
  if (!jwk) return null;
  const key = await crypto.subtle.importKey('jwk', { kty: jwk.kty, n: jwk.n, e: jwk.e, alg: 'RS256', ext: true },
    { name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256' }, false, ['verify']);
  if (!(await crypto.subtle.verify('RSASSA-PKCS1-v1_5', key, b64urlToBytes(parts[2]), enc.encode(`${parts[0]}.${parts[1]}`)))) return null;
  const t = Math.floor(now(env) / 1000);
  const aud = Array.isArray(claims.aud) ? claims.aud : [claims.aud];
  if (claims.iss !== `https://${env.ACCESS_TEAM}.cloudflareaccess.com` || !aud.includes(env.ACCESS_AUD)) return null;
  if (!Number.isFinite(claims.exp) || claims.exp <= t) return null;
  const email = String(claims.email || '').toLowerCase();
  const allowed = String(env.ADMIN_EMAILS || '').toLowerCase().split(',').map(x => x.trim()).filter(Boolean);
  if (!email || !allowed.includes(email)) return null;
  return email;
}

export async function tokenCookieValue(env) {
  return sha256Hex(`pandmonium-admin-cookie:${env.ADMIN_TOKEN}`);
}

export async function tokenUser(env, request) {
  const secret = String(env.ADMIN_TOKEN || '');
  if (!secret) return null;
  const auth = request.headers.get('Authorization') || '';
  if (auth.startsWith('Bearer ')) {
    const [given, expected] = await Promise.all([sha256Hex(auth.slice(7).trim()), sha256Hex(secret)]);
    return timingSafeEq(given, expected) ? 'admin' : null;
  }
  const cookie = readCookie(request, ADMIN_COOKIE);
  if (cookie) {
    const expected = await tokenCookieValue(env);
    return timingSafeEq(cookie, expected) ? 'admin' : null;
  }
  return null;
}
