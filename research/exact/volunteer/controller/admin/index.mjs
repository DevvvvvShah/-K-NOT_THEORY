// /admin router (Layer 4).

import { ADMIN_HEADERS, json, now, sha256Hex, timingSafeEq } from '../lib/util.mjs';
import { ADMIN_COOKIE, accessUser, resetAuthCaches, tokenCookieValue, tokenUser } from '../infra/auth.mjs';
import { appJwt, gh } from '../infra/github.mjs';
import { selfCheck } from './selfcheck.mjs';
import { ADMIN_STATE_CACHE_MS, campaigns, state } from './state.mjs';
import { command } from './commands.mjs';
import { PAGE } from './page.mjs';

const LOGIN_CSP = "default-src 'none'; style-src 'unsafe-inline'; base-uri 'none'; form-action 'self'; frame-ancestors 'none'";

let stateMemo = null;

export function resetAdminCaches() {
  resetAuthCaches();
  stateMemo = null;
}

function loginPage(msg) {
  const err = msg ? `<p class="err">${msg}</p>` : '';
  return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>PanDMONium admin</title>
<style>body{margin:0;min-height:100vh;display:grid;place-items:center;background:#111317;color:#e8eaf0;font:15px/1.5 system-ui,-apple-system,sans-serif}
form{width:min(360px,90vw);padding:24px;border:1px solid #2a2f3a;border-radius:10px;background:#181b22}
h1{margin:0 0 8px;font-size:18px}p{margin:0 0 14px;color:#9aa3b2;font-size:13px}.err{color:#ff7b72}
input{width:100%;box-sizing:border-box;padding:10px 12px;border:1px solid #303642;border-radius:6px;background:#0d0f14;color:#fff;font:14px ui-monospace,monospace}
button{width:100%;margin-top:12px;padding:10px;border:0;border-radius:6px;background:#2f81f7;color:#fff;font-weight:600;cursor:pointer}
button:hover{background:#388bfd}</style></head>
<body><form method="post" action="/admin/login"><h1>PanDMONium admin</h1>
<p>Enter the controller's <code>ADMIN_TOKEN</code> secret.</p>${err}
<input type="password" name="token" placeholder="ADMIN_TOKEN" autocomplete="current-password" required autofocus>
<button type="submit">Sign in</button></form></body></html>`;
}

export async function admin(request, env) {
  const url = new URL(request.url);
  const hasAccess = Boolean(env.ACCESS_TEAM && env.ACCESS_AUD && env.ADMIN_EMAILS);
  const hasToken = Boolean(String(env.ADMIN_TOKEN || ''));
  if (!hasAccess && !hasToken) {
    return new Response('The control panel is off: set ADMIN_TOKEN (or ACCESS_TEAM, ACCESS_AUD and ADMIN_EMAILS) in Worker settings.', { status: 503, headers: ADMIN_HEADERS });
  }
  const isHttps = url.protocol === 'https:';
  const secureFlag = isHttps ? '; Secure' : '';
  if (hasToken && url.pathname === '/admin/logout') {
    return new Response(null, { status: 303, headers: { ...ADMIN_HEADERS, Location: '/admin',
      'Set-Cookie': `${ADMIN_COOKIE}=; HttpOnly${secureFlag}; SameSite=Strict; Path=/admin; Max-Age=0` } });
  }
  if (hasToken && url.pathname === '/admin/login') {
    if (request.method !== 'POST') return new Response('', { status: 405, headers: ADMIN_HEADERS });
    let given = '';
    const ct = request.headers.get('Content-Type') || '';
    if (ct.includes('application/x-www-form-urlencoded') || ct.includes('multipart/form-data')) {
      try { given = String((await request.formData()).get('token') || ''); } catch { given = ''; }
    } else if (ct.includes('application/json')) {
      try { given = String((await request.json()).token || ''); } catch { given = ''; }
    }
    const [givenH, expectedH] = await Promise.all([sha256Hex(given), sha256Hex(String(env.ADMIN_TOKEN))]);
    if (!given || !timingSafeEq(givenH, expectedH)) {
      return new Response(loginPage('Invalid token.'), { status: 403, headers: { ...ADMIN_HEADERS, 'Content-Type': 'text/html; charset=utf-8', 'Content-Security-Policy': LOGIN_CSP } });
    }
    const val = await tokenCookieValue(env);
    return new Response(null, { status: 303, headers: { ...ADMIN_HEADERS, Location: '/admin',
      'Set-Cookie': `${ADMIN_COOKIE}=${val}; HttpOnly${secureFlag}; SameSite=Strict; Path=/admin; Max-Age=2592000` } });
  }
  const who = (hasAccess ? await accessUser(env, request) : null) || (hasToken ? await tokenUser(env, request) : null);
  if (!who) {
    if (hasToken && (url.pathname === '/admin' || url.pathname === '/admin/') && request.method === 'GET') {
      return new Response(loginPage(''), { status: 401, headers: { ...ADMIN_HEADERS, 'Content-Type': 'text/html; charset=utf-8', 'Content-Security-Policy': LOGIN_CSP } });
    }
    return new Response('Not logged in, or not an operator.', { status: 403, headers: ADMIN_HEADERS });
  }
  if (url.pathname === '/admin' || url.pathname === '/admin/') {
    if (request.method !== 'GET') return new Response('', { status: 405, headers: ADMIN_HEADERS });
    return new Response(PAGE, { headers: { ...ADMIN_HEADERS, 'Content-Type': 'text/html; charset=utf-8',
      'Content-Security-Policy': "default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; connect-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'" } });
  }
  if (request.headers.get('X-Admin') !== '1') return json({ error: 'missing X-Admin header' }, 400, ADMIN_HEADERS);
  const route = url.pathname.slice('/admin/api/'.length);
  if (request.method === 'GET') {
    if (route === 'state') {
      const t = now(env);
      const fresh = url.searchParams.get('fresh') === '1';
      if (!fresh && !env.CLOCK && stateMemo && stateMemo.db === env.DB && t - stateMemo.t < ADMIN_STATE_CACHE_MS) {
        return json({ who, ...stateMemo.data }, 200, ADMIN_HEADERS);
      }
      const data = await state(env);
      if (!env.CLOCK) stateMemo = { t, db: env.DB, data };
      return json({ who, ...data }, 200, ADMIN_HEADERS);
    }
    if (route === 'check') return json({ checks: await selfCheck(env, url.origin) }, 200, ADMIN_HEADERS);
    if (route === 'campaigns') return json(await campaigns(env), 200, ADMIN_HEADERS);
    if (route === 'deliveries') {
      const r = await gh(env, 'GET', '/app/hook/deliveries?per_page=50', await appJwt(env));
      if (r.status !== 200 || !Array.isArray(r.data)) return json({ error: `GitHub answered ${r.status}` }, 200, ADMIN_HEADERS);
      return json({ deliveries: r.data.map(d => ({ id: d.id, at: d.delivered_at, event: d.event, action: d.action, code: d.status_code, redelivery: d.redelivery })) }, 200, ADMIN_HEADERS);
    }
  } else if (request.method === 'POST' && route === 'command') {
    let body;
    try { body = await request.json(); } catch { return json({ error: 'bad json' }, 400, ADMIN_HEADERS); }
    stateMemo = null;
    return json(await command(env, who, body || {}), 200, ADMIN_HEADERS);
  }
  return json({ error: 'not found' }, 404, ADMIN_HEADERS);
}
