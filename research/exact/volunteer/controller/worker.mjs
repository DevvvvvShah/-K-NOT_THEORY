// PanDMONium controller entry point (thin router over the 4-layer acyclic ESM layout).
//   lib/      pure utilities, interval algebra, sizing
//   infra/    D1 database, GitHub App/API client, HMAC/OIDC/Access auth
//   handlers/ scheduler, webhooks, callbacks (/progress, /collected), status/badge
//   admin/    /admin console, self-check, live state, commands

import { CORS, json } from './lib/util.mjs';
import { ensureIndexes, recordUsage, resetDbCaches } from './infra/db.mjs';
import { newInvocation } from './infra/net.mjs';
import { resetGithubCaches } from './infra/github.mjs';
import { resetAuthCaches } from './infra/auth.mjs';
import { prune, schedule } from './handlers/scheduler.mjs';
import { resetPoolCaches } from './handlers/pool.mjs';
import { webhook } from './handlers/webhooks.mjs';
import { claim, collected, progress } from './handlers/callbacks.mjs';
import { badge, cachedStatus, resetStatusCaches } from './handlers/status.mjs';
import { admin, resetAdminCaches } from './admin/index.mjs';

export { alert, campaignUrls } from './infra/db.mjs';
export { pkcs1ToPkcs8, appJwt } from './infra/github.mjs';
export { verifyOidc } from './infra/auth.mjs';
export { orderHint, maxAssignmentWus } from './lib/sizing.mjs';
export { parseRanges, subtractRanges, intersectRanges, takeRanges, coverageBins } from './lib/intervals.mjs';
export { prune, schedule } from './handlers/scheduler.mjs';
export { resetAdminCaches };

export function resetCaches() {
  resetDbCaches();
  resetPoolCaches();
  resetGithubCaches();
  resetAuthCaches();
  resetStatusCaches();
  resetAdminCaches();
}

async function answer(request, env, ctx) {
  const { pathname } = new URL(request.url);
  try {
    if (request.method === 'OPTIONS') return new Response(null, { status: 204, headers: CORS });
    if (pathname === '/admin' || pathname.startsWith('/admin/')) {
      await ensureIndexes(env);
      return await admin(request, env);
    }
    if (pathname === '/status' && request.method === 'GET') {
      return await cachedStatus(request, env, ctx);
    }
    const b = /^\/badge\/([A-Za-z0-9-]{1,39})\.svg$/.exec(pathname);
    if (b && request.method === 'GET') return await badge(env, b[1]);
    if (request.method !== 'POST') return json({ error: 'not found' }, 404);
    if (pathname === '/webhook') { await ensureIndexes(env); return await webhook(request, env, ctx); }
    if (pathname === '/progress') { await ensureIndexes(env); return await progress(request, env, ctx); }
    if (pathname === '/claim') { await ensureIndexes(env); return await claim(request, env, ctx); }
    if (pathname === '/collected') { await ensureIndexes(env); return await collected(request, env, ctx); }
    return json({ error: 'not found' }, 404);
  } catch (e) {
    console.error('controller error:', e && e.message);
    return json({ error: 'internal error' }, 500);
  }
}

export default {
  async fetch(request, bindings, ctx) {
    const env = newInvocation(bindings);
    // counted when all is done, also what goes on after the answer
    const after = [];
    const own = ctx?.waitUntil ? { waitUntil: p => { after.push(p); ctx.waitUntil(p); } } : ctx;
    try { return await answer(request, env, own); }
    finally { ctx?.waitUntil?.((async () => { while (after.length) await Promise.allSettled(after.splice(0)); await recordUsage(env); })().catch(() => {})); }
  },
  async scheduled(_event, bindings, ctx) {
    const env = newInvocation(bindings);
    ctx.waitUntil((async () => {
      await ensureIndexes(env);
      try { await prune(env); } catch (e) { console.error('prune failed:', e && e.message); }
      await schedule(env, { cron: true });
      try { await recordUsage(env); } catch { /* the database refuses */ }
    })());
  },
};
