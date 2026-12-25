// Outgoing requests, counted (Layer 1).
//
// Cloudflare's Free plan allows 50 external requests per invocation; the 51st fails, and so would whatever it was
// needed for.  worker.mjs gives each invocation its own counter (env.FETCHES).  Work that can wait looks at
// fetchesLeft() first and is left for the next invocation (scheduler.mjs, pass_more).

export const MAX_FETCHES = 50;
// GitHub answers a renamed repository with a redirect, which counts as well
const REDIRECT_MARGIN = 4;

export const newInvocation = env => ({ ...env, FETCHES: { used: 0 }, USED: { w: 0, r: 0 } });

export const fetchesLeft = env => (env.FETCHES ? MAX_FETCHES - REDIRECT_MARGIN - env.FETCHES.used : Infinity);

export async function request(env, url, init) {
  if (fetchesLeft(env) < 1) throw new Error('no outgoing request left in this invocation');
  if (env.FETCHES) env.FETCHES.used++;
  return fetch(url, init);
}
