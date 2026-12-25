// The daily limits of Cloudflare's Free plan and what the Worker does to stay below them (Layer 1: pure).
// Read on 2026-12-25 from developers.cloudflare.com (workers/platform/limits, d1/platform/pricing).  They reset at 00:00 UTC.
// Beyond them D1 refuses every query, or Cloudflare every request (error 1027, status 429), until the reset.

export const DAILY = { w: 100_000, r: 5_000_000, q: 100_000 };      // D1 rows written, D1 rows read, Worker requests
export const TARGET = 0.4;                                          // the part of a day's limit that claims may lead to
const CLAIM_COST = { w: 3, r: 100, q: 1.5 };                        // measured 2.6, 25 and 1; rounded up
const HORIZON_S = 6 * 3600;

export const dayOf = ms => new Date(ms).toISOString().slice(0, 10);

/** The day's usage from its settings row: {w, r, q}, zeros on a new day. */
export function usageOf(value, ms) {
  let u = null;
  try { u = JSON.parse(value || 'null'); } catch { u = null; }
  return u?.d === dayOf(ms) ? { w: Number(u.w) || 0, r: Number(u.r) || 0, q: Number(u.q) || 0 } : { w: 0, r: 0, q: 0 };
}

export const pressure = u => Math.max(...Object.keys(DAILY).map(k => u[k] / DAILY[k]));

/**
 * How long a claim must last (seconds) so that `claimers` of them spend, in the next six hours, no more than what is
 * left of TARGET of each limit.  Each hour then takes at most a sixth of the rest, so the end of a campaign may use
 * short claims, and the day still never gets to TARGET.  Once it is used up by something else, a claim lasts as long as
 * the run, which is a few claims per VM and day.
 */
export function minClaimSecs(u, claimers, ms) {
  const left = Math.min(HORIZON_S, 86400 - Math.floor(ms / 1000) % 86400);
  let secs = 0;
  for (const k of Object.keys(DAILY)) {
    const budget = TARGET * DAILY[k] - u[k];
    secs = Math.max(secs, budget > 0 ? claimers * left * CLAIM_COST[k] / budget : Infinity);
  }
  return secs;
}
