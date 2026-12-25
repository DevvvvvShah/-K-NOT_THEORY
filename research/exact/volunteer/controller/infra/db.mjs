// D1 database helpers, settings, event logging, alerts, and assignment completion (Layer 2).

import { CAMPAIGN_ID_RE, iso, now } from '../lib/util.mjs';
import { dayOf } from '../lib/quota.mjs';
import { request } from './net.mjs';

// draining: nothing is left to claim, the last tasks of the run are ending.  The fork can already get its next run.
export const ACTIVE = ['dispatched', 'running'];
export const CLAIMABLE = [...ACTIVE, 'draining'];
export const LIVE = [...CLAIMABLE, 'collecting'];
const inSql = xs => xs.map(x => `'${x}'`).join(',');
export const ACTIVE_SQL = inSql(ACTIVE);
export const CLAIMABLE_SQL = inSql(CLAIMABLE);
export const LIVE_SQL = inSql(LIVE);
export const MAX_DEADLINE_HOURS = 24;
export const DEFAULT_INTERVAL_MIN = 5;
export const PRUNE_AFTER_MS = 6 * 3600 * 1000;
export const PRUNE_EVERY_MS = 6 * 3600 * 1000;
export const ALERT_KINDS = new Set(['error', 'expired', 'paused', 'refused', 'needs_sync', 'campaign_done', 'witness', 'test']);
export const ALERT_GAP_MS = 15 * 60 * 1000;

export const q = (env, sql, ...args) => env.DB.prepare(sql).bind(...args);

/** Add the rows that D1 bills for a result to the counter of this invocation (infra/net.mjs). */
function count(env, res) {
  if (env.USED) for (const r of Array.isArray(res) ? res : [res]) {
    env.USED.w += r?.meta?.rows_written || 0;
    env.USED.r += r?.meta?.rows_read || 0;
  }
  return res;
}
export const batch = async (env, stmts) => count(env, await env.DB.batch(stmts));
const run = async (env, sql, args) => count(env, await q(env, sql, ...args).all());
export const one = async (env, sql, ...args) => (await run(env, sql, args)).results?.[0] ?? null;
export const rows = async (env, sql, ...args) => {
  const res = await run(env, sql, args);
  if (res?.meta?.rows_read > 500) {
    console.warn(`D1 high scan: ${res.meta.rows_read} rows_read on ${String(sql).slice(0, 100)}`);
  }
  return res.results || [];
};
export const exec = async (env, sql, ...args) => count(env, await q(env, sql, ...args).run());

let indexedDbs = new WeakSet();

export function resetDbCaches() {
  indexedDbs = new WeakSet();
}

// Raise this when ensureIndexes changes, so that it runs once more.
const DB_VERSION = '3';

/** Bring an existing database up to date (idempotent).  An isolate that finds the version in place does one read. */
export async function ensureIndexes(env) {
  if (!env?.DB || typeof env.DB.batch !== 'function' || indexedDbs.has(env.DB)) return;
  try {
    if ((await one(env, 'SELECT v FROM settings WHERE k = ?', 'db_version'))?.v === DB_VERSION) { indexedDbs.add(env.DB); return; }
  } catch { /* old database */ }
  let ok = true;
  try {
    await batch(env, [
      q(env, 'CREATE INDEX IF NOT EXISTS idx_assignments_campaign_created ON assignments(campaign, created DESC)'),
      q(env, 'CREATE INDEX IF NOT EXISTS idx_assignments_campaign_state ON assignments(campaign, state)'),
      q(env, 'CREATE INDEX IF NOT EXISTS idx_assignments_created ON assignments(created DESC)'),
      q(env, 'CREATE INDEX IF NOT EXISTS idx_assignments_repo_created ON assignments(repo, created DESC)'),
      q(env, 'CREATE INDEX IF NOT EXISTS idx_assignments_state_created ON assignments(state, created)'),
      q(env, 'CREATE INDEX IF NOT EXISTS idx_assignments_state_finished ON assignments(state, finished)'),
      q(env, 'DROP INDEX IF EXISTS idx_assignments_run_id'),      // nothing looks a run up by it
      q(env, 'CREATE INDEX IF NOT EXISTS idx_live_wus_assignment ON live_wus(assignment)'),
      q(env, 'DROP INDEX IF EXISTS idx_progress_state_updated'),
      q(env, 'CREATE INDEX IF NOT EXISTS idx_progress_asg_state ON progress(assignment, state)'),
      q(env, 'CREATE INDEX IF NOT EXISTS idx_forks_state ON forks(state)'),
    ]);
  } catch { ok = false; }
  for (const col of [
    'vms_done INTEGER DEFAULT 0',
    'tasks_done INTEGER DEFAULT 0',
    'nodes_done INTEGER DEFAULT 0',
    'cpu_secs INTEGER DEFAULT 0',
    'claim_cursor INTEGER DEFAULT 0',
  ]) {
    try { await exec(env, `ALTER TABLE assignments ADD COLUMN ${col}`); }
    catch (e) {
      if (!/duplicate column/i.test(String(e?.message || e))) ok = false;
    }
  }
  for (const col of [
    'ewma_campaign TEXT',
    'ewma_tasks_ch REAL',
    'ewma_mnodes_cs REAL',
    'ewma_cv REAL',
    'ewma_eff REAL',
    'ewma_samples INTEGER DEFAULT 0',
  ]) {
    try { await exec(env, `ALTER TABLE forks ADD COLUMN ${col}`); }
    catch (e) {
      if (!/duplicate column/i.test(String(e?.message || e))) ok = false;
    }
  }
  // The old rule was one live assignment per fork.  A run that drains or is being collected no longer blocks its fork.
  try {
    await batch(env, [
      q(env, `CREATE UNIQUE INDEX IF NOT EXISTS one_active_assignment_per_fork ON assignments(repo) WHERE state IN (${ACTIVE_SQL})`),
      q(env, 'DROP INDEX IF EXISTS one_live_assignment_per_fork'),
    ]);
  } catch { ok = false; }
  if (!ok) return;
  try { await exec(env, 'INSERT OR REPLACE INTO settings (k, v) VALUES (?, ?)', 'db_version', DB_VERSION); } catch { /* tried again by the next isolate */ }
  indexedDbs.add(env.DB);
}

export async function getSettings(env) {
  try { return Object.fromEntries((await rows(env, 'SELECT k, v FROM settings')).map(r => [r.k, r.v])); }
  catch { return {}; }
}

export async function setSetting(env, k, v) {
  if (v === null || v === undefined || v === '') await exec(env, 'DELETE FROM settings WHERE k = ?', k);
  else await exec(env, 'INSERT INTO settings (k, v) VALUES (?, ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v', k, String(v));
}

/** Atomic compare-and-swap update on a settings row (prevents lost updates under concurrent Workers). */
export async function casSetting(env, k, transform, maxRetries = 8) {
  for (let i = 0; i < maxRetries; i++) {
    const row = await one(env, 'SELECT v FROM settings WHERE k = ?', k);
    const prev = row ? row.v : null;
    const next = transform(prev);
    const nextStr = (next === null || next === undefined || next === '') ? null : String(next);
    if (nextStr === prev) return nextStr;
    if (prev === null) {
      const res = await exec(env, 'INSERT OR IGNORE INTO settings (k, v) VALUES (?, ?)', k, nextStr);
      if (res?.meta?.changes) return nextStr;
    } else if (nextStr === null) {
      const res = await exec(env, 'DELETE FROM settings WHERE k = ? AND v = ?', k, prev);
      if (res?.meta?.changes) return null;
    } else {
      const res = await exec(env, 'UPDATE settings SET v = ? WHERE k = ? AND v = ?', nextStr, k, prev);
      if (res?.meta?.changes) return nextStr;
    }
  }
  return null;
}

const FLUSH_ONE_IN = 20;

/** Add this invocation to the day's usage.  One in twenty does, for twenty: the count itself must cost next to nothing. */
export async function recordUsage(env) {
  if (!env.USED || Math.random() * FLUSH_ONE_IN >= 1) return;
  const d = dayOf(now(env)), n = FLUSH_ONE_IN;
  const add = [env.USED.w * n, env.USED.r * n, n];
  await exec(env, `INSERT INTO settings (k, v) VALUES ('usage', json_object('d', ?, 'w', ?, 'r', ?, 'q', ?))
    ON CONFLICT(k) DO UPDATE SET v = CASE WHEN json_extract(v, '$.d') = ?
      THEN json_object('d', ?, 'w', json_extract(v, '$.w') + ?, 'r', json_extract(v, '$.r') + ?, 'q', json_extract(v, '$.q') + ?)
      ELSE excluded.v END`, d, ...add, d, d, ...add);
}

export function campaignUrls(env, settings) {
  const id = settings && CAMPAIGN_ID_RE.test(settings.campaign || '') ? settings.campaign : null;
  if (!id) return { campaignUrl: env.CAMPAIGN_URL, statusUrl: env.STATUS_URL };
  return {
    campaignUrl: String(env.CAMPAIGN_URL).replace(/\/campaigns\/[^/]+\/campaign\.json$/, `/campaigns/${id}/campaign.json`),
    statusUrl: String(env.STATUS_URL).replace(/\/ledger\/[^/]+\/status\.json$/, `/ledger/${id}/status.json`),
  };
}

export async function alert(env, kind, detail, force = false) {
  if (!env.ALERT_WEBHOOK || !/^https:\/\//.test(env.ALERT_WEBHOOK)) return false;
  const set = await getSettings(env);
  const last = Date.parse(set[`alert_at:${kind}`] || '');
  const held = Number(set[`alert_held:${kind}`] || 0);
  if (!force && Number.isFinite(last) && now(env) - last < ALERT_GAP_MS) {
    await setSetting(env, `alert_held:${kind}`, held + 1);
    return false;
  }
  const text = `PanDMONium ${kind}: ${String(detail).slice(0, 300)}` + (held ? ` (and ${held} more ${kind} since the last alert)` : '');
  const r = await request(env, env.ALERT_WEBHOOK, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ content: text, text }),
  });
  await setSetting(env, `alert_at:${kind}`, iso(now(env)));
  await setSetting(env, `alert_held:${kind}`, '');
  return r.ok;
}

/** The range audit runs random chunks again (vol-audit.yml).  A mismatch above the number already seen pauses the
 *  scheduler and alerts; after the operator resumes, only a further mismatch pauses it again. */
export async function noteAuditMismatches(env, campaign, count, set) {
  const key = `audit_mismatches_seen:${campaign}`;
  if (!Number.isInteger(count) || count <= Number(set[key] || 0)) return false;
  await setSetting(env, key, count);
  await setSetting(env, 'paused', '1');
  const msg = `AUDIT MISMATCH: ${count} chunk(s) of campaign ${campaign} gave another answer when run again; scheduler paused (see audits.ndjson)`;
  await log(env, 'audit', msg);
  try { await alert(env, 'audit', msg, true); } catch { /* an alert never stops the controller */ }
  return true;
}

export async function log(env, kind, detail) {
  await exec(env, 'INSERT INTO events (t, kind, detail) VALUES (?, ?, ?)', iso(now(env)), kind, String(detail).slice(0, 300));
  if (ALERT_KINDS.has(kind)) {
    try { await alert(env, kind, detail); } catch { /* an alert never stops the controller */ }
  }
}

/** Close an assignment and immediately free its live_wus, collecting, and progress rows. */
export async function finish(env, id, state, outcome, extra = []) {
  await batch(env, [
    q(env, `UPDATE assignments SET state = ?, outcome = ?, finished = ? WHERE id = ? AND state IN (${LIVE_SQL})`, state, JSON.stringify(outcome || {}), iso(now(env)), id),
    q(env, 'DELETE FROM live_wus WHERE assignment = ?', id),
    q(env, 'DELETE FROM collecting WHERE assignment = ?', id),
    q(env, 'DELETE FROM progress WHERE assignment = ?', id),
    ...extra,
  ]);
}
