// /admin/api/command handler (Layer 4).

import { CAMPAIGN_ID_RE, REPO_RE, ID_RE, intOr, iso, now } from '../lib/util.mjs';
import {
  DEFAULT_MAX_PARTS_PER_RUN, HARD_MAX_PARTS_PER_RUN, MAX_TARGET_RUN_MIN, maxAssignmentWus,
} from '../lib/sizing.mjs';
import {
  LIVE, LIVE_SQL, MAX_DEADLINE_HOURS, alert, campaignUrls, exec, finish, getSettings, log, one, rows, setSetting,
} from '../infra/db.mjs';
import {
  appJwt, checkFork, collectInputs, forkCurrent, getJson, gh, installationToken, ownToken, syncFork,
} from '../infra/github.mjs';
import { fetchesLeft } from '../infra/net.mjs';
import { schedule } from '../handlers/scheduler.mjs';

export const DRYRUN_CAMPAIGN = 'DRYRUN-N24';

async function mainSha(env) {
  try {
    const r = await gh(env, 'GET', `/repos/${env.REPO}/commits/main`, await ownToken(env));
    return r.status === 200 && /^[0-9a-f]{40}$/.test(r.data?.sha || '') ? r.data.sha : null;
  } catch { return null; }
}

export async function command(env, who, body) {
  const say = msg => log(env, 'operator', `${who}: ${msg}`);
  switch (body.cmd) {
    case 'settings': {
      const s = body.settings || {};
      const out = {};
      if ('paused' in s) out.paused = s.paused ? '1' : '';
      if ('interval_min' in s) { const n = intOr(s.interval_min, 5, 1440); if (Number.isNaN(n)) return { error: 'interval: 5 to 1440 minutes' }; out.interval_min = n; }
      if ('target_run_minutes' in s) {
        if (s.target_run_minutes === '') out.target_run_minutes = '';
        else {
          const n = intOr(s.target_run_minutes, 0, MAX_TARGET_RUN_MIN);
          if (Number.isNaN(n)) return { error: `target run duration: 0 to ${MAX_TARGET_RUN_MIN} minutes (0 = manual fixed WUs), or empty` };
          out.target_run_minutes = n;
        }
      }
      if ('max_parts_per_run' in s) {
        if (s.max_parts_per_run === '') out.max_parts_per_run = '';
        else {
          const n = intOr(s.max_parts_per_run, 1, HARD_MAX_PARTS_PER_RUN);
          if (Number.isNaN(n)) return { error: `max parts per fork: 1 to ${HARD_MAX_PARTS_PER_RUN}, or empty (default ${DEFAULT_MAX_PARTS_PER_RUN})` };
          out.max_parts_per_run = n;
        }
      }
      if ('assignment_wus' in s && s.assignment_wus !== '') {
        const cid = 'campaign' in s ? s.campaign : (await getSettings(env)).campaign;
        let cap;
        try { cap = maxAssignmentWus(await getJson(campaignUrls(env, { campaign: cid || '' }).campaignUrl, env), HARD_MAX_PARTS_PER_RUN); }
        catch { return { error: 'cannot read the campaign to check the number of work units per assignment' }; }
        const n = intOr(s.assignment_wus, 1, cap);
        if (Number.isNaN(n)) return { error: `work units per assignment: 1 to ${cap} for this campaign (${HARD_MAX_PARTS_PER_RUN} divided by the size of a work unit), or empty` };
        out.assignment_wus = n;
      } else if ('assignment_wus' in s) out.assignment_wus = '';
      if ('deadline_hours' in s) {
        const n = s.deadline_hours === '' ? '' : intOr(s.deadline_hours, 1, MAX_DEADLINE_HOURS);
        if (Number.isNaN(n)) return { error: `deadline: 1 to ${MAX_DEADLINE_HOURS} hours, or empty` };
        out.deadline_hours = n;
      }
      if ('campaign' in s) {
        if (s.campaign !== '' && !CAMPAIGN_ID_RE.test(s.campaign)) return { error: 'bad campaign id' };
        if (s.campaign) {
          try { const c = await getJson(campaignUrls(env, { campaign: s.campaign }).campaignUrl, env); if (!c.runner) return { error: `campaign ${s.campaign} has no runner block` }; }
          catch { return { error: `campaign ${s.campaign} is not on vol/ledger` }; }
        }
        out.campaign = s.campaign;
      }
      if ('queue' in s) {
        const ids = String(s.queue).split(',').map(x => x.trim()).filter(Boolean);
        if (ids.length > 20 || !ids.every(x => CAMPAIGN_ID_RE.test(x))) return { error: 'queue: up to 20 campaign ids, comma separated' };
        for (const id of ids) {
          try { const c = await getJson(campaignUrls(env, { campaign: id }).campaignUrl, env); if (!c.runner) return { error: `campaign ${id} has no runner block` }; }
          catch { return { error: `campaign ${id} is not on vol/ledger` }; }
        }
        out.queue = ids.join(',');
      }
      for (const [k, v] of Object.entries(out)) await setSetting(env, k, v);
      await say(`settings ${JSON.stringify(out)}`);
      return { ok: true };
    }
    case 'schedule': {
      const r = await schedule(env, {});
      const why = !r.assigned && !r.error && r.reasons?.length ? r.reasons.join('; ') : '';
      await say(`ran the scheduler: ${r.assigned} assigned${r.error ? ', ' + r.error : why ? ' (' + why + ')' : ''}`);
      return why ? { ...r, detail: `0 assigned: ${why}` } : r;
    }
    case 'dispatch': {
      if (!REPO_RE.test(body.repo || '')) return { error: 'bad repository' };
      const wus = String(body.wus || '').split(',').map(x => x.trim()).filter(Boolean).map(Number);
      if (wus.some(w => !Number.isInteger(w) || w < 0)) return { error: 'work units: a list like 4,5,6' };
      const r = await schedule(env, { only: body.repo, wus });
      const why = !r.assigned && !r.error && r.reasons?.length ? r.reasons.join('; ') : '';
      await say(`dispatch to ${body.repo}${wus.length ? ' wus ' + wus.join(',') : ''}: ${r.assigned ? 'sent' : 'nothing sent'}${why ? ' (' + why + ')' : ''}`);
      if (!r.assigned && !r.error) r.error = why ? `nothing sent: ${why}` : 'nothing sent: the fork is not active, already has a live assignment, or none of those work units is open and free';
      return r;
    }
    case 'fork': {
      const f = await one(env, 'SELECT installation_id, repo, state FROM forks WHERE lower(repo) = lower(?)', String(body.repo || ''));
      if (!f) return { error: 'no such fork' };
      if (body.action === 'pause' || body.action === 'suspend') {
        await exec(env, 'UPDATE forks SET state = ?, suspended_reason = ?, updated = ? WHERE installation_id = ?',
          body.action === 'pause' ? 'paused' : 'suspended',
          body.action === 'pause' ? 'paused by admin' : 'by the operator',
          iso(now(env)), f.installation_id);
      } else if (body.action === 'resume') {
        await exec(env, "UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE installation_id = ?", iso(now(env)), f.installation_id);
      } else if (body.action === 'budget') {
        const n = intOr(body.budget, 0, 1000);
        if (Number.isNaN(n)) return { error: 'budget: 0 (unlimited) to 1000 runs a day' };
        await exec(env, 'UPDATE forks SET budget_runs_per_day = ? WHERE installation_id = ?', n, f.installation_id);
      } else if (body.action === 'check') {
        const c = await checkFork(env, f.installation_id, f.repo);
        if (!c.ok) return { ok: false, detail: c.why };
        const w = await gh(env, 'GET', `/repos/${f.repo}/actions/workflows/vol-run.yml`, await installationToken(env, f.installation_id));
        let minCommit = null;
        try { minCommit = (await getJson(campaignUrls(env, await getSettings(env)).campaignUrl, env)).runner?.min_commit; } catch { /* not checked */ }
        const full = await one(env, 'SELECT installation_id, repo, default_branch FROM forks WHERE installation_id = ?', f.installation_id);
        let cur = await forkCurrent(env, full, minCommit);
        let syncNote = '';
        if (cur === false) {
          const sr = await syncFork(env, full);
          if (sr.ok) {
            await exec(env, "UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE installation_id = ?", iso(now(env)), f.installation_id);
            await say(`${f.repo}: auto-synced with upstream`);
            cur = true;
            syncNote = '; auto-synced with upstream';
          } else {
            syncNote = sr.status === 403
              ? '; auto-sync denied (grant Contents+Workflows write on App)'
              : sr.status === 409
                ? '; auto-sync conflict (fork has own commits)'
                : `; auto-sync failed (status ${sr.status})`;
          }
        }
        const detail = (w.status === 200 ? `public fork of ${env.REPO}; vol-run.yml is ${w.data.state}` : `public fork, but vol-run.yml cannot be read (status ${w.status}): Actions may be off in the fork`)
          + (cur === false ? `; the fork is OLDER than min_commit${syncNote}: its owner must press "Sync fork"` : cur === 'own' ? '; the fork has COMMITS OF ITS OWN: its owner must discard them ("Sync fork", "Discard commits")' : cur === null ? '; could not compare with min_commit' : `${syncNote}; up to date with min_commit`);
        return { ok: w.status === 200 && w.data.state === 'active' && cur !== false, detail };
      } else return { error: 'unknown action' };
      await say(`${f.repo}: ${body.action}${body.action === 'budget' ? ' ' + body.budget : ''}`);
      return { ok: true };
    }
    case 'assignment': {
      if (!ID_RE.test(body.id || '')) return { error: 'bad assignment id' };
      const a = await one(env, 'SELECT id, campaign, repo, state, run_id, wus, claim_cursor FROM assignments WHERE id = ?', body.id);
      if (!a) return { error: 'no such assignment' };
      const f = await one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', a.repo);
      if (body.action === 'cancel') {
        if (!LIVE.includes(a.state)) return { error: `the assignment is ${a.state}` };
        if (a.run_id && f) { try { await gh(env, 'POST', `/repos/${a.repo}/actions/runs/${a.run_id}/cancel`, await installationToken(env, f.installation_id)); } catch { /* gone */ } }
        await finish(env, a.id, 'failed', { reason: 'cancelled by the operator' });
        await say(`cancelled assignment ${a.id.slice(0, 8)} of ${a.repo}`);
        return { ok: true };
      }
      if (body.action === 'recollect') {
        if (!a.run_id) return { error: 'the assignment has no run yet' };
        const r = await gh(env, 'POST', `/repos/${env.REPO}/actions/workflows/vol-collect.yml/dispatches`, await ownToken(env),
          { ref: 'main', inputs: collectInputs(a, a.run_id) });
        await say(`collect again: assignment ${a.id.slice(0, 8)} of ${a.repo}: status ${r.status}`);
        return r.status === 204 ? { ok: true } : { error: `GitHub answered ${r.status}` };
      }
      return { error: 'unknown action' };
    }
    case 'test-alert': {
      if (!env.ALERT_WEBHOOK) return { error: 'ALERT_WEBHOOK is not set (SETUP.md, step 6)' };
      const ok = await alert(env, 'test', `a test alert from ${who}`, true);
      return ok ? { ok: true, detail: 'sent; look in your channel' } : { error: 'the alert webhook did not accept it' };
    }
    case 'redeliver': {
      if (!/^\d{1,20}$/.test(String(body.id || ''))) return { error: 'bad delivery id' };
      const r = await gh(env, 'POST', `/app/hook/deliveries/${body.id}/attempts`, await appJwt(env));
      await say(`redelivered webhook ${body.id}: status ${r.status}`);
      return r.status === 202 ? { ok: true, detail: 'GitHub is sending it again' } : { error: `GitHub answered ${r.status}` };
    }
    case 'campaign': {
      const spec = body.spec;
      if (!spec || typeof spec !== 'object' || !['new', 'update'].includes(spec.action) || !CAMPAIGN_ID_RE.test(spec.id || '')) {
        return { error: 'spec: {action: "new" or "update", id, ...}' };
      }
      if (spec.min_commit === 'main' || spec.source_commit === 'main') {
        const sha = await mainSha(env);
        if (!sha) return { error: 'could not read the commit of main' };
        if (spec.min_commit === 'main') spec.min_commit = sha;
        if (spec.source_commit === 'main') spec.source_commit = sha;
      }
      if (spec.wu_size !== undefined && spec.assignment_wus !== undefined &&
          Number(spec.wu_size) * Number(spec.assignment_wus) > HARD_MAX_PARTS_PER_RUN) {
        return { error: `wu_size * assignment_wus must be <= ${HARD_MAX_PARTS_PER_RUN} (vol-run limit)` };
      }
      const text = JSON.stringify(spec);
      if (text.length > 3000) return { error: 'spec too long' };
      const r = await gh(env, 'POST', `/repos/${env.REPO}/actions/workflows/vol-campaign.yml/dispatches`, await ownToken(env), { ref: 'main', inputs: { spec: text } });
      if (r.status === 204) {
        await setSetting(env, 'pending_ci', JSON.stringify({ workflow: 'vol-campaign', campaign: spec.id, at: iso(now(env)) }));
      }
      await say(`campaign ${spec.action} ${spec.id}: ${text.slice(0, 200)} (status ${r.status})`);
      return r.status === 204
        ? { ok: true, detail: `vol-campaign started; the campaign file changes in about a minute. ${spec.min_commit ? 'min_commit = ' + spec.min_commit.slice(0, 12) : ''}` }
        : { error: `GitHub answered ${r.status}: ${String(r.data?.message || '').slice(0, 120)}` };
    }
    case 'start-search': {
      const id = String(body.id || '').trim();
      const N = Number(body.N);
      const P = body.P === undefined ? 0 : Number(body.P);
      const wu_size = body.wu_size === undefined ? 16 : Number(body.wu_size);
      const assignment_wus = body.assignment_wus === undefined ? 8 : Number(body.assignment_wus);
      const forceRebuild = Boolean(body.force_rebuild);
      if (!CAMPAIGN_ID_RE.test(id)) return { error: 'bad campaign id (letters, digits, hyphens; 1-40 chars)' };
      if (!Number.isInteger(N) || N < 4 || N > 60) return { error: 'N must be an integer between 4 and 60' };
      if (!Number.isInteger(P) || (P !== 0 && P !== 1)) return { error: 'P must be 0 or 1' };
      if (!Number.isInteger(wu_size) || wu_size < 1 || wu_size > 4096) return { error: 'wu_size must be 1..4096' };
      if (!Number.isInteger(assignment_wus) || assignment_wus < 1 || assignment_wus > HARD_MAX_PARTS_PER_RUN) return { error: `assignment_wus must be 1..${HARD_MAX_PARTS_PER_RUN}` };
      if (wu_size * assignment_wus > HARD_MAX_PARTS_PER_RUN) return { error: `wu_size * assignment_wus must be <= ${HARD_MAX_PARTS_PER_RUN} (vol-run limit)` };
      await setSetting(env, 'campaign', id);
      await setSetting(env, 'queue', '');   // "start this search" means this one, not the queue
      await setSetting(env, 'paused', '');
      let existing = null;
      if (!forceRebuild) {
        try {
          const tok = await ownToken(env);
          const cr = await gh(env, 'GET', `/repos/${env.REPO}/contents/research/exact/volunteer/campaigns/${encodeURIComponent(id)}/campaign.json?ref=vol/ledger`, tok);
          if (cr.status === 200 && cr.data?.content) {
            existing = JSON.parse(atob(String(cr.data.content).replace(/\s+/g, '')));
          }
        } catch { existing = null; }
      }
      const pinPrefix = `https://github.com/${env.REPO}/releases/download/`;
      const ready = existing && existing.open === true && existing.runner && existing.runner.min_commit &&
        existing.runner.check42 && typeof existing.runner.check42.url === 'string' &&
        existing.runner.check42.url.startsWith(pinPrefix);
      if (ready) {
        const sr = await schedule(env);
        const why = !sr.assigned && sr.reasons?.length ? sr.reasons.join('; ') : '';
        await say(`start-search ${id} (fast path, already pinned): assigned ${sr.assigned || 0}${why ? ' (' + why + ')' : ''}`);
        return {
          ok: true, fast: true, assigned: sr.assigned || 0,
          ...(why ? { reasons: sr.reasons } : {}),
          detail: `Started ${id} and scheduled across ready forks (${sr.assigned || 0} assigned${why ? ': ' + why : ''}).`,
        };
      }
      const create_spec = JSON.stringify({ id, N, P, wu_size, assignment_wus, mode: body.mode === 'wu' ? 'wu' : 'range' });
      const r = await gh(env, 'POST', `/repos/${env.REPO}/actions/workflows/vol-build.yml/dispatches`, await ownToken(env),
        { ref: 'main', inputs: { source_commit: '', pin_campaigns: '', create_spec } });
      if (r.status === 204) {
        await setSetting(env, 'pending_ci', JSON.stringify({ workflow: 'vol-build', campaign: id, at: iso(now(env)) }));
      }
      await say(`start-search ${id} (vol-build dispatched, status ${r.status}): ${create_spec}`);
      return r.status === 204
        ? { ok: true, fast: false, detail: `Preparing ${id} (building/pinning check42 via vol-build); forks will start automatically once ready.` }
        : { error: `GitHub answered ${r.status}: ${String(r.data?.message || '').slice(0, 120)}` };
    }
    case 'cancel-all': {
      await setSetting(env, 'paused', '1');
      const live = await rows(env, `SELECT id, repo, run_id, state FROM assignments WHERE state IN (${LIVE_SQL})`);
      let cancelled = 0;
      for (const a of live) {
        if (a.run_id && fetchesLeft(env) < 2) break;      // the others stay live, so that a second press cancels them
        if (a.run_id) {
          try {
            const f = await one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', a.repo);
            if (f) await gh(env, 'POST', `/repos/${a.repo}/actions/runs/${a.run_id}/cancel`, await installationToken(env, f.installation_id));
          } catch { /* dead/deleted fork must not block cancelling the rest */ }
        }
        await finish(env, a.id, 'failed', { reason: 'cancelled by operator (cancel all)' });
        cancelled++;
      }
      const rest = live.length - cancelled;
      await say(`cancel-all: paused scheduler and cancelled ${cancelled} active assignment(s)${rest ? `, ${rest} left` : ''}`);
      return { ok: true, cancelled, detail: `Paused scheduler and cancelled ${cancelled} active assignment(s).${rest ? ` ${rest} are left: press the button again.` : ''}` };
    }
    case 'dryrun': {
      if (!REPO_RE.test(body.repo || '')) return { error: 'bad repository' };
      const campaign = CAMPAIGN_ID_RE.test(body.campaign || '') ? body.campaign : DRYRUN_CAMPAIGN;
      const r = await schedule(env, { only: body.repo, dry: true, campaign, wus: [0] });
      await say(`dry run to ${body.repo} (campaign ${campaign}): ${r.assigned ? 'sent' : 'nothing sent'}${r.error ? ', ' + r.error : ''}`);
      if (!r.assigned && !r.error) r.error = 'nothing sent: the fork is not active, already has a live assignment, or the dry run is still running';
      return r;
    }
    default: return { error: 'unknown command' };
  }
}
