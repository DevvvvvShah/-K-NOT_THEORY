// The HTML of the /admin page (admin.mjs serves it).  Plain DOM; data is only ever set with textContent.
export const PAGE = `<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>PanDMONium control</title>
<style>
:root{--bg:#f7f7f5;--fg:#1d1d1b;--mute:#66665f;--line:#d9d9d2;--card:#fff;--ok:#1f7a3a;--bad:#b3261e;--warn:#8a6100;--acc:#2f4fb3}
@media (prefers-color-scheme:dark){:root{--bg:#141413;--fg:#ecece6;--mute:#a3a39a;--line:#34342f;--card:#1d1d1b;--ok:#5cc27a;--bad:#ff8a80;--warn:#e0b44a;--acc:#8fa8ff}}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--fg);font:14px/1.45 system-ui,sans-serif}
main{max-width:1100px;margin:0 auto;padding:16px}h1{font-size:20px;margin:4px 0 2px}h2{font-size:16px;margin:0 0 10px}
.sub{color:var(--mute);margin:0 0 16px}section{background:var(--card);border:1px solid var(--line);border-radius:8px;padding:14px;margin:0 0 14px}
table{width:100%;border-collapse:collapse}td,th{text-align:left;padding:6px 8px;border-top:1px solid var(--line);vertical-align:top}th{color:var(--mute);font-weight:600;border-top:0}
.wrap{overflow-x:auto}.ok{color:var(--ok);font-weight:700}.bad{color:var(--bad);font-weight:700}.warn{color:var(--warn);font-weight:700}
.fix{color:var(--mute);font-size:13px}.row{display:flex;flex-wrap:wrap;gap:10px;align-items:end}
label{display:flex;flex-direction:column;gap:3px;font-size:13px;color:var(--mute)}input,select{font:inherit;padding:5px 7px;border:1px solid var(--line);border-radius:5px;background:var(--bg);color:var(--fg)}
button{font:inherit;padding:5px 10px;border:1px solid var(--line);border-radius:5px;background:var(--bg);color:var(--fg);cursor:pointer}
button.main{background:var(--acc);color:#fff;border-color:var(--acc)}button:disabled{opacity:.5}
#msg{min-height:20px;margin:8px 0 0}.mono{font-family:ui-monospace,monospace;font-size:12px}.sum{font-size:15px;margin:0 0 8px}
</style></head><body><main>
<h1>PanDMONium control</h1><p class="sub">Logged in as <span id="who"></span>. The page refreshes every 5 minutes (while visible).</p>

<section><h2>Setup check</h2><p class="sum" id="sum">Checking…</p>
<div class="wrap"><table><thead><tr><th>Step</th><th>Check</th><th></th><th>What was found / what to do</th></tr></thead><tbody id="checks"></tbody></table></div>
<div class="row" style="margin-top:8px"><button id="recheck">Check again</button></div></section>

<section><h2>Campaign</h2><p class="sum" id="pace">…</p></section>

<section><h2>Scheduler</h2>
<div class="row">
<label>Campaign<select id="campaign"></select></label>
<label>Every (minutes)<input id="interval_min" type="number" min="5" max="1440" style="width:90px"></label>
<label>Work units per assignment<input id="assignment_wus" type="number" min="1" max="64" placeholder="campaign" style="width:110px"></label>
<label>Deadline (hours)<input id="deadline_hours" type="number" min="1" max="24" placeholder="campaign" style="width:100px"></label>
<label>Paused<select id="paused"><option value="">no</option><option value="1">yes</option></select></label>
<button class="main" id="save">Save</button><button id="runnow">Run the scheduler now</button>
</div><p class="fix" id="schedinfo"></p></section>

<section><h2>Send work to one fork</h2>
<div class="row"><label>Fork<select id="dfork"></select></label><label>Work units (optional, e.g. 4,5,6)<input id="dwus" style="width:180px"></label>
<button class="main" id="dispatch">Dispatch</button><button id="dryrun">Dry run</button></div>
<p class="fix">Dry run: work unit 0 of the small test campaign DRYRUN-N24 (one part, about a minute of compute) goes to the
chosen fork. It tries the whole chain: dispatch, build or download of check42, the run, the attestation, the collect and the
ledger. Make the test campaign once with the button below.</p></section>

<section><h2>Campaign files</h2>
<p class="fix">These start the vol-campaign workflow in our repository, which changes campaign.json on vol/ledger and writes
status.json. The change shows here within a minute or two.</p>
<div class="row"><b>Current campaign</b>
<button id="min2main">Move min_commit to main</button>
<label>check42 URL<input id="pinurl" style="width:300px" placeholder="from the vol-build summary"></label>
<label>sha256<input id="pinsha" style="width:200px"></label><button id="pin">Pin check42</button>
<button id="closecamp">Close</button><button id="opencamp">Open</button></div>
<div class="row" style="margin-top:8px"><b>New campaign</b>
<label>Id<input id="nid" style="width:110px" placeholder="N38"></label>
<label>N<input id="nN" type="number" min="4" max="60" style="width:70px"></label>
<label>Plane test<select id="nP"><option value="0">P = 0</option><option value="1">P = 1 (prime targets only)</option></select></label>
<label>Parts per work unit<input id="nwu" type="number" min="1" max="4096" value="8" style="width:80px"></label>
<label>Work units per assignment<input id="nawu" type="number" min="1" max="64" value="8" style="width:80px"></label>
<button class="main" id="newcamp">Make it (built from main)</button>
<button id="newdry">Make the dry-run campaign</button></div></section>

<section><h2>Forks</h2><div class="wrap"><table><thead><tr><th>Fork</th><th>State</th><th>Runs today / budget</th><th>Last 7 days</th><th></th></tr></thead><tbody id="forks"></tbody></table></div></section>
<section><h2>Assignments</h2><div class="wrap"><table><thead><tr><th>Id</th><th>Fork</th><th>Work units</th><th>State</th><th>Created</th><th></th></tr></thead><tbody id="asg"></tbody></table></div></section>
<section><h2>Log</h2><div class="row" style="margin-bottom:8px"><button id="testalert">Send a test alert</button><span class="fix" id="alertinfo"></span></div>
<div class="wrap"><table><tbody id="events"></tbody></table></div></section>
<section><h2>Webhook deliveries</h2><p class="fix">What GitHub sent the Worker, newest first. A delivery that failed (for example while the Worker was being set up) can be sent again.</p>
<div class="row" style="margin-bottom:8px"><button id="loaddel">Load</button><label style="flex-direction:row;align-items:center;gap:6px"><input type="checkbox" id="onlybad"> only failed</label></div>
<div class="wrap"><table><tbody id="deliveries"></tbody></table></div></section>
<p id="msg"></p>
</main><script>
const $ = id => document.getElementById(id);
const el = (tag, text, cls) => { const e = document.createElement(tag); if (text !== undefined) e.textContent = text; if (cls) e.className = cls; return e; };
async function api(path, body) {
  const r = await fetch('/admin/api/' + path, body ? { method: 'POST', headers: { 'Content-Type': 'application/json', 'X-Admin': '1' }, body: JSON.stringify(body) }
                                               : { headers: { 'X-Admin': '1' } });
  if (!r.ok && r.status !== 200) throw new Error('HTTP ' + r.status);
  return r.json();
}
function say(t, bad) { const m = $('msg'); m.textContent = t; m.className = bad ? 'bad' : 'ok'; }
async function cmd(body, okText) {
  try { const r = await api('command', body); if (r.error) say(r.error, true); else say(r.detail || okText || 'done', r.ok === false); }
  catch (e) { say(String(e), true); }
  refresh();
}
let savedCampaign = '';   // the campaign the scheduler uses (settings), or the one in the campaign URL
const curCampaign = () => $('campaign').value || savedCampaign;
function campaignCmd(spec, text) {
  if (!spec.id) { say('No campaign is selected in the Scheduler section.', true); return; }
  cmd({ cmd: 'campaign', spec }, text);
}
function button(text, f) { const b = el('button', text); b.onclick = f; return b; }

async function checks() {
  $('sum').textContent = 'Checking…';
  try {
    const { checks } = await api('check');
    const tb = $('checks'); tb.replaceChildren();
    for (const c of checks) {
      const tr = el('tr');
      tr.append(el('td', String(c.step)), el('td', c.name), el('td', c.ok === true ? '✓' : c.ok === false ? '✗' : '?', c.ok === true ? 'ok' : c.ok === false ? 'bad' : 'warn'));
      const td = el('td'); td.append(el('div', c.detail)); if (c.fix) td.append(el('div', c.fix, 'fix')); tr.append(td); tb.append(tr);
    }
    const bad = checks.filter(c => c.ok === false).length, unk = checks.filter(c => c.ok === null).length;
    $('sum').textContent = bad ? bad + ' check(s) failed. Fix them top to bottom.' : unk ? 'All checks that can run passed; ' + unk + ' cannot be checked from here (see ?).' : 'Everything is set up.';
    $('sum').className = 'sum ' + (bad ? 'bad' : 'ok');
  } catch (e) { $('sum').textContent = 'The check failed: ' + e; $('sum').className = 'sum bad'; }
}
let loadedSettings = false;
async function campaigns(current) {
  const sel = $('campaign'); sel.replaceChildren(el('option', '(the default in wrangler.toml)'));
  sel.firstChild.value = '';
  try {
    const r = await api('campaigns');
    for (const c of r.campaigns || []) {
      const o = el('option', c.error ? c.id + ' (unreadable)' : c.id + ': N=' + c.N + ', P=' + c.P + ', M=' + c.M + (c.runner ? '' : ' (no runner block)'));
      o.value = c.id; o.disabled = !!c.error || !c.runner; sel.append(o);
    }
  } catch { /* the list needs the App; the default stays */ }
  sel.value = current || '';
}
async function refresh() {
  let s;
  try { s = await api('state'); } catch (e) { say('Cannot read the state: ' + e, true); return; }
  $('who').textContent = s.who;
  const st = s.settings;
  savedCampaign = st.campaign || (s.urls.campaignUrl.split('/campaigns/')[1] || '').split('/')[0];
  if (!loadedSettings) {
    loadedSettings = true;
    $('interval_min').value = st.interval_min || 5; $('assignment_wus').value = st.assignment_wus || '';
    $('deadline_hours').value = st.deadline_hours || ''; $('paused').value = st.paused || '';
    campaigns(st.campaign);
  }
  const p = s.pace;
  $('pace').textContent = !p ? 'The campaign status cannot be read.' :
    p.accepted + ' of ' + p.n_wus + ' work units accepted, ' + p.open + ' open. ' +
    (p.wus_per_day ? p.wus_per_day + ' accepted in the last 24 hours; at that pace it ends in about ' + (p.eta_hours < 48 ? p.eta_hours + ' hours.' : Math.round(p.eta_hours / 24) + ' days.') : 'Nothing accepted in the last 24 hours, so no estimate yet.');
  $('alertinfo').textContent = s.alerts ? 'Alerts go to the ALERT_WEBHOOK channel.' : 'No ALERT_WEBHOOK set: alerts are off.';
  $('schedinfo').textContent = 'Last pass: ' + (st.last_pass || 'none') + '. Last webhook: ' + (st.last_webhook || 'none') + '. Campaign file: ' + s.urls.campaignUrl;
  const fsel = $('dfork'), keep = fsel.value; fsel.replaceChildren();
  const fb = $('forks'); fb.replaceChildren();
  for (const f of s.forks) {
    const o = el('option', f.repo); o.value = f.repo; fsel.append(o);
    const tr = el('tr');
    tr.append(el('td', f.repo), el('td', f.state + (f.suspended_reason ? ': ' + f.suspended_reason : ''), f.state === 'active' ? 'ok' : 'warn'),
              el('td', f.runs_today + ' / ' + f.budget_runs_per_day),
              el('td', f.done7 + ' done, ' + f.failed7 + ' failed, ' + f.expired7 + ' expired' + (f.minutes7 ? ', ' + Math.round(f.minutes7) + ' min a run' : ''),
                 f.failed7 + f.expired7 > f.done7 ? 'warn' : ''));
    const td = el('td');
    td.append(button('Check', () => cmd({ cmd: 'fork', repo: f.repo, action: 'check' })));
    if (f.state === 'active') td.append(' ', button('Pause', () => cmd({ cmd: 'fork', repo: f.repo, action: 'pause' })));
    else td.append(' ', button('Resume', () => cmd({ cmd: 'fork', repo: f.repo, action: 'resume' })));
    if (f.state !== 'suspended') td.append(' ', button('Suspend', () => confirm('Suspend ' + f.repo + '? It gets no work until resumed.') && cmd({ cmd: 'fork', repo: f.repo, action: 'suspend' })));
    td.append(' ', button('Budget', () => { const n = prompt('Runs a day for ' + f.repo, f.budget_runs_per_day); if (n !== null) cmd({ cmd: 'fork', repo: f.repo, action: 'budget', budget: Number(n) }); }));
    tr.append(td); fb.append(tr);
  }
  if (!s.forks.length) fb.append(el('tr')).append(el('td', 'No fork yet.'));
  if (keep) fsel.value = keep;
  const ab = $('asg'); ab.replaceChildren();
  for (const a of s.assignments) {
    const tr = el('tr');
    let why = ''; try { why = a.outcome ? (JSON.parse(a.outcome).reason || '') : ''; } catch {}
    tr.append(el('td', a.id.slice(0, 8), 'mono'), el('td', a.repo), el('td', JSON.parse(a.wus).join(',')), el('td', a.state + (why ? ': ' + why : '')), el('td', a.created));
    const td = el('td');
    if (['dispatched', 'running', 'collecting'].includes(a.state)) td.append(button('Cancel', () => confirm('Cancel this assignment? Its run is cancelled and its work units return.') && cmd({ cmd: 'assignment', id: a.id, action: 'cancel' })));
    if (a.run_id) td.append(' ', button('Collect again', () => cmd({ cmd: 'assignment', id: a.id, action: 'recollect' }, 'vol-collect started')));
    tr.append(td); ab.append(tr);
  }
  const eb = $('events'); eb.replaceChildren();
  for (const e of s.events) { const tr = el('tr'); tr.append(el('td', e.t, 'mono'), el('td', e.kind), el('td', e.detail)); eb.append(tr); }
}
$('recheck').onclick = checks;
$('testalert').onclick = () => cmd({ cmd: 'test-alert' }, 'sent');
async function deliveries() {
  const tb = $('deliveries'); tb.replaceChildren();
  try {
    const r = await api('deliveries');
    if (r.error) { say(r.error, true); return; }
    for (const d of r.deliveries) {
      const good = d.code >= 200 && d.code < 300;
      if ($('onlybad').checked && good) continue;
      const tr = el('tr');
      tr.append(el('td', d.at, 'mono'), el('td', d.event + (d.action ? '.' + d.action : '') + (d.redelivery ? ' (again)' : '')), el('td', 'HTTP ' + d.code, good ? 'ok' : 'bad'));
      const td = el('td'); if (!good) td.append(button('Send again', () => cmd({ cmd: 'redeliver', id: d.id }).then(deliveries)));
      tr.append(td); tb.append(tr);
    }
    if (!tb.children.length) tb.append(el('tr')).append(el('td', 'Nothing to show.'));
  } catch (e) { say(String(e), true); }
}
$('loaddel').onclick = deliveries; $('onlybad').onchange = deliveries;
$('save').onclick = () => cmd({ cmd: 'settings', settings: { campaign: $('campaign').value, interval_min: Number($('interval_min').value),
  assignment_wus: $('assignment_wus').value === '' ? '' : Number($('assignment_wus').value),
  deadline_hours: $('deadline_hours').value === '' ? '' : Number($('deadline_hours').value), paused: $('paused').value === '1' } }, 'saved');
$('runnow').onclick = () => cmd({ cmd: 'schedule' }, 'scheduler ran');
$('dispatch').onclick = () => cmd({ cmd: 'dispatch', repo: $('dfork').value, wus: $('dwus').value }, 'dispatched');
$('dryrun').onclick = () => cmd({ cmd: 'dryrun', repo: $('dfork').value }, 'dry run sent');
$('min2main').onclick = () => campaignCmd({ action: 'update', id: curCampaign(), min_commit: 'main' });
$('pin').onclick = () => campaignCmd({ action: 'update', id: curCampaign(), check42_url: $('pinurl').value.trim(), check42_sha256: $('pinsha').value.trim() });
$('closecamp').onclick = () => campaignCmd({ action: 'update', id: curCampaign(), open: 'no' });
$('opencamp').onclick = () => campaignCmd({ action: 'update', id: curCampaign(), open: 'yes' });
$('newcamp').onclick = () => campaignCmd({ action: 'new', id: $('nid').value.trim(), N: Number($('nN').value), P: Number($('nP').value),
  wu_size: Number($('nwu').value), assignment_wus: Number($('nawu').value), source_commit: 'main', min_commit: 'main' });
$('newdry').onclick = () => campaignCmd({ action: 'new', id: 'DRYRUN-N24', N: 24, P: 0, wu_size: 1, assignment_wus: 1, source_commit: 'main', min_commit: 'main' });
checks(); refresh(); setInterval(() => { if (!document.hidden) refresh(); }, 300000);
</script></body></html>`;
