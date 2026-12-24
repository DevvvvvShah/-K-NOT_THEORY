// The HTML of the /admin page (admin.mjs serves it). Plain DOM; data is only ever set with textContent.
export const PAGE = `<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>PanDMONium control</title>
<style>
:root{
  --bg:#f4f5f7;--fg:#18191b;--mute:#5f6368;--line:#dfe2e6;--card:#fff;--sub:#f8f9fa;
  --ok:#157347;--ok-bg:#e7f5ee;--bad:#b42318;--bad-bg:#fef3f2;--warn:#9a6700;--warn-bg:#fff8e6;
  --acc:#2563eb;--acc-fg:#fff;--acc-bg:#eff6ff;--shadow:0 1px 2px rgba(0,0,0,.05)
}
@media (prefers-color-scheme:dark){:root{
  --bg:#0f1115;--fg:#e8eaed;--mute:#9aa0a6;--line:#262a33;--card:#161920;--sub:#1c2029;
  --ok:#4ade80;--ok-bg:rgba(74,222,128,.12);--bad:#f87171;--bad-bg:rgba(248,113,113,.12);--warn:#fbbf24;--warn-bg:rgba(251,191,36,.12);
  --acc:#60a5fa;--acc-fg:#0b1020;--acc-bg:rgba(96,165,250,.14);--shadow:0 1px 3px rgba(0,0,0,.35)
}}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--fg);font:14px/1.45 system-ui,-apple-system,Segoe UI,Roboto,sans-serif}
a{color:var(--acc);text-decoration:none}a:hover{text-decoration:underline}

/* Sticky top header */
.topbar{position:sticky;top:0;z-index:30;background:var(--card);border-bottom:1px solid var(--line);box-shadow:var(--shadow)}
.topbar-in{max-width:1280px;margin:0 auto;padding:10px 16px;display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:10px}
.brand{display:flex;align-items:center;gap:10px}
.brand h1{font-size:17px;margin:0;letter-spacing:-.01em}
.top-actions{display:flex;flex-wrap:wrap;align-items:center;gap:8px}
.dot{width:8px;height:8px;border-radius:50%;background:var(--mute);display:inline-block;flex-shrink:0}
.dot.live{background:var(--ok);box-shadow:0 0 0 0 rgba(74,222,128,.6);animation:pulse 2s infinite}
@keyframes pulse{0%{box-shadow:0 0 0 0 rgba(74,222,128,.55)}70%{box-shadow:0 0 0 6px rgba(74,222,128,0)}100%{box-shadow:0 0 0 0 rgba(74,222,128,0)}}
.pill{display:inline-flex;align-items:center;gap:6px;padding:2px 8px;border-radius:999px;font-size:12px;font-weight:600;border:1px solid transparent;white-space:nowrap}
.pill.ok{background:var(--ok-bg);color:var(--ok)}
.pill.bad{background:var(--bad-bg);color:var(--bad)}
.pill.warn{background:var(--warn-bg);color:var(--warn)}
.pill.acc{background:var(--acc-bg);color:var(--acc)}
.pill.mute{background:var(--sub);color:var(--mute);border-color:var(--line)}

/* Layout */
main{max-width:1280px;margin:0 auto;padding:16px;display:flex;flex-direction:column;gap:14px}
.kpis{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:12px}
.grid2{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:14px;align-items:start}
.col{display:flex;flex-direction:column;gap:14px;min-width:0}
@media (max-width:960px){.kpis{grid-template-columns:repeat(2,minmax(0,1fr))}.grid2{grid-template-columns:1fr}}
@media (max-width:520px){.kpis{grid-template-columns:1fr}}

/* Cards & hero */
.card,section{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:14px 16px;box-shadow:var(--shadow);min-width:0}
.hero{border-color:var(--acc);padding:18px 20px}
.hero-top{display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:12px;margin-bottom:12px}
.hero h2{font-size:18px;margin:0}
.presets{display:flex;flex-wrap:wrap;gap:7px;margin-bottom:14px}
.preset{padding:5px 11px;border-radius:999px;font-size:12px;font-weight:600;border:1px solid var(--line);background:var(--sub);color:var(--fg);cursor:pointer}
.preset:hover{border-color:var(--acc)}
.preset.active{background:var(--acc-bg);border-color:var(--acc);color:var(--acc)}
.hero-controls{display:flex;flex-wrap:wrap;gap:12px;align-items:end}
.hero-n{width:92px}
button.cta{padding:9px 18px;font-size:15px;font-weight:700;background:var(--acc);color:var(--acc-fg);border-color:var(--acc);border-radius:8px}
button.cta:hover{filter:brightness(1.06)}
button.pause-btn{padding:9px 15px;font-size:14px;font-weight:600;border-radius:8px}
h2{font-size:14px;font-weight:700;margin:0 0 10px;letter-spacing:.01em;display:flex;align-items:center;justify-content:space-between;gap:8px}
.kpi-label{font-size:12px;font-weight:600;color:var(--mute);text-transform:uppercase;letter-spacing:.04em;margin-bottom:6px;display:flex;align-items:center;justify-content:space-between;gap:6px}
.kpi-val{font-size:22px;font-weight:700;line-height:1.2;margin-bottom:4px}
.kpi-sub{font-size:12px;color:var(--mute)}
.bar{height:7px;background:var(--sub);border:1px solid var(--line);border-radius:999px;overflow:hidden;margin:8px 0 6px}
.bar>span{display:block;height:100%;background:var(--ok);width:0%;transition:width .35s ease}

/* Details / collapsible */
details.panel{background:var(--card);border:1px solid var(--line);border-radius:10px;box-shadow:var(--shadow);overflow:hidden}
details.panel>summary{list-style:none;cursor:pointer;padding:12px 16px;display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:10px;font-weight:600;user-select:none}
details.panel>summary::-webkit-details-marker{display:none}
details.panel>summary:hover{background:var(--sub)}
.panel-body{padding:12px 16px 14px;border-top:1px solid var(--line)}
details.subdet{margin-top:12px;border:1px solid var(--line);border-radius:8px;background:var(--sub)}
details.subdet>summary{list-style:none;cursor:pointer;padding:9px 12px;font-weight:600;font-size:13px;display:flex;align-items:center;justify-content:space-between;user-select:none}
details.subdet>summary::-webkit-details-marker{display:none}
details.subdet>summary::after{content:'+';color:var(--mute);font-size:16px;line-height:1}
details.subdet[open]>summary::after{content:'−'}
details.subdet .subbody{padding:0 12px 12px;border-top:1px solid var(--line)}

/* Forms & buttons */
.row{display:flex;flex-wrap:wrap;gap:10px;align-items:end}
.stack{display:flex;flex-direction:column;gap:10px}
.fields{display:grid;grid-template-columns:repeat(auto-fit,minmax(120px,1fr));gap:10px}
label{display:flex;flex-direction:column;gap:4px;font-size:12px;font-weight:500;color:var(--mute);min-width:0}
input,select{font:inherit;padding:6px 9px;border:1px solid var(--line);border-radius:6px;background:var(--bg);color:var(--fg);width:100%;min-width:0}
input:focus,select:focus{outline:2px solid var(--acc);outline-offset:-1px}
button,.btnlink{font:inherit;font-size:13px;font-weight:500;padding:6px 11px;border:1px solid var(--line);border-radius:6px;background:var(--bg);color:var(--fg);cursor:pointer;white-space:nowrap;display:inline-flex;align-items:center;gap:6px;text-decoration:none}
button:hover,.btnlink:hover{background:var(--sub);text-decoration:none}
button.main{background:var(--acc);color:var(--acc-fg);border-color:var(--acc)}
button.main:hover{filter:brightness(1.06)}
button.danger{border-color:var(--bad);color:var(--bad);background:transparent}
button.danger:hover{background:var(--bad-bg)}
.banner{margin:0 0 12px;padding:9px 12px;border-radius:8px;border:1px solid var(--line);background:var(--sub);display:none;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:10px;font-size:13px}
.banner.show{display:flex}
.banner.bad{border-color:var(--bad);background:var(--bad-bg);color:var(--bad)}
.banner.ok{border-color:var(--ok);background:var(--ok-bg);color:var(--ok)}
.banner-actions{display:flex;flex-wrap:wrap;gap:8px;align-items:center}
.reason-line{font-size:11px;color:var(--mute);margin-top:3px;max-width:280px;line-height:1.3}
button.sm{padding:3px 8px;font-size:12px}
button.active-toggle{border-color:var(--ok);background:var(--ok-bg);color:var(--ok)}
button:disabled{opacity:.5;cursor:not-allowed}
.sep{height:1px;background:var(--line);margin:12px 0}
.fix{color:var(--mute);font-size:12px;margin:6px 0 0}
.mono{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:12px}
.ok{color:var(--ok);font-weight:600}.bad{color:var(--bad);font-weight:600}.warn{color:var(--warn);font-weight:600}
.mute{color:var(--mute)}
.subhead{font-size:12px;font-weight:600;color:var(--mute);text-transform:uppercase;letter-spacing:.04em;margin:10px 0 6px}

/* Tables */
.wrap{overflow-x:auto}
.scroll-tbl{max-height:360px;overflow:auto;border:1px solid var(--line);border-radius:7px}
table{width:100%;border-collapse:collapse;font-size:13px}
td,th{text-align:left;padding:7px 9px;border-top:1px solid var(--line);vertical-align:middle}
th{color:var(--mute);font-weight:600;font-size:12px;border-top:0;background:var(--sub);position:sticky;top:0;z-index:1;white-space:nowrap}
tbody tr:hover{background:var(--sub)}
.btns{display:flex;flex-wrap:wrap;gap:5px}

/* Background CI cards */
.ci-active{display:flex;flex-direction:column;gap:8px}
.ci-card{display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:10px;padding:10px 12px;border-radius:8px;border:1px solid var(--acc);background:var(--acc-bg)}
.ci-card.queued{border-color:var(--warn);background:var(--warn-bg)}
.ci-main{display:flex;flex-wrap:wrap;align-items:center;gap:8px;min-width:0}
.ci-step{font-size:12px;color:var(--fg);font-family:ui-monospace,SFMono-Regular,Menlo,monospace}
.ci-recent{display:flex;flex-wrap:wrap;gap:6px;margin-top:8px}
.ci-chip{display:inline-flex;align-items:center;gap:5px;padding:3px 8px;border-radius:999px;font-size:12px;border:1px solid var(--line);background:var(--sub);color:var(--fg);text-decoration:none}
.ci-chip:hover{border-color:var(--acc);text-decoration:none}
.dot.acc{background:var(--acc);animation:pulse-acc 1.6s infinite}
@keyframes pulse-acc{0%{box-shadow:0 0 0 0 rgba(96,165,250,.55)}70%{box-shadow:0 0 0 6px rgba(96,165,250,0)}100%{box-shadow:0 0 0 0 rgba(96,165,250,0)}}

/* Toast notification */
#toast{position:fixed;right:18px;bottom:18px;max-width:min(460px,calc(100vw - 36px));padding:10px 12px;border-radius:9px;background:var(--card);border:1px solid var(--line);box-shadow:0 10px 28px rgba(0,0,0,.35);z-index:60;display:none;align-items:flex-start;gap:10px}
#toast.show{display:flex}
#toast.ok{border-color:var(--ok)}
#toast.bad{border-color:var(--bad)}
#toast.busy{border-color:var(--acc)}
#toast-msg{font-size:13px;font-weight:500;line-height:1.4;word-break:break-word;padding-top:1px}
#toast.busy #toast-msg{color:var(--acc)}
#toast.bad #toast-msg{color:var(--bad)}
#toast-close{border:0;background:transparent;color:var(--mute);padding:0 4px;font-size:18px;line-height:1;cursor:pointer}
#toast-close:hover{color:var(--fg);background:transparent}
</style></head><body>

<header class="topbar">
  <div class="topbar-in">
    <div class="brand">
      <h1>PanDMONium</h1>
      <span class="pill mute" id="who">…</span>
    </div>
    <div class="top-actions">
      <button id="autotog" class="sm active-toggle" title="Toggle 30-second auto-refresh while tab is visible">
        <span class="dot live" id="livedot"></span><span id="autotxt">Auto-refresh (30s)</span>
      </button>
      <span class="mute" style="font-size:12px" id="lastupd">—</span>
      <button id="refreshbtn" class="sm">Refresh</button>
      <a class="btnlink sm" href="/admin/logout">Sign out</a>
    </div>
  </div>
</header>

<main>
  <!-- 4-card KPI strip -->
  <div class="kpis">
    <div class="card">
      <div class="kpi-label"><span>Campaign progress</span><span class="mono" id="kpi-camp">—</span></div>
      <div class="kpi-val" id="kpi-prog">—</div>
      <div class="bar"><span id="kpi-bar"></span></div>
      <div id="cov-strip-wrap" style="display:none;margin:6px 0 4px">
        <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:3px;font-size:11px">
          <span class="mute">Coverage [0, T)</span>
          <span class="pill warn" id="cov-intervals-badge">Open intervals: 0</span>
        </div>
        <svg id="cov-strip" viewBox="0 0 100 10" preserveAspectRatio="none" style="width:100%;height:12px;border-radius:3px;border:1px solid var(--line);display:block;background:var(--sub)"></svg>
      </div>
      <div class="kpi-sub" id="kpi-pace">Loading…</div>
    </div>
    <div class="card">
      <div class="kpi-label"><span>Scheduler</span><span id="kpi-sched-pill" class="pill mute">—</span></div>
      <div class="kpi-val" id="kpi-interval">—</div>
      <div class="kpi-sub" id="kpi-lastpass">Last pass: —</div>
    </div>
    <div class="card">
      <div class="kpi-label"><span>Fork health</span></div>
      <div class="kpi-val" id="kpi-forks">—</div>
      <div class="kpi-sub" id="kpi-forks-sub">healthy / total</div>
    </div>
    <div class="card">
      <div class="kpi-label"><span>Live assignments</span></div>
      <div class="kpi-val" id="kpi-live">—</div>
      <div class="kpi-sub">in-flight across forks</div>
    </div>
  </div>

  <!-- Collapsible Setup Check -->
  <details class="panel" id="setup-details">
    <summary>
      <span style="display:flex;align-items:center;gap:8px">
        <span>Setup check</span>
        <span class="pill mute" id="sum-pill">Checking…</span>
      </span>
      <button id="recheck" class="sm" type="button">Check again</button>
    </summary>
    <div class="panel-body">
      <div class="wrap">
        <table><thead><tr><th>Step</th><th>Check</th><th></th><th>What was found / what to do</th></tr></thead><tbody id="checks"></tbody></table>
      </div>
    </div>
  </details>

  <!-- 1-click Start a Search Hero Card -->
  <section class="hero">
    <div class="hero-top">
      <div>
        <h2>Start a Search</h2>
        <div class="fix" style="margin:2px 0 0">Pick N and click Start — automatically builds/reuses <span class="mono">check42</span>, pins the campaign on <span class="mono">vol/ledger</span>, and distributes work across healthy forks.</div>
      </div>
      <button id="hero-pause" class="pause-btn" type="button" title="Stops new assignments; running jobs finish & collect normally.">Pause scheduler</button>
    </div>
    <div class="fix" id="hero-status" style="margin:0 0 12px;padding:7px 10px;border-radius:6px;background:var(--sub);border:1px solid var(--line);color:var(--fg)">Loading status…</div>
    <div id="hero-alert" class="banner"></div>
    <div class="presets" id="presets">
      <button class="preset" type="button" data-id="DRYRUN-N24" data-n="24" data-p="0" data-wu="1" data-awu="1">DRYRUN (N=24)</button>
      <button class="preset active" type="button" data-id="N36" data-n="36" data-p="0" data-wu="8" data-awu="16">N=36</button>
      <button class="preset" type="button" data-id="N42" data-n="42" data-p="0" data-wu="4" data-awu="20">L=44 (N=42)</button>
      <button class="preset" type="button" data-id="N44" data-n="44" data-p="0" data-wu="4" data-awu="20">L=46 (N=44)</button>
      <button class="preset" type="button" data-id="N46" data-n="46" data-p="0" data-wu="4" data-awu="20">L=48 (N=46)</button>
      <button class="preset" type="button" data-id="N48" data-n="48" data-p="0" data-wu="4" data-awu="20">L=50 (N=48)</button>
    </div>
    <div class="hero-controls">
      <label class="hero-n">Length N<input id="qs-n" type="number" min="4" max="60" value="36"></label>
      <label style="min-width:140px;max-width:200px">Campaign ID<input id="qs-id" value="N36" class="mono"></label>
      <button class="cta" id="qs-start" type="button">Start search (N=36)</button>
      <button id="runnow-kpi" type="button" title="Safe mid-sprint: leaves busy forks untouched and assigns open WUs to any idle forks.">Dispatch idle forks</button>
      <button id="cancel-all" class="danger" type="button" style="display:none">Cancel all active</button>
    </div>
    <div class="fix" style="margin:8px 0 0">Pausing stops new assignments only — already-running jobs finish and collect normally.</div>
  </section>

  <!-- Background CIs (live + reload-persistent) -->
  <section id="ci-section">
    <h2><span>Background CIs</span><span class="fix" id="ci-summary" style="margin:0;font-weight:400">vol-build · vol-campaign · vol-collect · vol-audit</span></h2>
    <div id="ci-active" class="ci-active"></div>
    <details class="subdet" id="ci-recent-det" style="margin-top:10px;display:none">
      <summary><span id="ci-recent-sum">Recent completed runs</span></summary>
      <div class="subbody">
        <div id="ci-recent" class="ci-recent"></div>
      </div>
    </details>
  </section>

  <!-- Fork Health Table -->
  <section>
    <h2><span>Fork Health</span><span class="fix" style="margin:0;font-weight:400">Load-balanced across healthy active forks</span></h2>
    <div class="wrap">
      <table>
        <thead><tr><th>Fork</th><th>Health</th><th>Current job</th><th>Runs today</th><th>7-day record</th><th>Actions</th></tr></thead>
        <tbody id="forks"></tbody>
      </table>
    </div>
  </section>

  <!-- Fork Competition Leaderboard -->
  <section id="lb-section" style="display:none">
    <h2><span>Fork Competition Leaderboard</span><span class="fix" id="lb-fleet" style="margin:0;font-weight:400"></span></h2>
    <div class="wrap">
      <table>
        <thead><tr><th>#</th><th>Owner</th><th>% of Campaign</th><th>Verified Tasks</th><th>Nodes</th><th>Mnodes/sec</th><th>Live Sprint</th></tr></thead>
        <tbody id="leaderboard"></tbody>
      </table>
    </div>
  </section>

  <!-- Live & Recent Assignments -->
  <section>
    <h2>Assignments</h2>
    <div class="wrap">
      <table>
        <thead><tr><th>Id</th><th>Run</th><th>Fork</th><th id="asg-unit-hdr">Work units</th><th>State</th><th>Created</th><th>Actions</th></tr></thead>
        <tbody id="asg"></tbody>
      </table>
    </div>
  </section>

  <!-- Advanced Controls (collapsed by default) -->
  <details class="panel">
    <summary><span>Advanced controls <span class="mute" style="font-weight:400;font-size:12px">(scheduler tuning, manual dispatch, campaign files)</span></span></summary>
    <div class="panel-body">
      <div class="grid2">
        <div class="col">
          <div class="subhead" style="margin-top:0">Scheduler tuning</div>
          <div class="stack">
            <label>Active campaign<select id="campaign"></select></label>
            <label title="Campaign ids, comma separated, shortest length first. When set, each pass serves the first one with open tasks and overrides the active campaign. Empty: off.">Campaign queue<input id="queue" type="text" placeholder="off"></label>
            <div class="fields">
              <label>Interval (min)<input id="interval_min" type="number" min="5" max="1440"></label>
              <label title="Dynamic auto-sizing target per run (default 300 min = 5h soft timeout; 0 = manual fixed WUs)">Target run (min)<input id="target_run_minutes" type="number" min="0" max="300" placeholder="300"></label>
              <label title="Cap on parts assigned per fork per sprint (default 2048; fork subdivides across 20 VMs × 4 cores)">Max parts / fork<input id="max_parts_per_run" type="number" min="1" max="2048" placeholder="2048"></label>
              <label>WUs / assignment<input id="assignment_wus" type="number" min="1" max="512" placeholder="campaign"></label>
              <label>Deadline (hours)<input id="deadline_hours" type="number" min="1" max="24" placeholder="campaign"></label>
              <label>State<select id="paused"><option value="">Running</option><option value="1">Paused</option></select></label>
            </div>
            <p class="fix" id="sizinginfo" style="margin:0"></p>
            <div class="row">
              <button class="main" id="save">Save settings</button>
              <button id="runnow">Run now</button>
            </div>
            <p class="fix" id="schedinfo"></p>
          </div>

          <div class="sep"></div>
          <div class="subhead" style="margin-top:0">Manual dispatch to one fork</div>
          <div class="stack">
            <div class="fields">
              <label>Fork<select id="dfork"></select></label>
              <label>Work units (optional)<input id="dwus" placeholder="e.g. 4,5,6"></label>
            </div>
            <div class="row">
              <button class="main" id="dispatch">Dispatch</button>
              <button id="dryrun">Dry run</button>
            </div>
          </div>
        </div>

        <div class="col">
          <div class="subhead" style="margin-top:0">Campaign files (<span class="mono">vol-campaign</span>)</div>
          <div class="stack">
            <label>Target campaign<select id="cfcamp"></select></label>
            <div class="row">
              <button id="min2main">Move min_commit to main</button>
              <button id="opencamp">Open</button>
              <button id="closecamp">Close</button>
            </div>
            <div class="sep"></div>
            <div class="stack">
              <label>check42 URL<input id="pinurl" placeholder="from the vol-build summary"></label>
              <div class="row">
                <label style="flex:1;min-width:180px">sha256<input id="pinsha" placeholder="64 hex chars" class="mono"></label>
                <button class="main" id="pin">Pin check42</button>
              </div>
            </div>
            <details class="subdet">
              <summary>Create new campaign</summary>
              <div class="subbody">
                <div class="fields" style="margin-top:10px">
                  <label>Id<input id="nid" placeholder="N38"></label>
                  <label>N<input id="nN" type="number" min="4" max="60" placeholder="38"></label>
                  <label>Plane test<select id="nP"><option value="0">P = 0</option><option value="1">P = 1 (prime)</option></select></label>
                  <label>Parts / WU<input id="nwu" type="number" min="1" max="4096" value="8"></label>
                  <label>WUs / asgn<input id="nawu" type="number" min="1" max="512" value="8"></label>
                </div>
                <div class="row" style="margin-top:10px">
                  <button class="main" id="newcamp">Make it</button>
                  <button id="newdry">Make DRYRUN-N24</button>
                </div>
              </div>
            </details>
          </div>
        </div>
      </div>
    </div>
  </details>

  <!-- Activity Log & Webhook Deliveries (collapsed by default) -->
  <details class="panel">
    <summary><span>Activity log &amp; webhook deliveries</span></summary>
    <div class="panel-body">
      <div class="grid2">
        <div>
          <h2 style="margin-top:0">
            <span>Activity log</span>
            <span style="display:flex;align-items:center;gap:8px">
              <span class="fix" id="alertinfo" style="margin:0;font-weight:400"></span>
              <button id="testalert" class="sm">Test alert</button>
            </span>
          </h2>
          <div class="scroll-tbl">
            <table><thead><tr><th>Time</th><th>Kind</th><th>Detail</th></tr></thead><tbody id="events"></tbody></table>
          </div>
        </div>
        <div>
          <h2 style="margin-top:0">
            <span>Webhook deliveries</span>
            <span style="display:flex;align-items:center;gap:8px;font-weight:400">
              <label style="flex-direction:row;align-items:center;gap:5px;margin:0"><input type="checkbox" id="onlybad" style="width:auto"> only failed</label>
              <button id="loaddel" class="sm">Load</button>
            </span>
          </h2>
          <div class="scroll-tbl">
            <table><thead><tr><th>Time</th><th>Event</th><th>Status</th><th></th></tr></thead><tbody id="deliveries"></tbody></table>
          </div>
        </div>
      </div>
    </div>
  </details>
</main>

<div id="toast" role="status" aria-live="polite">
  <span id="toast-msg"></span>
  <button id="toast-close" type="button" aria-label="Close">×</button>
</div>

<script>
const $ = id => document.getElementById(id);
const el = (tag, text, cls) => { const e = document.createElement(tag); if (text !== undefined) e.textContent = text; if (cls) e.className = cls; return e; };
const linkEl = (href, text, cls) => { const a = el('a', text, cls); a.href = href; a.target = '_blank'; a.rel = 'noopener'; return a; };

function relTime(iso) {
  if (!iso) return '—';
  const t = Date.parse(String(iso).split(' ')[0]);
  if (!Number.isFinite(t)) return String(iso);
  const s = Math.round((Date.now() - t) / 1000);
  if (s < 5) return 'just now';
  if (s < 60) return s + 's ago';
  const m = Math.round(s / 60);
  if (m < 60) return m + 'm ago';
  const h = Math.round(m / 60);
  if (h < 48) return h + 'h ago';
  return Math.round(h / 24) + 'd ago';
}
function timeCell(iso) { const td = el('td', relTime(iso), 'mono mute'); if (iso) td.title = String(iso); return td; }
function pill(text, cls) { return el('span', text, 'pill ' + (cls || 'mute')); }
function stateCls(s) {
  if (s === 'active' || s === 'done' || s === 'accepted') return 'ok';
  if (s === 'failed' || s === 'suspended' || s === 'expired' || s === 'removed') return 'bad';
  if (s === 'running' || s === 'dispatched' || s === 'collecting') return 'acc';
  return 'warn';
}
function forkHealth(f) {
  if (f.state === 'active') {
    return (f.recent_bad || 0) >= 2 ? { label: 'Degraded', cls: 'warn', healthy: false } : { label: 'Healthy', cls: 'ok', healthy: true };
  }
  if (f.state === 'needs_sync') return { label: 'Needs sync', cls: 'warn', healthy: false };
  if (f.state === 'paused' || f.state === 'owner_paused') return { label: f.state === 'owner_paused' ? 'Owner paused' : 'Paused', cls: 'warn', healthy: false };
  if (f.state === 'suspended') return { label: 'Suspended', cls: 'bad', healthy: false };
  return { label: f.state || 'Unknown', cls: 'mute', healthy: false };
}

async function api(path, body) {
  const r = await fetch('/admin/api/' + path, body
    ? { method: 'POST', headers: { 'Content-Type': 'application/json', 'X-Admin': '1' }, body: JSON.stringify(body) }
    : { headers: { 'X-Admin': '1' } });
  if (!r.ok && r.status !== 200) throw new Error('HTTP ' + r.status);
  return r.json();
}

let toastTimer = null;
function say(t, kind) {
  clearTimeout(toastTimer);
  const box = $('toast');
  $('toast-msg').textContent = t;
  box.className = 'show ' + (kind === true ? 'bad' : kind === 'busy' ? 'busy' : 'ok');
  if (kind !== true && kind !== 'busy') toastTimer = setTimeout(() => { box.className = ''; }, 6000);
}
$('toast-close').onclick = () => { clearTimeout(toastTimer); $('toast').className = ''; };

async function cmd(body, okText, btn) {
  if (btn) btn.disabled = true;
  say('Working…', 'busy');
  let res = null;
  try {
    const r = await api('command', body);
    res = r;
    if (r.error) say(r.error, true);
    else say(r.detail || okText || 'Done', r.ok === false);
  } catch (e) {
    say(String(e), true);
  } finally {
    if (btn) btn.disabled = false;
  }
  refresh();
  return res;
}

let savedCampaign = '';
let loadedSettings = false;
let userPickedCf = false;
let lastRefreshAt = 0;
let autoOn = true;
let schedPaused = false;
let qsPreset = { id: 'N36', N: 36, P: 0, wu_size: 8, assignment_wus: 10 };
const AUTO_MS = 30000;

const curTargetCamp = () => $('cfcamp').value || savedCampaign || $('campaign').value;
function campaignCmd(spec, text, btn) {
  if (!spec.id) { say('Select a target campaign first.', true); return; }
  cmd({ cmd: 'campaign', spec }, text, btn);
}
function button(text, f, cls) {
  const b = el('button', text, 'sm' + (cls ? ' ' + cls : ''));
  b.onclick = () => f(b);
  return b;
}

function updateStartLabel() {
  const n = Number($('qs-n').value) || qsPreset.N || 36;
  $('qs-start').textContent = 'Start search (N=' + n + ')';
}
for (const b of document.querySelectorAll('#presets .preset')) {
  b.onclick = () => {
    for (const x of document.querySelectorAll('#presets .preset')) x.classList.remove('active');
    b.classList.add('active');
    qsPreset = {
      id: b.dataset.id,
      N: Number(b.dataset.n),
      P: Number(b.dataset.p),
      wu_size: Number(b.dataset.wu),
      assignment_wus: Number(b.dataset.awu),
    };
    $('qs-n').value = String(qsPreset.N);
    $('qs-id').value = qsPreset.id;
    updateStartLabel();
  };
}
$('qs-n').oninput = () => {
  const n = Number($('qs-n').value);
  if (Number.isInteger(n) && n >= 4 && n <= 60) {
    qsPreset.N = n;
    if (!$('qs-id').dataset.touched) {
      $('qs-id').value = n === 24 ? 'DRYRUN-N24' : 'N' + n;
      if (n <= 28) { qsPreset.wu_size = 1; qsPreset.assignment_wus = 1; }
      else if (n <= 36) { qsPreset.wu_size = 8; qsPreset.assignment_wus = 16; }
      else { qsPreset.wu_size = 4; qsPreset.assignment_wus = 20; }
    }
  }
  updateStartLabel();
};
$('qs-id').oninput = () => { $('qs-id').dataset.touched = '1'; };
$('qs-start').onclick = async () => {
  const n = Number($('qs-n').value);
  const id = $('qs-id').value.trim();
  const wu_size = n === 24 && id === 'DRYRUN-N24' ? 1 : (qsPreset.wu_size || 16);
  const assignment_wus = n === 24 && id === 'DRYRUN-N24' ? 1 : (qsPreset.assignment_wus || 8);
  if (wu_size * assignment_wus > 2048) {
    say('wu_size * assignment_wus must be <= 2048 (vol-run limit).', true);
    return;
  }
  await cmd({ cmd: 'start-search', id, N: n, P: qsPreset.P || 0, wu_size, assignment_wus }, 'Search started', $('qs-start'));
};
$('cancel-all').onclick = () => {
  if (confirm('Pause the scheduler and cancel ALL active assignments across all forks?')) {
    cmd({ cmd: 'cancel-all' }, 'All active assignments cancelled', $('cancel-all'));
  }
};
$('hero-pause').onclick = () => cmd({ cmd: 'settings', settings: { paused: !schedPaused } }, schedPaused ? 'Scheduler resumed' : 'Scheduler paused', $('hero-pause'));

async function checks() {
  const pillEl = $('sum-pill'), btn = $('recheck');
  pillEl.textContent = 'Checking…'; pillEl.className = 'pill mute';
  btn.disabled = true;
  try {
    const { checks } = await api('check');
    const tb = $('checks'); tb.replaceChildren();
    for (const c of checks) {
      const tr = el('tr');
      const icon = c.ok === true ? '✓' : c.ok === false ? '✗' : '?';
      tr.append(el('td', String(c.step), 'mono'), el('td', c.name), el('td', icon, c.ok === true ? 'ok' : c.ok === false ? 'bad' : 'warn'));
      const td = el('td');
      td.append(el('div', c.detail));
      if (c.fix) td.append(el('div', c.fix, 'fix'));
      tr.append(td);
      tb.append(tr);
    }
    const bad = checks.filter(c => c.ok === false).length;
    const unk = checks.filter(c => c.ok === null).length;
    if (bad > 0) {
      pillEl.textContent = '✗ ' + bad + ' check(s) failed';
      pillEl.className = 'pill bad';
      $('setup-details').open = true;
    } else if (unk > 0) {
      pillEl.textContent = '✓ Setup OK (' + unk + ' ?)';
      pillEl.className = 'pill ok';
      $('setup-details').open = false;
    } else {
      pillEl.textContent = '✓ Setup complete';
      pillEl.className = 'pill ok';
      $('setup-details').open = false;
    }
  } catch (e) {
    pillEl.textContent = '✗ Check failed';
    pillEl.className = 'pill bad';
    $('setup-details').open = true;
    say('Setup check failed: ' + e, true);
  } finally {
    btn.disabled = false;
  }
}

async function loadCampaigns(current) {
  const schedSel = $('campaign');
  const cfSel = $('cfcamp');
  const keepSched = loadedSettings ? schedSel.value : (current || '');
  const keepCf = userPickedCf ? cfSel.value : '';

  schedSel.replaceChildren(el('option', '(default in wrangler.toml)'));
  schedSel.firstChild.value = '';
  cfSel.replaceChildren();

  try {
    const r = await api('campaigns');
    for (const c of r.campaigns || []) {
      const label = c.error
        ? c.id + ' (unreadable)'
        : c.id + ': N=' + c.N + ', P=' + c.P + ', M=' + c.M + (c.runner ? '' : ' (no runner block)');
      const o1 = el('option', label);
      o1.value = c.id;
      o1.disabled = !!c.error || !c.runner;
      schedSel.append(o1);
      if (!c.error) {
        const o2 = el('option', label);
        o2.value = c.id;
        cfSel.append(o2);
      }
    }
  } catch { /* list requires App */ }

  if (savedCampaign && ![...cfSel.options].some(o => o.value === savedCampaign)) {
    const o = el('option', savedCampaign); o.value = savedCampaign; cfSel.prepend(o);
  }
  schedSel.value = keepSched;
  const cfTarget = keepCf || savedCampaign || (cfSel.options[0] ? cfSel.options[0].value : '');
  if (cfTarget) cfSel.value = cfTarget;
}
$('cfcamp').onchange = () => { userPickedCf = true; };

function updateLastUpdated() {
  if (!lastRefreshAt) { $('lastupd').textContent = '—'; return; }
  const s = Math.max(0, Math.round((Date.now() - lastRefreshAt) / 1000));
  $('lastupd').textContent = s < 2 ? 'updated just now' : 'updated ' + s + 's ago';
}

let refreshing = false;
async function refresh(fresh) {
  if (refreshing) return;
  refreshing = true;
  try {
    const s = await api(fresh ? 'state?fresh=1' : 'state');
    lastRefreshAt = Date.now();
    updateLastUpdated();

    $('who').textContent = s.who;
    const st = s.settings;
    savedCampaign = st.campaign || (s.urls.campaignUrl.split('/campaigns/')[1] || '').split('/')[0];

    if (!loadedSettings) {
      loadedSettings = true;
      $('interval_min').value = st.interval_min || 5;
      $('target_run_minutes').value = st.target_run_minutes !== undefined && st.target_run_minutes !== '' ? st.target_run_minutes : 300;
      $('max_parts_per_run').value = st.max_parts_per_run || 2048;
      $('assignment_wus').value = st.assignment_wus || '';
      $('deadline_hours').value = st.deadline_hours || '';
      $('paused').value = st.paused || '';
      $('queue').value = st.queue || '';
      loadCampaigns(st.campaign);
    }
    const sz = s.sizing;
    if (sz) {
      if (sz.mode === 'range') {
        const forksTxt = (sz.active_forks || 0) + ' active fork' + (sz.active_forks === 1 ? '' : 's');
        const oiTxt = 'Open Intervals: ' + (sz.open_intervals ?? 0);
        const capTxt = sz.slice_cap ? 'Slice Cap: ' + Number(sz.slice_cap).toLocaleString() : '';
        $('sizinginfo').textContent = 'Liquid range mode · ' + forksTxt + ' · ' + oiTxt + (capTxt ? ' · ' + capTxt : '') + ' · ' + (sz.open_wus ?? 0).toLocaleString() + ' / ' + (sz.total_tasks ?? 0).toLocaleString() + ' tasks left → ' + (sz.per_fork_tasks ?? 0).toLocaleString() + ' tasks/fork';
      } else {
        const forksTxt = (sz.active_forks || 0) + ' active fork' + (sz.active_forks === 1 ? '' : 's') + ', ' + (sz.open_wus ?? '?') + ' open WUs';
        const capTxt = sz.max_parts ? ', cap ' + sz.max_parts + ' parts/fork' : '';
        if (sz.mode === 'auto') {
          $('sizinginfo').textContent = forksTxt + ' · ' + sz.target_run_minutes + 'm target' + capTxt + ' (median ' + sz.med_sec + 's/part, ' + sz.sample_count + ' samples) → ' + sz.computed_wus + ' WUs (' + sz.computed_parts.toLocaleString() + ' parts/fork)';
        } else if (sz.mode === 'cold-start') {
          $('sizinginfo').textContent = forksTxt + ' · ' + sz.target_run_minutes + 'm target' + capTxt + ' (cold start ' + sz.sample_count + '/4) → ' + sz.computed_wus + ' WUs (' + sz.computed_parts.toLocaleString() + ' parts/fork)';
        } else {
          $('sizinginfo').textContent = forksTxt + ' · manual fixed → ' + sz.computed_wus + ' WUs (' + sz.computed_parts.toLocaleString() + ' parts/fork)';
        }
      }
    } else {
      $('sizinginfo').textContent = '';
    }

    // KPI 1: Campaign progress + 100-bin SVG coverage strip for range mode
    $('kpi-camp').textContent = savedCampaign || '—';
    const p = s.pace;
    const isRangeMode = Boolean(p && p.mode === 'range');
    $('asg-unit-hdr').textContent = isRangeMode ? 'Tasks' : 'Work units';
    const covWrap = $('cov-strip-wrap');
    if (s.coverage && Array.isArray(s.coverage.bins) && s.coverage.bins.length) {
      covWrap.style.display = 'block';
      $('cov-intervals-badge').textContent = 'Open intervals: ' + s.coverage.open_intervals;
      const svg = $('cov-strip');
      svg.replaceChildren();
      const ns = 'http://www.w3.org/2000/svg';
      const fillOf = st => st === 'verified' ? '#157347' : st === 'live' ? '#2563eb' : '#d97706';
      s.coverage.bins.forEach((st, i) => {
        const rect = document.createElementNS(ns, 'rect');
        rect.setAttribute('x', String(i));
        rect.setAttribute('y', '0');
        rect.setAttribute('width', '1.05');
        rect.setAttribute('height', '10');
        rect.setAttribute('fill', fillOf(st));
        svg.appendChild(rect);
      });
    } else {
      covWrap.style.display = 'none';
    }
    if (!p) {
      $('kpi-prog').textContent = '—';
      $('kpi-bar').style.width = '0%';
      $('kpi-pace').textContent = 'Campaign status unavailable';
    } else {
      const pct = p.n_wus > 0 ? Math.round((p.accepted / p.n_wus) * 1000) / 10 : 0;
      $('kpi-prog').textContent = p.accepted.toLocaleString() + ' / ' + p.n_wus.toLocaleString() + ' (' + pct + '%)';
      $('kpi-bar').style.width = Math.min(100, Math.max(0, pct)) + '%';
      const unitLbl = isRangeMode ? 'tasks' : 'WUs';
      $('kpi-pace').textContent = p.wus_per_day
        ? p.wus_per_day.toLocaleString() + '/day · ETA ' + (p.eta_hours < 48 ? p.eta_hours + 'h' : Math.round(p.eta_hours / 24) + 'd') + ' · ' + p.open.toLocaleString() + ' ' + unitLbl + ' open'
        : p.open.toLocaleString() + ' ' + unitLbl + ' open · no completions in 24h';
    }

    // KPI 2: Scheduler + Hero pause toggle
    schedPaused = st.paused === '1';
    $('kpi-sched-pill').textContent = schedPaused ? 'Paused' : 'Running';
    $('kpi-sched-pill').className = 'pill ' + (schedPaused ? 'warn' : 'ok');
    $('hero-pause').textContent = schedPaused ? 'Resume scheduler' : 'Pause scheduler';
    $('kpi-interval').textContent = 'Every ' + (st.interval_min || 5) + 'm';
    $('kpi-lastpass').textContent = 'Last pass: ' + relTime(st.last_pass);
    $('kpi-lastpass').title = st.last_pass || '';

    // Map live assignments by fork repo (case-insensitive)
    const liveByRepo = new Map();
    const liveProg = s.live_progress || {};
    let liveCount = 0;
    for (const a of s.assignments) {
      if (['dispatched', 'running', 'collecting'].includes(a.state)) {
        liveCount++;
        liveByRepo.set(String(a.repo).toLowerCase(), a);
      }
    }

    // Live Background CIs (reload-persistent from server state)
    const ciRuns = Array.isArray(s.ci_runs) ? s.ci_runs : [];
    const pendingCi = s.pending_ci || null;
    const activeCis = ciRuns.filter(r => r.status !== 'completed');
    const doneCis = ciRuns.filter(r => r.status === 'completed');
    const ciActiveEl = $('ci-active');
    ciActiveEl.replaceChildren();
    const fmtDur = iso => {
      const t = Date.parse(iso || '');
      if (!Number.isFinite(t)) return '';
      const sec = Math.max(0, Math.round((Date.now() - t) / 1000));
      return sec < 60 ? sec + 's' : Math.floor(sec / 60) + 'm ' + (sec % 60) + 's';
    };
    if (pendingCi && !activeCis.some(r => r.workflow === pendingCi.workflow)) {
      const card = el('div', undefined, 'ci-card queued');
      const left = el('div', undefined, 'ci-main');
      const pSpan = pill('dispatching', 'warn');
      pSpan.prepend(el('span', undefined, 'dot acc'));
      left.append(pSpan, el('strong', pendingCi.workflow), el('span', 'Dispatching ' + pendingCi.workflow + (pendingCi.campaign ? ' for ' + pendingCi.campaign : '') + '…', 'ci-step'));
      card.append(left, el('span', fmtDur(pendingCi.at), 'mono mute'));
      ciActiveEl.append(card);
    }
    for (const r of activeCis) {
      const card = el('div', undefined, 'ci-card' + (r.status === 'queued' ? ' queued' : ''));
      const left = el('div', undefined, 'ci-main');
      const pSpan = pill(r.status === 'queued' ? 'queued' : 'in_progress', r.status === 'queued' ? 'warn' : 'acc');
      pSpan.prepend(el('span', undefined, 'dot acc'));
      left.append(pSpan, el('strong', r.workflow));
      const stepTxt = r.current_step
        ? (r.step_total ? 'Step ' + (r.step_num || 0) + '/' + r.step_total + ': ' : '') + r.current_step
        : (r.status === 'queued' ? 'Queued…' : 'Running…');
      left.append(el('span', stepTxt, 'ci-step'));
      const right = el('div', undefined, 'ci-main');
      const dur = fmtDur(r.created_at);
      if (dur) right.append(el('span', dur, 'mono mute'));
      right.append(linkEl(r.html_url, 'Watch logs ↗', 'btnlink sm'));
      card.append(left, right);
      ciActiveEl.append(card);
    }
    if (!ciActiveEl.children.length) {
      ciActiveEl.append(el('div', 'No background workflows running right now.', 'fix'));
    }
    const ciRecentDet = $('ci-recent-det');
    const ciRecentEl = $('ci-recent');
    ciRecentEl.replaceChildren();
    if (doneCis.length) {
      ciRecentDet.style.display = 'block';
      const latestFailed = doneCis[0].conclusion && doneCis[0].conclusion !== 'success';
      $('ci-recent-sum').textContent = 'Recent completed runs (' + doneCis.length + (latestFailed ? ' · latest failed' : '') + ')';
      if (latestFailed && !ciRecentDet.dataset.touched) ciRecentDet.open = true;
      for (const r of doneCis) {
        const ok = r.conclusion === 'success';
        const chip = linkEl(r.html_url, (ok ? '✓ ' : '✗ ') + r.workflow + ' · ' + relTime(r.updated_at || r.created_at), 'ci-chip');
        chip.title = (r.title || r.workflow) + ' (' + (r.conclusion || r.status) + ')';
        chip.className = 'ci-chip ' + (ok ? 'ok' : 'bad');
        ciRecentEl.append(chip);
      }
    } else {
      ciRecentDet.style.display = 'none';
    }

    // Hero live status banner + recovery / completion banners + Cancel all visibility
    const cancelAllBtn = $('cancel-all');
    cancelAllBtn.style.display = liveCount > 0 ? 'inline-flex' : 'none';
    if (liveCount > 0) cancelAllBtn.textContent = 'Cancel all active (' + liveCount + ')';

    const heroAlert = $('hero-alert');
    heroAlert.replaceChildren();
    heroAlert.className = 'banner';
    const latestBuild = ciRuns.find(r => r.workflow === 'vol-build');
    const isComplete = Boolean(p && p.n_wus > 0 && p.open === 0 && p.accepted >= p.n_wus);
    if (!p && latestBuild && latestBuild.status === 'completed' && latestBuild.conclusion && latestBuild.conclusion !== 'success') {
      heroAlert.className = 'banner bad show';
      heroAlert.append(el('span', 'Last vol-build failed — campaign ' + (savedCampaign || '—') + ' is not ready yet.'));
      const actions = el('div', undefined, 'banner-actions');
      actions.append(linkEl(latestBuild.html_url, 'View failure logs ↗', 'btnlink sm'));
      actions.append(button('Retry build', b => {
        const id = savedCampaign || $('qs-id').value.trim();
        const n = Number($('qs-n').value) || 36;
        cmd({ cmd: 'start-search', id, N: n, P: qsPreset.P || 0,
          wu_size: n <= 24 ? 1 : (qsPreset.wu_size || 16),
          assignment_wus: n <= 24 ? 1 : (qsPreset.assignment_wus || 8),
          force_rebuild: true }, 'Retrying vol-build', b);
      }, 'danger'));
      heroAlert.append(actions);
    } else if (isComplete) {
      heroAlert.className = 'banner ok show';
      heroAlert.append(el('span', '✓ Campaign ' + (savedCampaign || '') + ' complete! All ' + p.accepted + ' work units accepted.'));
      if (s.repo && savedCampaign) {
        const actions = el('div', undefined, 'banner-actions');
        const base = 'https://github.com/' + s.repo + '/blob/vol/ledger/research/exact/volunteer/ledger/' + encodeURIComponent(savedCampaign);
        actions.append(linkEl(base + '/state.json', 'state.json ↗', 'btnlink sm'));
        actions.append(linkEl(base + '/results.ndjson', 'results.ndjson ↗', 'btnlink sm'));
        heroAlert.append(actions);
      }
      $('kpi-pace').textContent = '✓ Completed — 0 open';
    }

    const activeBuild = activeCis.find(r => r.workflow === 'vol-build');
    if (activeBuild) {
      const stepInfo = activeBuild.current_step
        ? ' (' + (activeBuild.step_total ? 'Step ' + (activeBuild.step_num || 0) + '/' + activeBuild.step_total + ': ' : '') + activeBuild.current_step + ')'
        : '';
      $('hero-status').textContent = 'vol-build running' + stepInfo + ' — forks will start automatically when done.';
    } else if (pendingCi) {
      $('hero-status').textContent = 'Dispatching ' + pendingCi.workflow + (pendingCi.campaign ? ' for ' + pendingCi.campaign : '') + '… forks will start automatically once ready.';
    } else if (isComplete) {
      $('hero-status').textContent = '✓ Completed: ' + (savedCampaign || '—') + ' — ' + p.accepted + '/' + p.n_wus + ' WUs accepted.';
    } else {
      const stateWord = schedPaused ? 'Paused' : 'Active';
      const wuSummary = p ? ' — ' + p.accepted + '/' + p.n_wus + ' WUs accepted' : '';
      const runSummary = liveCount ? ', ' + liveCount + (liveCount === 1 ? ' fork running' : ' forks running') : ', no forks running';
      $('hero-status').textContent = stateWord + ': ' + (savedCampaign || 'none') + wuSummary + runSummary;
    }

    // KPI 3 & 4
    const healthyCount = s.forks.filter(f => forkHealth(f).healthy).length;
    $('kpi-forks').textContent = healthyCount + ' / ' + s.forks.length;
    $('kpi-forks-sub').textContent = s.forks.length === 1 ? 'healthy / 1 fork' : 'healthy / ' + s.forks.length + ' forks';
    $('kpi-live').textContent = String(liveCount);

    $('alertinfo').textContent = s.alerts ? 'ALERT_WEBHOOK active' : 'No ALERT_WEBHOOK';
    $('schedinfo').textContent = 'Last pass: ' + (st.last_pass || 'none') + ' · Last webhook: ' + (st.last_webhook || 'none');

    // Fork Health table + dropdown
    const fsel = $('dfork'), keepFork = fsel.value;
    fsel.replaceChildren();
    const fb = $('forks'); fb.replaceChildren();
    for (const f of s.forks) {
      const o = el('option', f.repo); o.value = f.repo; fsel.append(o);
      const tr = el('tr');
      const repoTd = el('td');
      repoTd.append(linkEl('https://github.com/' + f.repo, f.repo, 'mono'));

      const h = forkHealth(f);
      const healthTd = el('td');
      healthTd.append(pill(h.label, h.cls));
      if (f.suspended_reason) {
        healthTd.append(el('div', f.suspended_reason, 'reason-line'));
      }

      const jobTd = el('td');
      const live = liveByRepo.get(String(f.repo).toLowerCase());
      if (live) {
        const wrap = el('div');
        wrap.style.cssText = 'display:flex;flex-wrap:wrap;gap:5px;align-items:center';
        if (live.campaign) wrap.append(pill(live.campaign, 'mute'));
        let wusTxt = ''; try { wusTxt = ' WUs ' + JSON.parse(live.wus).join(','); } catch {}
        wrap.append(pill(live.state + wusTxt, 'acc'));
        const pr = liveProg[live.id];
        if (pr && isRangeMode && (pr.vms_done > 0 || pr.tasks_done > 0 || pr.nodes_done > 0)) {
          wrap.append(el('span', pr.vms_done + '/20 VMs · ' + pr.tasks_done.toLocaleString() + ' tasks · ' + pr.nodes_done.toLocaleString() + ' nodes', 'mono mute'));
        } else if (pr && pr.total_parts > 0) {
          wrap.append(el('span', pr.done_parts + '/' + pr.total_parts + ' parts', 'mono mute'));
        }
        if (live.run_id) {
          wrap.append(linkEl('https://github.com/' + live.repo + '/actions/runs/' + live.run_id, 'View run ↗', 'mono'));
        }
        jobTd.append(wrap);
      } else {
        jobTd.append(el('span', 'Idle', 'mute'));
      }

      const dayTd = el('td', String(f.runs_today), 'mono');
      const weekTxt = f.done7 + ' ok, ' + f.failed7 + ' fail, ' + f.expired7 + ' exp' + (f.minutes7 ? ' · ' + Math.round(f.minutes7) + 'm avg' : '');
      const weekTd = el('td', weekTxt, f.failed7 + f.expired7 > f.done7 ? 'warn' : '');

      const actTd = el('td');
      const btns = el('div', undefined, 'btns');
      btns.append(button('Check', b => cmd({ cmd: 'fork', repo: f.repo, action: 'check' }, undefined, b)));
      if (f.state === 'active') btns.append(button('Pause', b => cmd({ cmd: 'fork', repo: f.repo, action: 'pause' }, undefined, b)));
      else btns.append(button('Resume', b => cmd({ cmd: 'fork', repo: f.repo, action: 'resume' }, undefined, b)));
      btns.append(button('Dry run', b => cmd({ cmd: 'dryrun', repo: f.repo }, 'Dry run sent', b)));
      actTd.append(btns);

      tr.append(repoTd, healthTd, jobTd, dayTd, weekTd, actTd);
      fb.append(tr);
    }
    if (!s.forks.length) {
      const tr = el('tr'); const td = el('td', 'No fork registered yet. Fork the repo and install the GitHub App to join.', 'mute'); td.colSpan = 6; tr.append(td); fb.append(tr);
    }
    if (keepFork && [...fsel.options].some(o => o.value === keepFork)) fsel.value = keepFork;

    // Fork Competition Leaderboard
    const lbSec = $('lb-section');
    const lbBody = $('leaderboard');
    lbBody.replaceChildren();
    const lbRows = Array.isArray(s.leaderboard) ? s.leaderboard : [];
    if (lbRows.length) {
      lbSec.style.display = 'block';
      const fleetMn = lbRows.reduce((sum, x) => sum + (Number(x.mnodes_per_sec) || 0), 0);
      const etaTxt = p && p.eta_hours ? ' · ETA ' + (p.eta_hours < 48 ? p.eta_hours + 'h' : Math.round(p.eta_hours / 24) + 'd') : '';
      $('lb-fleet').textContent = 'Fleet: ' + fleetMn.toFixed(2) + ' Mnodes/s' + etaTxt;
      lbRows.forEach((row, idx) => {
        const tr = el('tr');
        const lv = row.live || {};
        const liveTxt = (lv.vms_done || lv.tasks_done || lv.nodes_done)
          ? (lv.vms_done || 0) + '/20 VMs · ' + Number(lv.tasks_done || 0).toLocaleString() + ' tasks · ' + Number(lv.nodes_done || 0).toLocaleString() + ' nodes'
          : '—';
        tr.append(
          el('td', String(idx + 1), 'mono mute'),
          el('td', row.owner, 'mono'),
          el('td', Number(row.pct || 0).toFixed(2) + '%', 'mono'),
          el('td', Number(row.tasks || 0).toLocaleString(), 'mono'),
          el('td', Number(row.nodes || 0).toLocaleString(), 'mono'),
          el('td', Number(row.mnodes_per_sec || 0).toFixed(2), 'mono'),
          el('td', liveTxt, 'mono mute'),
        );
        lbBody.append(tr);
      });
    } else {
      lbSec.style.display = 'none';
    }

    // Assignments table
    const ab = $('asg'); ab.replaceChildren();
    for (const a of s.assignments) {
      const tr = el('tr');
      let why = ''; try { why = a.outcome ? (JSON.parse(a.outcome).reason || '') : ''; } catch {}
      const idTd = el('td', a.id.slice(0, 8), 'mono'); idTd.title = a.id;
      const runTd = el('td');
      if (a.run_id) runTd.append(linkEl('https://github.com/' + a.repo + '/actions/runs/' + a.run_id, 'Run #' + a.run_id, 'mono'));
      else runTd.append(el('span', '—', 'mute'));
      const forkTd = el('td');
      forkTd.append(linkEl('https://github.com/' + a.repo, a.repo, 'mono'));
      let unitTxt = '';
      try {
        const arr = JSON.parse(a.wus || '[]');
        unitTxt = isRangeMode && arr.some(x => typeof x === 'string' && x.includes(':'))
          ? arr.reduce((sum, tok) => { const [lo, hi] = tok.split(':').map(Number); return sum + (hi > lo ? hi - lo : 0); }, 0).toLocaleString() + ' tasks (' + arr.length + ' iv)'
          : arr.join(',');
      } catch { unitTxt = String(a.wus || ''); }
      const wusTd = el('td', unitTxt, 'mono');
      const stTd = el('td');
      stTd.append(pill(a.state + (why ? ': ' + why : ''), stateCls(a.state)));
      const actTd = el('td');
      const btns = el('div', undefined, 'btns');
      if (['dispatched', 'running', 'collecting'].includes(a.state)) {
        btns.append(button('Cancel', b => confirm('Cancel this assignment? Its run is cancelled and its work units return.') && cmd({ cmd: 'assignment', id: a.id, action: 'cancel' }, undefined, b)));
      }
      if (a.run_id && (a.state === 'collecting' || a.state === 'failed')) {
        btns.append(button('Retry Collect', b => cmd({ cmd: 'assignment', id: a.id, action: 'recollect' }, 'vol-collect started', b), 'main'));
      } else if (a.run_id) {
        btns.append(button('Collect again', b => cmd({ cmd: 'assignment', id: a.id, action: 'recollect' }, 'vol-collect started', b)));
      }
      actTd.append(btns);
      tr.append(idTd, runTd, forkTd, wusTd, stTd, timeCell(a.created), actTd);
      ab.append(tr);
    }
    if (!s.assignments.length) {
      const tr = el('tr'); const td = el('td', 'No assignments yet.', 'mute'); td.colSpan = 7; tr.append(td); ab.append(tr);
    }

    // Events log
    const eb = $('events'); eb.replaceChildren();
    for (const e of s.events) {
      const tr = el('tr');
      tr.append(timeCell(e.t), el('td', e.kind, 'mono'), el('td', e.detail));
      eb.append(tr);
    }
    if (!s.events.length) {
      const tr = el('tr'); const td = el('td', 'No events yet.', 'mute'); td.colSpan = 3; tr.append(td); eb.append(tr);
    }
  } catch (e) {
    say('Cannot read state: ' + e, true);
  } finally {
    refreshing = false;
  }
}

async function deliveries(btn) {
  if (btn) btn.disabled = true;
  const tb = $('deliveries'); tb.replaceChildren();
  try {
    const r = await api('deliveries');
    if (r.error) { say(r.error, true); return; }
    for (const d of r.deliveries) {
      const good = d.code >= 200 && d.code < 300;
      if ($('onlybad').checked && good) continue;
      const tr = el('tr');
      const stTd = el('td'); stTd.append(pill('HTTP ' + d.code, good ? 'ok' : 'bad'));
      const actTd = el('td');
      if (!good) actTd.append(button('Redeliver', b => cmd({ cmd: 'redeliver', id: d.id }, 'Redelivered', b).then(() => deliveries())));
      tr.append(timeCell(d.at), el('td', d.event + (d.action ? '.' + d.action : '') + (d.redelivery ? ' (again)' : '')), stTd, actTd);
      tb.append(tr);
    }
    if (!tb.children.length) {
      const tr = el('tr'); const td = el('td', 'Nothing to show.', 'mute'); td.colSpan = 4; tr.append(td); tb.append(tr);
    }
  } catch (e) {
    say(String(e), true);
  } finally {
    if (btn) btn.disabled = false;
  }
}

// Header controls
$('autotog').onclick = () => {
  autoOn = !autoOn;
  $('autotog').className = 'sm' + (autoOn ? ' active-toggle' : '');
  $('livedot').className = 'dot' + (autoOn ? ' live' : '');
  $('autotxt').textContent = autoOn ? 'Auto-refresh (30s)' : 'Auto-refresh off';
};
$('refreshbtn').onclick = async () => {
  $('refreshbtn').disabled = true;
  await refresh(true);
  $('refreshbtn').disabled = false;
};
$('recheck').onclick = e => { e.preventDefault(); e.stopPropagation(); checks(); };
$('testalert').onclick = () => cmd({ cmd: 'test-alert' }, 'Test alert sent', $('testalert'));
$('loaddel').onclick = () => deliveries($('loaddel'));
$('onlybad').onchange = () => deliveries();

// Advanced scheduler & dispatch
$('save').onclick = () => cmd({ cmd: 'settings', settings: {
  campaign: $('campaign').value,
  interval_min: Number($('interval_min').value),
  target_run_minutes: $('target_run_minutes').value === '' ? '' : Number($('target_run_minutes').value),
  max_parts_per_run: $('max_parts_per_run').value === '' ? '' : Number($('max_parts_per_run').value),
  queue: $('queue').value.trim(),
  assignment_wus: $('assignment_wus').value === '' ? '' : Number($('assignment_wus').value),
  deadline_hours: $('deadline_hours').value === '' ? '' : Number($('deadline_hours').value),
  paused: $('paused').value === '1',
} }, 'Settings saved', $('save'));
$('runnow').onclick = () => cmd({ cmd: 'schedule' }, 'Scheduler ran', $('runnow'));
$('runnow-kpi').onclick = () => cmd({ cmd: 'schedule' }, 'Scheduler ran', $('runnow-kpi'));
$('dispatch').onclick = () => cmd({ cmd: 'dispatch', repo: $('dfork').value, wus: $('dwus').value }, 'Dispatched', $('dispatch'));
$('dryrun').onclick = () => cmd({ cmd: 'dryrun', repo: $('dfork').value }, 'Dry run sent', $('dryrun'));

// Campaign files
$('min2main').onclick = () => campaignCmd({ action: 'update', id: curTargetCamp(), min_commit: 'main' }, 'vol-campaign started', $('min2main'));
$('pin').onclick = () => campaignCmd({ action: 'update', id: curTargetCamp(), check42_url: $('pinurl').value.trim(), check42_sha256: $('pinsha').value.trim() }, 'Pin started', $('pin'));
$('closecamp').onclick = () => campaignCmd({ action: 'update', id: curTargetCamp(), open: 'no' }, 'Close started', $('closecamp'));
$('opencamp').onclick = () => campaignCmd({ action: 'update', id: curTargetCamp(), open: 'yes' }, 'Open started', $('opencamp'));
$('newcamp').onclick = () => campaignCmd({
  action: 'new', id: $('nid').value.trim(), N: Number($('nN').value), P: Number($('nP').value),
  wu_size: Number($('nwu').value), assignment_wus: Number($('nawu').value), source_commit: 'main', min_commit: 'main',
}, 'New campaign started', $('newcamp'));
$('newdry').onclick = () => campaignCmd({
  action: 'new', id: 'DRYRUN-N24', N: 24, P: 0, wu_size: 1, assignment_wus: 1, source_commit: 'main', min_commit: 'main',
}, 'DRYRUN-N24 creation started', $('newdry'));

// Boot & timers
updateStartLabel();
checks();
refresh();
setInterval(() => { if (autoOn && !document.hidden) refresh(); }, AUTO_MS);
setInterval(updateLastUpdated, 1000);
</script></body></html>`;
