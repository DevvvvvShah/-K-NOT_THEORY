# FORKS: volunteer compute on GitHub Actions in forks, run by a central controller

Status: implemented and tested; not yet deployed (see `HANDOFF.md`). This is the only volunteer flow.
An earlier browser (WebAssembly) flow was removed from the repository on 2026-12-03; git history keeps it.

## 0. The idea in one paragraph

A volunteer forks this repository, enables Actions in the fork, and installs our GitHub App
("PanDMONium") on the fork only. From then on a controller (a Cloudflare Worker with a
schedule) hands each fork a disjoint set of work units and starts the fork's copy of our workflow
`vol-run.yml` with that set as input. The run computes the parts with the native `check42` on
GitHub-hosted runners, reports progress live to the controller, and signs its result file with
GitHub's artifact attestation. When the run ends, the controller starts `vol-collect.yml` in our
repository, which downloads the result, verifies the signature and the provenance, and records the
parts in the ledger as trusted, credited to the fork's owner. The page `/compute/` shows the whole
system live. The volunteer does nothing after the install.

Why a single result is enough: the attestation proves which workflow file at which commit ran, on
which kind of runner. The controller accepts only runs of `vol-run.yml` at a commit of our `main`
(section 5.3) on a GitHub-hosted runner, and `vol-run.yml` builds the engine from the source commit
pinned in the campaign. A volunteer who changes anything in the fork produces a commit outside our
`main` and is refused. So a run is as trustworthy as our own Actions runs; no quorum, no account age.

## 1. Words

- **part**: one call `check42 N R` (native). Its record is `{N, R, P, exit, stdout, stderr}`, as now.
- **work unit (WU)**: the parts `wu_parts(c, wu)` of a campaign (8 parts for N36-pilot), as now.
- **fork**: a public fork of `srinjoysom11/-K-NOT_THEORY` with the App installed on it.
- **assignment**: the controller's record that fork F computes WUs [w1, ...]: `{id, campaign, fork,
  wus, state, created, deadline, run_id, attempts}`. `id` is a random 128-bit hex string.
- **controller**: the Cloudflare Worker `research/exact/volunteer/controller/` (new).
- **trusted part**: a part recorded in `trusted.ndjson` of the ledger (today only audits write it).

## 2. Components and files

| File (new unless noted) | What it is |
|---|---|
| `.github/workflows/vol-run.yml` | Runs in forks. Build job, matrix compute jobs, collect-and-sign job. |
| `.github/workflows/vol-collect.yml` | Runs in our repository. Verifies one run and writes the ledger. |
| `research/exact/volunteer/controller/worker.mjs` | The controller (Cloudflare Worker, ES module). |
| `research/exact/volunteer/controller/schema.sql` | D1 tables. |
| `research/exact/volunteer/controller/wrangler.toml` | Worker config (cron, D1 binding). No secrets. |
| `research/exact/volunteer/controller/worker.test.mjs` | Node tests with a fake `fetch`, fake D1. |
| `research/exact/volunteer/controller/SETUP.md` | Step-by-step setup for the owner (section 9). |
| `research/exact/volunteer/py/volunteer/attest.py` | Verification logic for `vol-collect` (pure, tested). |
| `research/exact/volunteer/py/tests/test_attest.py` | Its tests. |
| `research/exact/volunteer/py/volunteer/ledger.py` (changed) | `append_trusted` gains provenance fields. |
| `research/exact/volunteer/web/` (changed) | The page becomes the live board (section 7). |
| `research/exact/volunteer/README.md` (changed) | Describes the flow. |

Do not change `research/exact/lean44` (other work is in progress there), `L42/Split.lean` or
`L42Check.lean`.

## 3. Campaign file additions

`campaign.json` gains:

```json
"runner": {
  "source_commit": "<40-hex commit of our main>",   // lean44 sources check42 is built from
  "min_commit": "<40-hex commit of our main>",      // oldest vol-run.yml still trusted (see 5, step 4)
  "max_jobs": 20,                                    // matrix width per run
  "assignment_wus": 8,                               // WUs per assignment (8 x 8 = 64 parts)
  "deadline_hours": 6,
  "parts_per_job": 4,                                // optional: parts side by side in one job (4.2)
  "check42": {"url": "<release asset of our repository>", "sha256": "<64 hex>"}  // optional (4.1)
}
```

Campaigns for prime target knots use the plane test (`P = 1`, rcPlane); its Lemma 3 is proved in
the paper text but not in Lean. Composite targets (names containing `#`, such as `3_1#3_1`) keep
`P = 0`, and `campaign.py` refuses `P = 1` when any target name contains `#`. So the prime and the
composite targets of one length are run as two campaigns. `vol-run.yml` passes `P` through to
`check42` (a final argument `1`).

`campaign.py` validates it when present (40-hex commits, 1 <= max_jobs <= 20, assignment_wus >= 1,
1 <= deadline_hours <= 24, 1 <= parts_per_job <= 8, and `check42.url` a release asset
`https://github.com/<repo>/releases/download/<tag>/<file>` of the campaign's own repository with
`check42.sha256` 64 hex). Old campaigns without `runner` stay valid.

## 4. `vol-run.yml` (runs in the fork)

Trigger: `workflow_dispatch` only, inputs (all strings, validated in the first step with a regex;
never interpolated into a shell command directly, pass them through `env:`):

- `assignment` (32 hex), `campaign` (`^[A-Za-z0-9-]{1,40}$`), `wus` (`^[0-9]+(,[0-9]+){0,63}$`),
  `controller` (`^https://[a-z0-9.-]+(/[a-z0-9/_-]*)?$`).

`run-name: knot ${{ inputs.assignment }}`, so the controller finds the run by name.

Permissions: `contents: read`, `id-token: write`, `attestations: write`, `actions: read`. Nothing else.

Jobs:

1. **build** (ubuntu-latest). When the campaign pins a binary (4.1), download it and check its sha256;
   otherwise install Lean 4.25.2 with the digest check already used in
   `vol-audit.yml`; check out *our* repository `srinjoysom11/-K-NOT_THEORY` at
   `campaign.runner.source_commit` (read the campaign from the `vol/ledger` branch of our repository,
   raw URL, and check the commit is 40 hex) into `src/`; `lake build check42` in `src/research/exact/lean44/ci`;
   upload the binary as artifact `check42` with its sha256 in `check42.sha256`; output the list of
   parts (from campaign `M`, `wu_size` and the input WUs, computed by a short Python script with
   `-I`) as a JSON matrix. Post `{"assignment", "event": "built"}` to the controller (step 4.5).
2. **part** (matrix over bins of parts, see 4.2; `max-parallel: campaign.runner.max_jobs`, `fail-fast: false`,
   `timeout-minutes: 340`): download `check42`, verify its sha256, run `check42 N R` (plus `1` when
   `P` is 1, exactly as `run_node.mjs` does), store `{N, R, P, exit, stdout, stderr}` as JSON in
   `part-R.json` of artifact `parts-<job index>`. Post `started` and `done` (with seconds and node count) to the controller.
3. **result** (needs part, `if: always()`): download all `parts-*`, build `result.json`:
   ```json
   {"v": 1, "campaign": "...", "assignment": "...", "fork": "${{ github.repository }}",
    "run_id": "...", "source_commit": "...", "check42_sha256": "...",
    "wus": [..], "parts": [{N, R, P, exit, stdout, stderr}, ...]}   // parts sorted by R
   ```
   Missing parts are left out (the collector then treats their WUs as unfinished). Sign it with
   `actions/attest-build-provenance` (subject-path `result.json`) and upload `result.json` as
   artifact `result`. Post `finished` to the controller.

### 4.1 The binary is built once (speed change, 2026-12-03)

**The problem.** Each fork built `check42` from source in every run: installing Lean and running
`lake build` cost 3 to 10 minutes, often more than the parts themselves.

**The change.** `vol-build.yml`, in our repository, builds `check42` once from a commit of `main`
(input `source_commit`; the workflow checks that the commit is on `main`). It signs the binary with
`actions/attest-build-provenance` and publishes it as the release `check42-<first 12 digits>`, with
the asset of the same name and its `.sha256`. An existing tag is never overwritten. The run's summary
prints the `check42` block to paste into the campaign. When the campaign has `runner.check42`,
`vol-run`'s build job downloads that asset instead of building, and stops unless its sha256 is the
pinned one. Without the block, the fork builds as before.

**Why this is stronger trust, not weaker.** `vol-collect` refuses a result whose `check42_sha256`
differs from the pinned one. Before, the hash in a result was only recorded, and two forks could
have run binaries that differ (`-march=native` on different CPUs). Now every accepted part was
computed by the same bytes, and those bytes are signed by our own repository's workflow.

**Portable code.** The forks run on hosted runners with different CPUs, so `vol-build` replaces
`-march=native` in `lakefile.toml` by `-march=x86-64-v2` (SSE4.2 and POPCNT, which every hosted
runner has). This is the only change to the sources of the commit, and the workflow prints the diff.
`lean44` itself is not changed. Checked on 2026-12-03: the `x86-64-v2` binary and the native one print
byte-identical output (stdout and stderr) for 8 parts (n = 26, parts 0-3; n = 28, parts 0-1; and
n = 26 and 28 part 0 with the plane test), and take the same time (25 s for n = 28, part 0).

### 4.2 Several parts per job (speed change, 2026-12-03)

**The problem.** One job ran one part. `check42` uses one core, and a hosted Linux runner has 4, so
three quarters of each runner was idle, and each job paid 20 to 40 seconds of start-up.

**The change.** The build job deals the parts into bins of `runner.parts_per_job` (default 4)
round-robin: bin i holds the parts i, i + b, i + 2b, ..., where b is the number of bins. Neighbouring
parts tend to cost alike, so this spreads the costly ones. The matrix is over the bins. A part job
runs the parts of its bin side by side, at most one per core (`nproc`), and uploads artifact
`parts-<job index>` with one `part-R.json` per part. Progress is still posted per part. The result job
reads `parts-*/part-*.json`; `result.json` is unchanged. One part takes about 22 MB of memory (measured
at n = 28), so four at once fit easily in the runner's 16 GB.

**Not done: largest first.** Packing the costliest parts first needs a cost estimate per part. The
controller records the seconds of every finished part, so a later campaign could use them.

### 4.3 Larger assignments (speed change, 2026-12-03)

The recommended `assignment_wus` is now 8 (was 3): 64 parts, which is 16 jobs of 4. With 3, the fixed
cost of a run (the build job, the result job, the collect) was larger than the compute. The
operator's cap is still `min(floor(256 / wu_size), 64)`.

### 4.5 Live progress

Each job calls the controller at `POST {controller}/progress` with a GitHub OIDC token
(`core.getIDToken` equivalent: `curl` with `ACTIONS_ID_TOKEN_REQUEST_URL` and
`ACTIONS_ID_TOKEN_REQUEST_TOKEN`, audience `knot-controller`) as `Authorization: Bearer`, and a JSON
body `{assignment, event, R?, seconds?, nodes?}`. A failed call never fails the job (`|| true`, 10 s
timeout). Progress is display only; it is never evidence.

## 5. `vol-collect.yml` and `attest.py` (our repository)

Trigger: `workflow_dispatch` with inputs `fork` (`^[A-Za-z0-9-]{1,39}/[A-Za-z0-9._-]{1,100}$`),
`run_id` (digits), `assignment` (32 hex), `wus` (the assigned work units, comma separated; the collector
refuses a result with other work units). Started by the controller (section 6.4). Concurrency group
`vol-collect-<assignment>` (see section 12).

Steps:

1. Mint an installation token for the fork with `actions/create-github-app-token`
   (`app-id: ${{ vars.VOL_APP_ID }}`, `private-key: ${{ secrets.VOL_APP_KEY }}`,
   `owner` and `repositories` from the fork input), permission actions:read.
2. Download artifact `result` of `run_id` from the fork (REST: list run artifacts, download zip).
   Refuse if larger than 64 MiB.
3. `gh attestation verify result.json --repo <fork> --signer-workflow
   <fork>/.github/workflows/vol-run.yml --deny-self-hosted-runners --format json` and save the output
   and the bundle.
4. Run `python3 -I -m volunteer attest-collect ...` (new CLI command over `attest.py`) which checks,
   and refuses the whole result on any failure:
   - the verified certificate's source repository is `<fork>`, its workflow path is
     `.github/workflows/vol-run.yml`, its runner environment is `github-hosted`, its run ID is
     `run_id`;
   - its source commit S is an ancestor of our `main`: `GET /repos/srinjoysom11/-K-NOT_THEORY/compare/S...main`
     returns `status` `behind` or `identical`; and S is not older than `runner.min_commit`:
     `compare/<min_commit>...S` returns `ahead` or `identical`. (Without the second test, a volunteer could
     pin the fork to an early, buggy `vol-run.yml`.) (Do not test "the commit exists in our repository":
     GitHub serves fork commits under the parent's URL too.)
   - `result.json` fields: `v == 1`, `campaign` equals the campaign, `assignment` and `fork` equal
     the inputs, `source_commit` equals `campaign.runner.source_commit`, and every part's
     `(N, P, R)` matches the campaign and lies in the WUs of the assignment;
   - every part passes `checks.check_part` (the existing format checks of a part).
5. For every WU of the assignment whose parts are all present and checked: append each part's
   canon to `trusted.ndjson` with provenance `{how: "attested", fork, run_id, assignment,
   source_commit, check42_sha256, attestation: <bundle sha256>}`; store the bundle as
   `ledger/<campaign>/attestations/<bundle sha256>.json`; credit the fork owner (a new file
   `credit.ndjson`: `{wu, account, run_id, time}`), then run the existing `transition` so
   `status.json` is regenerated. If a trusted canon for that R already exists and differs, do not
   overwrite: append to `conflicts.ndjson` and mark the WU disputed (transition reads it).
6. Commit to `vol/ledger` and push. Post the outcome (`accepted` with WUs, or `refused` with the
   reason) to the controller (`POST /collected`, authenticated with the shared secret
   `VOL_CONTROLLER_TOKEN`).

`transition.decide` gains: credit from `credit.ndjson` merged into `status.credit`; WUs listed in
`conflicts.ndjson` are `disputed`. All existing tests must keep passing.

## 6. The controller (Cloudflare Worker + D1)

### 6.1 Secrets and bindings (none in the repository)

`APP_ID`, `APP_PRIVATE_KEY` (PKCS#8 PEM, see SETUP), `WEBHOOK_SECRET`, `COLLECTOR_TOKEN` (equals the
repository secret `VOL_CONTROLLER_TOKEN`), `REPO` = `srinjoysom11/-K-NOT_THEORY`, `CAMPAIGN_URL`
(raw URL of the campaign on `vol/ledger`), `STATUS_URL`, D1 binding `DB`, cron `*/30 * * * *`.

### 6.2 Tables (`schema.sql`)

- `forks(installation_id INTEGER PRIMARY KEY, repo TEXT UNIQUE, owner TEXT, state TEXT, budget_runs_per_day INTEGER, suspended_reason TEXT, created TEXT)`
  `state`: `active`, `paused`, `suspended`, `removed`.
- `assignments(id TEXT PRIMARY KEY, campaign TEXT, repo TEXT, wus TEXT, state TEXT, created TEXT, deadline TEXT, run_id INTEGER, attempts INTEGER, outcome TEXT)`
  `state`: `dispatched`, `running`, `collecting`, `done`, `failed`, `expired`.
- `progress(assignment TEXT, R INTEGER, state TEXT, seconds REAL, nodes INTEGER, updated TEXT, PRIMARY KEY(assignment, R))`
- `events(t TEXT, kind TEXT, detail TEXT)` (last 1000 kept; shown on the page).

### 6.3 Endpoints

- `POST /webhook`: GitHub App webhooks. Verify `X-Hub-Signature-256` (HMAC-SHA256 with
  `WEBHOOK_SECRET`, constant-time compare) before parsing. Handle:
  - `installation` / `installation_repositories`: record forks. Accept a repository only if it is a
    fork whose parent is `REPO` (`GET /repos/{repo}` with an installation token: `fork == true`,
    `parent.full_name == REPO`) and public. An installation that covers more than one repository:
    use the first fork found, mark it, and list the others as ignored in `events`. `deleted` or
    removal: state `removed`, its live assignments go back to the pool.
  - `workflow_run` (`action: requested|in_progress|completed`) for workflow path
    `.github/workflows/vol-run.yml`: match the run to the assignment by `run_name` = `knot <id>` and
    the repository; store `run_id`; on `completed` set state `collecting` and dispatch
    `vol-collect.yml` in `REPO` (installation token of our own repository, actions:write) with
    `{fork, run_id, assignment}`.
  - `workflow_job`: update a job counter for the page.
- `POST /progress`: verify the GitHub OIDC JWT: RS256 signature against the JWKS at
  `https://token.actions.githubusercontent.com/.well-known/jwks` (cache 1 hour), `iss`
  `https://token.actions.githubusercontent.com`, `aud` `knot-controller`, not expired,
  `repository` equals the assignment's repo, `workflow_ref` starts with
  `<repo>/.github/workflows/vol-run.yml@`, `runner_environment` `github-hosted`. Then upsert progress.
  Rate limit: 600 requests per assignment.
- `POST /collected` (bearer `COLLECTOR_TOKEN`): set the assignment to `done` or `failed` with the
  outcome; a refused result suspends the fork (`suspended_reason`) and its WUs return to the pool.
- `GET /status` (public, CORS `*`, cached 15 s): `{campaign, forks: [{owner, repo, state}],
  assignments: [{id, owner, wus, state, created, parts: {R: {state, seconds, nodes}}}], events,
  totals}`. No tokens, no installation ids.

### 6.4 Scheduling (cron, and after every `completed`)

1. Fetch campaign and status. `pool` = `status.need0` (then `need1`, then `disputed` are not
   assigned: attested results settle WUs directly, and disputed ones need the owner).
2. Remove WUs in live assignments (`dispatched`, `running`, `collecting`). Partition is disjoint:
   a WU is in at most one live assignment. The table `live_wus(campaign, wu, assignment, PRIMARY KEY(campaign, wu))`
   enforces it: the assignment row and its `live_wus` rows are inserted in one `DB.batch`, so a duplicate WU
   makes the whole batch fail (the pass then skips or retries). Rows are deleted when the assignment ends.
3. Expire assignments past `deadline` (state `expired`, WUs return to the pool; if the run still
   exists, cancel it with `POST .../actions/runs/{id}/cancel`).
4. For each `active` fork with no live assignment and under its daily budget, in order of least
   recently served: take `assignment_wus` WUs from the pool (lowest WU first, so the campaign fills
   in order), insert the assignment, dispatch `vol-run.yml` on the fork's default branch with
   inputs `{assignment, campaign, wus, controller}`. A dispatch error: fork `paused` with the reason
   (e.g. Actions disabled), WUs back to the pool.
5. Log what was done to `events`.

### 6.5 GitHub App authentication

App JWT: RS256 over `{iat: now-60, exp: now+540, iss: APP_ID}` with WebCrypto
(`RSASSA-PKCS1-v1_5`, SHA-256, key imported from PKCS#8). Installation tokens:
`POST /app/installations/{id}/access_tokens`, cached until 5 minutes before expiry. Our own
repository's installation id is looked up once (`GET /repos/{REPO}/installation`).

## 7. The page `/compute/`

**What it is for.** A volunteer should see, live, what their fork is doing for the search: which run, at
which stage, which parts, how long each has run, and what that part is. It must stay cheap: the page is
static (GitHub Pages) and reads only `/status` of the controller and the campaign's `status.json`.

**Cost.** `/status` every 15 s and `status.json` every 3 minutes, only while the tab is visible (and
at once when it becomes visible). The controller keeps its `/status` answer 15 s, so any number of
visitors cost about one database read every 15 s. Everything that moves between two polls (clocks,
relative times, the motion of the cars) is computed in the browser from the times in
the last answer. Avatars come from `github.com/<owner>.png`, not from us.

**Design.** The whole search is one race circuit in daylight, and the page is its live broadcast (direction in
`.impeccable/surfaces/web-index-html.md`, system in `DESIGN.md`, product facts in `PRODUCT.md`). Typeface Mona Sans
(OFL, self-hosted in `web/fonts/`). The page has two parts: the race, and the three steps to join.

**What is measured and what is a show.** The paint on the track is the progress: task 0 at the start line, white for
verified, a fork's colour for what its run has reported, a pale tint for the rest of its slice. The percentage of a driver
is the reported share of its own slice, never an estimate. The laps are a show: the pace of a car follows the measured
node rate of its run (softened, so that a lap takes 11 to 20 s), and the page says so.

1. **The drivers.** One row per live run. A click opens the facts of the run and keeps the camera on that car.
2. **The broadcast** (`js/director.js`). By itself it goes from the whole track to a chase, on board with the same car, to
   a duel when two cars are close, and on to the car that has waited longest. One camera does it all and never cuts. The
   visitor can follow one car (a click on it or on its driver; again to let go). The picture cannot be dragged or zoomed.
   Controls: SD or HD (a slow device starts in HD and is moved to SD unless the visitor chose), and full screen.
3. **The circuit** (`js/track.js`) is a trefoil knot: it crosses itself three times, over and under in turn, on floating
   roads. `tests/track.test.mjs` proves it. With live runs in several campaigns the page reads the `status.json` of each,
   and the track shows one campaign at a time (`js/paint.js`).
4. **The scene** (`js/scene.js`, `js/cockpit.js`): plain WebGL 2, no library. Boards, gantries, the words on the road and
   two banners in the sky carry the live figures (`boards` in `js/talk.js`). The steering wheel shows the node rate, the
   share, and one light per VM. Without WebGL 2 a flat map stands in.
5. **Shenanigans.** Nothing needs a click, and not everything is on at once.
   - `js/shenanigans.js`: more toys than places. `recast` deals them anew, with new signs for the fans, whenever the camera
     is far away. A new toy needs an entry in `SPOTTED` (`js/script.js`). Models are in `js/shapes.js`.
   - `js/acts.js`: cutscenes, dealt from a shuffled deck about every half minute. Each has a cast, a choreography, a camera,
     and dialogue in `SCENES` (`js/script.js`) that sets its length. The tests play every one from start to end.
   - `js/moods.js`: weather and light. In HD the land changes with it, from above too (`js/terrain.js`: fields, lakes, a river
     that passes only under raised road). In SD the view from far above stays plain.
   - `js/crash.js`: collisions. Cars, the cast of a cutscene and loose things (`js/strays.js`) are solid; trees, boards,
     gantries, signs and bridges break into their parts and mend after about ten seconds. The race is not disturbed: a car
     that is hit returns to its place on the track, and cars jump over a hole in a bridge.
   **Subtitles**: two commentators, Al (white) and Polly (yellow). `js/script.js` holds what they know by heart, with stories in
   instalments (the place is remembered in the browser) and bets on real overtakes. `js/talk.js` holds the lines with live
   figures; whatever they state about the search comes from `/status` and the ledger.
6. **Join in three steps**, with the username field (remembered in the browser) and the state of that fork with what to
   do (`need`: `actions`, `sync`, `own`, `resume`, or suspended).

A poll that fails keeps the last answer on screen ("Reconnecting"); after four in a row the page says that the controller
is not reachable and shows the ledger alone. With reduced motion nothing laps or cuts by itself.

`web/tests/track.test.mjs` (`node --test`) checks the circuit, the race and the lines. `web/tests/e2e.cjs` serves fixtures and
checks the page: both campaign modes, every fork state, two campaigns at once, a controller that does not answer, no WebGL,
reduced motion, and phone-sized windows.

## 8. Tests that must pass before handing over

- `node --test research/exact/volunteer/controller/worker.test.mjs`: webhook signature (good, bad,
  missing), fork acceptance (fork of REPO, not a fork, fork of another repo, private), disjoint
  partition under two concurrent cron runs, deadline expiry, dispatch error pauses the fork, OIDC
  JWT checks (good token signed with a test key and a fake JWKS; wrong aud, wrong repo, wrong
  workflow, self-hosted, expired), `/status` has no secrets.
- `python3 -m pytest research/exact/volunteer/py/tests`: all existing tests plus `test_attest.py`
  (accept a good result; refuse: wrong workflow path, self-hosted, commit not an ancestor
  (status `diverged` and `ahead`), wrong source_commit, part outside the assignment, wrong N or P,
  bad part format, conflict with an existing trusted canon goes to `conflicts.ndjson`).
- `actionlint` on the two new workflows if it can be installed; otherwise a YAML parse.
- The page test of section 7.

## 9. SETUP.md (what the owner does once)

Write it as numbered steps someone can follow on a phone:
1. Create the GitHub App "PanDMONium": no callback, webhook URL = the Worker URL +
   `/webhook`, a random webhook secret; repository permissions Actions read and write, Metadata
   read; subscribe to events Workflow run, Workflow job; installable by any account. Generate a
   private key; convert it to PKCS#8 (`openssl pkcs8 -topk8 -nocrypt -in key.pem -out key8.pem`, or
   tell the owner to send it through the Worker dashboard if no terminal is available: document both).
2. Install the App on `srinjoysom11/-K-NOT_THEORY` (only that repository).
3. Cloudflare: create D1 database `knot-controller`, run `schema.sql` in its console, create the
   Worker `knot-controller` from `worker.mjs`, bind `DB`, add the secrets of 6.1, add the cron.
4. Repository settings: variable `VOL_APP_ID`, secrets `VOL_APP_KEY` (the PEM) and
   `VOL_CONTROLLER_TOKEN`.
5. Put `campaign.runner` in the campaign on `vol/ledger` (with `source_commit` = current `main`).
6. Test with your own fork: install the App on it, run the Worker's cron by hand (dashboard
   "Trigger"), watch `/compute/`.

## 10. Security rules

- Workflow inputs only through `env:` and validated; no `${{ }}` inside `run:` scripts except
  `env` mapping. `vol-collect` never checks out or executes anything from the fork; it reads one
  JSON file and verifies it.
- Python that reads downloaded files runs with `-I`; zips are extracted into a new empty directory
  and only `result.json` is read.
- The controller never trusts the webhook body before the HMAC check, never logs tokens, and
  `/status` exposes only public facts (owners and repos are public anyway).
- A result is evidence only through `vol-collect`; the controller's state is a schedule, not a
  record. If the controller is compromised, the worst case is wasted runs, not wrong results.

## 11. Order of work and commits

1. `attest.py` + tests, ledger and transition changes + tests. Commit.
2. `vol-run.yml` and `vol-collect.yml`. Commit.
3. Controller + tests + SETUP.md. Commit.
4. Page + its test, README. Commit.
Each commit: `git -c user.name=chai314 -c user.email=chai.piequals3@gmail.com commit`, no
attribution lines. Do not push; the integrating session reviews and pushes.

## 12. Deviations (what the implementation does differently, and why)

- **`min_commit`.** Added to `campaign.runner` after review (section 3 and 5). Without it, any old commit of
  `main` would pass the ancestor test.
- **`live_wus`.** The disjointness check is a table with a primary key (section 6.4), not a check before the
  insert, because a cron pass and a webhook pass can run at the same time. The database also has a unique
  index that allows one live assignment per fork. The table `accepted(campaign, wu)` holds the work units that
  `/collected` reported as accepted (only those, not the whole assignment). The scheduler does not give them out
  while `status.json`, which can lag behind the ledger by minutes, still lists them as open; a row is dropped when
  `status.json` stops listing it. This replaces the old 10-minute `DONE_GRACE`.
- **Bundle.** The attestation bundle that is stored comes from the output of `gh attestation verify --format json`
  (`attestation.bundle`), so no second download is needed. It is named by the sha256 of its JSON with sorted keys.
- **Python path.** `python3 -I` ignores the current directory and `PYTHONPATH`, so the workflows run the package
  through `python3 -I py/vol_cli.py ...`, which adds its own directory to `sys.path`. The code is taken from `main`; the ledger and the campaign from `vol/ledger`.
- **Compare calls.** The workflow makes the two compare calls and gives their `status` to `attest-collect`
  (`--compare`, `--compare-min`). A failed call (not a 404) is our error, not a refusal: the outcome has
  `status: error`, the fork is not suspended, and its work units return to the pool.
- **Parts that failed.** `vol-run.yml` leaves out parts with a non-zero exit status, so their work units are
  unfinished. `check_part` would refuse the whole file otherwise. A run with no `result` artifact is also our
  error, not a refusal.
- **Outcome of `/collected`.** Body `{assignment, status: accepted|refused|error, reason, wus_accepted,
  wus_unfinished, wus_disputed}`. Only `refused` suspends the fork.
- **Controller settings.** `APP_ID` and `CONTROLLER_URL` are plain variables (they are not secrets); the repository
  variable `VOL_CONTROLLER_URL` tells `vol-collect` where to report. `APP_PRIVATE_KEY` may be PKCS#1 or PKCS#8:
  the Worker wraps PKCS#1 itself.
- **Added columns.** `forks.default_branch` and `forks.updated`, `assignments.finished` and `assignments.requests`,
  and the table `jobs`. A paused fork is made active again after 6 hours.
- **Page.** The controller URL and the App slug are constants in `web/js/config.js`.
- **Names.** The App is called PanDMONium (fallback PanDMONium Runner), the Worker `pandmonium-controller`, the
  database `pandmonium`.
- **Prime and composite targets.** `P = 1` is refused when a target name contains `#` (section 3).

**Audit fixes (added after review).**

- **Transition in `vol-collect`.** `attest-collect` writes the ledger rows only. A separate step runs `transition`
  (`transition.decide_ledger`, with credit and conflicts; the CLI uses the same helper), and one
  commit holds the rows, `state.json` and `status.json`. Without it the scheduler would see stale open work units.
- **Concurrency and push.** The shared group `vol-ledger` keeps one pending run and cancels the others, so
  `vol-collect` uses a group per assignment. `py/push_ledger.sh` pushes; if the push is refused it fetches, puts
  the commit on the new tip (ndjson files merge by union, set in `.git/info/attributes`), runs the transition again
  and retries. If the push never succeeds the job fails, and the controller gets `error`, not `accepted`.
  `vol-audit` still uses the group `vol-ledger` and a plain push; it is not changed here.
- **Collect that never answers.** The table `collecting(assignment, since, dispatches)`. After 20 minutes without
  an answer the scheduler starts `vol-collect` again, at most twice; then the assignment fails with "collect did not
  finish" and its work units are free.
- **Assigned work units.** The controller passes `wus` to `vol-collect`; `attest.collect` refuses (bad content) a
  result whose work units are not a subset.
- **Stale forks.** If the signed commit is not between `min_commit` and `main` (diverged, behind, not found),
  `attest.py` gives an error of kind `stale` (exit 4, `kind: stale` in the outcome), not a refusal. `/collected`
  then sets the fork to `needs_sync`. Only a bad attestation or bad content suspends a fork. The scheduler's
  recheck compares the fork with `min_commit` only, so a fork that has its own commits and is "ahead" of it
  becomes active again at the next pass; its daily budget limits how often this repeats.
- **Stuck states.** A `dispatched` assignment older than 30 minutes expires and its fork is paused ("the run did
  not start"). A `running` one older than 30 minutes is polled once per pass (`GET /repos/{fork}/actions/runs/{id}`);
  `completed` is handled as the webhook would. A dispatch that fails with a 5xx is tried once more before the fork
  is paused.
- **Abuse limits.** A forced refetch of the GitHub JWKS and of the Access keys happens at most once per 60 s.
  `last_webhook` is written at most once a minute. A `workflow_job` is stored only when its `run_id` is the
  assignment's run (no fallback to the latest assignment of the repository). The admin limit for
  `assignment_wus` is `min(floor(256 / wu_size), 64)` for the active campaign, and `deadline_hours` is at most
  24. The scheduler applies the same two caps to stored values.
- **Inputs.** The input checks of `vol-run` and `vol-collect` use `[[ =~ ]]` and refuse a newline first (`grep -Eq`
  passed when one line matched). `vol-run` stops when `sha256sum -c` fails. `vol-collect` asks for the artifact
  with `?name=result&per_page=100` (the API name filter) and uses sparse checkouts.
- **Event passes.** A pass started by a webhook (a new fork, a finished run) respects the operator's pause, like the
  cron. Before, only the cron did.
- **`/status`.** Every live assignment plus the 20 latest finished ones; progress and jobs are read with one query
  each (7 database reads in all). The answer is kept 15 s in the isolate memory and in `caches.default` (the Cache
  API does nothing on `workers.dev`, so the memory copy is the one that counts there). The page polls only while the
  tab is visible and at once when it becomes visible. Progress and job rows of assignments that ended more than 7
  days ago are deleted once a day by the cron.
- **Interval.** The default scheduler interval is 5 minutes (was 30). The scheduler also runs when a fork registers.
- **Existing databases.** Run `schema.sql` again: it adds the tables `accepted` and `collecting`.

**Control panel (added after the build).** The Worker serves an operator panel at `/admin`
(`controller/admin.mjs`, `controller/admin_page.mjs`). Cloudflare Access does the login; the Worker
also verifies the Access token (team keys, audience, expiry, `ADMIN_EMAILS`) and needs the header
`X-Admin: 1` on every API call, so another site cannot act for a logged-in operator. The panel runs a
setup self-check (one line per step of `controller/SETUP.md`), and sets `paused`, the interval, the
campaign and the assignment size in a new `settings` table. The cron is a 5-minute tick; the scheduler
runs at the panel's interval. Manual commands: run the scheduler, dispatch to one fork, pause, resume,
suspend, budget, check a fork, cancel an assignment, collect again. `dist/pandmonium-worker.mjs` is
the one-file bundle for the dashboard editor (`node controller/bundle.mjs`).

**Comforts (added after the build).** Fork state `needs_sync`: before an assignment the scheduler
compares the fork's default branch with `runner.min_commit` (compare API, through the fork's
installation) and gives no work to an older fork; it is checked again at every pass. `/status` gives
each fork a `need` (`sync`, `actions` or null), the work units accepted in the last day and the
estimated hours left, and the scheduler interval. The page shows "Your fork" for the name typed in
step 02 (remembered in the browser), and thanks the volunteer after install (`?installed=1`, the App's
Setup URL). Alerts go to `ALERT_WEBHOOK` (Discord or Slack), at most one per kind every 15 minutes.
The panel adds campaign pace, 7-day fork records, a test alert, and webhook redelivery.

**Removal of the browser flow (2026-12-03).** The WebAssembly engine (`engine/`, `vol-engine.yml`), the sign-in
Worker (`auth-worker/`), the browser page code (`web/archive/` and the browser modules of `web/js/`), the sealed-file
intake (`intake.py`, `crypto.py`, `run_intake.py`, `vol-intake.yml`, `spec/vectors/`) and the plans
`PLAN_VOLUNTEER.md` and `PLAN_WASM_CODING.md` were deleted. `campaign-new` now reads the targets from
`L42/Targets.lean` and makes no key pair; `engine` and `public_key` are optional in campaign files, so the existing
campaigns still load. The ledger files that the browser flow wrote (`results.ndjson`, `blobs/`) are still read by
the transition, so nothing already recorded is lost.

**After the removal: the rest of the open list.**

- **Own commits.** Before work is given, the scheduler also asks our repository to compare `main` with the fork's
  branch (`GET /repos/{REPO}/compare/main...{owner}:{branch}`). Unless the answer is `behind` or `identical`, the
  fork has commits of its own; it is held as `needs_sync` with `need = own`, and the page tells its owner to press
  "Sync fork", then "Discard commits". When GitHub cannot answer, the fork gets work and vol-collect still checks.
- **Pause by the volunteer.** A volunteer pauses by disabling the vol-run workflow in the fork. Before work is
  given, the scheduler reads the workflow's state; `disabled_manually` makes the fork `owner_paused` (`need =
  resume`), checked again at every pass; enabling the workflow resumes it. Nothing new is installed or stored.
- **Costliest parts first.** The controller sends vol-run an optional input `order`: the parts, costliest first. A
  part's cost is estimated by the time of the finished part of the same campaign nearest to it in R (no part is run
  twice, so its own time is never known in advance); with fewer than 4 known times no order is sent. vol-run deals
  the ordered parts into its bins in a snake (0..b-1, then b-1..0), and refuses an order that is not exactly the
  parts of the work units. Whether nearby parts really cost alike is not measured yet; the first campaign's
  progress rows will tell.
- **vol-audit** uses `push_ledger.sh` and its own concurrency group, like vol-collect, so the two never lose each
  other's lines.

### 6.6 Campaign files from the panel, the dry run, the badge

- **`vol-campaign.yml`** (in our repository, `workflow_dispatch`, one JSON input `spec`) makes a campaign
  (`{"action": "new", "id", "N", "P", "wu_size", "source_commit", ...}`) or changes its runner block
  (`{"action": "update", "id", "min_commit" | "source_commit" | "check42_url" + "check42_sha256" |
  "assignment_wus" | ... | "open"}`). Every field is checked by name, type and range before it reaches the CLI
  (`campaign-new`, `campaign-update`), the CLI validates the file again, the transition writes `status.json`, and
  `push_ledger.sh` pushes. A new `source_commit` drops a pinned check42 of another commit.
- **The panel** starts it (command `campaign`; the value `"main"` for a commit is replaced by the commit of main):
  "Move min_commit to main", "Pin check42", "Open", "Close", "New campaign", and "Make the dry-run campaign".
- **Dry run.** Command `dryrun`: work unit 0 of the campaign `DRYRUN-N24` (N = 24, one part, about a minute of
  compute) goes to one chosen fork, even if that work unit is done already, through the normal path: dispatch,
  check42, run, attestation, vol-collect, ledger. It tests the whole chain for a new fork or after a change.
- **Badge.** `GET /badge/<owner>.svg` answers a small SVG with the work units recorded for that account in the
  current campaign's `status.json` (read at most every 10 minutes; cached an hour by browsers and GitHub).
- **`/status`** also gives `info` (the campaign's id, N, P, M, work-unit size and tested targets, read at most every
  10 minutes) and, per assignment, `repo`, `campaign`, `run_id`, `finished`, and per part `since` (when it last
  changed state).

### Range mode: who runs which task

Code: `controller/lib/alloc.mjs` (arithmetic), `controller/handlers/pool.mjs` (database), `claim` in
`controller/handlers/callbacks.mjs`, `newRangeRun` in `controller/handlers/scheduler.mjs`, the lanes in `vol-run.yml`.

- **Assignment.** `wus` lists the ranges in hand-out order; the first `claim_cursor` tasks are with the VMs, the
  others wait. A new run gets one task per lane, 80 at most. Only what was handed out may be collected.
- **Claim.** A VM asks with `POST /claim` for its four lanes (one per core) and shares the tasks between them. It gets half
  of an even share of all waiting tasks, at least a minute and normally at most an hour of work at the measured speed.
  If no speed is known, it gets an eighth of a share and ten minutes. What is not done after `limit` seconds it gives back
  with the next claim. No constant depends on the size of the campaign or on the binary.
- **Daily limits.** The Worker counts the D1 rows it is billed and its requests (`lib/quota.mjs`). In any six hours, claims
  may use what is left of 40% of a day's limit, so they grow longer as the budget shrinks, up to the rest of the run.
  `/status` tells the page to ask less often (`poll_s`) from 40% on. D1 bills one written row for each index that has a
  column of the `SET` list, changed or not: a claim must not set `state` or `run_id` unless they change.
- **Database closed.** The VM keeps the tasks it has (the answer says `unchanged`, or it is Cloudflare's 429), goes on
  with them and asks again every five minutes. A run that ends meanwhile is collected later, also after its deadline.
- **Taking over.** A run without waiting tasks takes free ones, else half of what waits in the run where most waits.
- **Lost answers.** Each request has a nonce; the last answer to each VM is kept (table `jobs`) and repeated.
- **Atomicity.** Tasks move between runs in one D1 batch that first replaces a random token (`alloc:<campaign>`).
  If another request changed it since the rows were read, the batch changes nothing and is planned again. No lock.
- **States.** `draining`: the run found nothing to claim, or its time is over; its last tasks are ending. A draining
  or collecting run does not keep its fork from the next one. The next one uses 19 VMs, because the result job of the
  earlier run needs one of the 20 jobs an account can run. A run of the main repository leaves two more free, for
  vol-collect and vol-audit.
- **Collect.** If GitHub does not start vol-collect, or it reports an error of its own, it is tried again (three
  reported errors end it). `deadline_hours` is at least 8 in range mode and does not apply while collecting.
- **Older vol-run.yml.** One claimer per lane, or per VM without nonce: still served. A run whose `built` message got no answer
  does not claim; it works through its first tasks only.

`node controller/sim.mjs` runs a simulated fleet against the Worker code.

### Range audit

Every night `vol-audit.yml` runs recorded chunks again (`py/volunteer/range_audit.py`): sealed and unsealed rows of all
open range campaigns whose `u2rs_sha256` is the pinned one. The binary is built in the job from `runner.source_commit`
with `RUSTFLAGS="-C overflow-checks=on"`; it takes about 2.2 times the CPU time of the fleet's. `words_sha256`,
`words_count` and `nodes` must agree. A chunk with another answer or a run that stops goes into `audits.ndjson` with
`match: false`, fails the job, pauses the scheduler and calls `ALERT_WEBHOOK`. No secret but the controller token is used.
No chunk is started after 120 minutes; one that runs at 320 minutes is stopped and not counted.

### Surviving words

`vol-run.yml` uploads an artifact `words` (one file `<words_sha256>.txt` per chunk). `vol-collect.yml`
keeps the files that match the attested hashes, stages them on the release `ledger-<campaign>-words`,
and uploads `epoch-NNNN-words.bin.zst` there when the epoch is sealed: every 2000 rows, and the rest when the
campaign is complete. Chunks without words are counted
in the header's `words_missing`.
