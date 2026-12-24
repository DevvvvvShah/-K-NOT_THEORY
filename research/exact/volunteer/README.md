# Volunteer computing for the lattice knot search

## What the system is

A volunteer forks the repository, enables Actions in the fork, and installs the GitHub App
**PanDMONium** on the fork only. A controller (a Cloudflare Worker with a schedule) gives each fork
a set of work units and starts the fork's copy of `vol-run.yml` with that set as input. The run
downloads `check42` (built once by `vol-build.yml` and pinned by its sha256), computes the parts four at a time on GitHub-hosted runners, reports progress to the
controller, and signs its result file with GitHub's artifact attestation. When the run ends, the
controller starts `vol-collect.yml` in this repository. It downloads the result, verifies the
signature, and records the parts in the ledger as trusted, credited to the fork's owner. The page
`/compute/` shows live what every fork is computing: the stage of each run, each part with its clock,
and the volunteer's own fork. After the install, the volunteer does nothing. To pause, the volunteer
disables the vol-run workflow in the fork.

The full specification is `spec/FORKS.md`. The owner's one-time setup is `controller/SETUP.md`.

## Why one result is enough

The attestation says which workflow file, at which commit, ran in which repository, on which kind of
runner. `vol-collect` accepts a run only if all of these hold:

- the workflow is `.github/workflows/vol-run.yml` of the fork, on a GitHub-hosted runner, in the run
  that the controller named;
- its commit is part of our `main` (the compare API says `behind` or `identical`), and not older than
  the campaign's `runner.min_commit`, so an old buggy workflow cannot be pinned;
- the file says the parts were computed by `check42` built from the commit `runner.source_commit` of the campaign, and, when the campaign pins one,
  by the binary with the pinned sha256;
- every part passes the format checks (`checks.check_part`), and lies in the assignment.

A volunteer who changes anything in the fork produces a commit outside `main` and is refused. So a
run is as trustworthy as one of our own Actions runs. No second volunteer and no account age rule is
needed. If a part differs from an already trusted part, nothing is overwritten: the conflict goes to
`conflicts.ndjson` and the work unit is disputed.

Campaigns for prime targets use the plane test (`P = 1`); its Lemma 3 is proved in the paper but not
in Lean. Composite targets (names with `#`) keep `P = 0`, and the campaign loader refuses the mix.

## Files

| path | what it is |
|---|---|
| `spec/FORKS.md` | the specification, with its deviations |
| `HANDOFF.md` | the state of the work, for whoever resumes it |
| `.github/workflows/vol-run.yml` | runs in the fork: get check42, run the parts in bins of four, result and attestation |
| `.github/workflows/vol-collect.yml` | runs here: verifies one run and writes the ledger |
| `.github/workflows/vol-build.yml` | runs here: builds check42 once and publishes it as a signed release asset |
| `.github/workflows/vol-campaign.yml` | runs here: makes a campaign or changes its runner block (started from the panel) |
| `.github/workflows/vol-audit.yml` | runs here: re-runs a sample of parts natively |
| `controller/worker.mjs`, `schema.sql`, `wrangler.toml` | the controller, its D1 tables and its config |
| `controller/admin.mjs`, `admin_page.mjs` | the operator panel at `/admin` |
| `controller/dist/pandmonium-worker.mjs` | the one-file Worker for the Cloudflare editor (`node controller/bundle.mjs`) |
| `controller/worker.test.mjs` | the controller tests (`node --test`, fake GitHub, SQLite as fake D1) |
| `controller/SETUP.md` | the owner's setup: App, Cloudflare, repository settings |
| `py/volunteer/` | campaign files, part checks, attestation checks, ledger, transition, audit |
| `py/push_ledger.sh` | the ledger push shared by collect, audit and campaign |
| `py/tests/` | the Python tests, including the shell steps of the workflows |
| `web/` | the live page, published at `/compute/` (`index.html`, `style.css`, `js/board.js`, `js/config.js`, the knot drawings) |
| `web/tests/e2e.cjs` | the page test (Chromium, fixture servers) |
| `web/tests/track.test.mjs` | the circuit is a trefoil, nothing stands on the road, the commentators have lines |

The ledger lives on the branch `vol/ledger`, under `volunteer/ledger/<campaign>/`. It holds `credit.ndjson` (work units delivered by fork runs), `conflicts.ndjson` and
`attestations/<sha256>.json` (the verified attestation of every recorded run). Each line of
`trusted.ndjson` that came from a fork run carries a `provenance` object.

## How to run the tests

```
cd research/exact/volunteer/py && python3 -m pytest -q tests
node --test research/exact/volunteer/controller/worker.test.mjs     # Node 22 or later (uses node:sqlite)
node research/exact/volunteer/controller/bundle.mjs && BUNDLE=1 node --test research/exact/volunteer/controller/worker.test.mjs
node --test research/exact/volunteer/web/tests/track.test.mjs
node research/exact/volunteer/web/tests/e2e.cjs                     # needs Playwright and Chromium
```
