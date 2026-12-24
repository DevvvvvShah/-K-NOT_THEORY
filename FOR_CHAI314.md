# Notes for chai314 `main`

## 1. The nightly range audit does not run the campaign's command (`vol-audit.yml`, range mode)

Seen by reading `.github/workflows/vol-audit.yml` on `main` (`bd1f4a1b`); not seen failing.

The range branch of the audit builds its own flags and never reads `runner.preset`:
`-mstonly -noreduce -notour -tau 0 ... -aot -aotm -walk 8 N/2+2 ...`, plus `-prime` when P = 1.
These are the `rcMain` flags. For an `rcFull` or `rcFast` campaign this means:

- it can report a false words mismatch on a correct chunk;
- a pass does not check the command that volunteers actually ran.

Suggested fix: build the audit command from the same source as `vol-run.yml` (preset, gwk and every other flag),
so the two cannot drift apart.

## 2. `source_commit` in the N48-prime ledger does not identify the binary

All 3222 rows of `ledger/N48-prime/ranges.ndjson` come from binary `dd09e397...`, but 3142 record
`source_commit` `483bc38e` and 80 record `a5a24329`. Trust `u2rs_sha256`, not `source_commit`.

## 3. What the Lean proof will and will not cover

The proof targets `a5a24329` with `--preset rcFast`. Results from other binaries, including the finished
N48-prime run, are not covered by it. The proof is finished for even N up to 52 (2026-12-24): see
`research/exact/u2rs/PROOF_STATUS.md` for its assumptions and what stays trusted.

## 4. Campaign scheduling audit (2026-12-24, read at `main` `c7623eeb`)

From a read-only audit by a second agent. The constant and branch in 4.1 and the `VOL_SECRET` use in 4.2 were
spot-checked; the run numbers were not.

**4.1 Why a first run does 10,000 tasks and later ones about 25,000.** `DEFAULT_BOOTSTRAP_CAP = 10000`
(`controller/lib/velocity.mjs`) applies while a campaign has no measured rate. It is per campaign, not per fork. Later
slices come from the first run's measured rate. `/claim` cannot top a run up: it only hands out pieces of the current
assignment, so VMs exit when the slice is used up.

**4.2 Ranked problems.**
1. The range audit has never succeeded: both `vol-audit` runs failed with `secret must be a non-empty hex string`,
   in a `wu` campaign before any range campaign is reached. Set a hex `VOL_SECRET`; audit range campaigns separately.
2. Then it is likely to time out (inferred): 2% of N48-prime is about 35 VM-hours, run serially in a 350 minute job.
3. Range mode settles a task on one attested run; `quorum` and `ringer_rate` are not applied there.
4. Possible race (seen in code, no overlap observed): two forks can be given the same range, and `accepted_ranges`
   is updated without compare-and-swap.
5. No refill across forks. Suggested: when an assignment's cursor runs out and time remains, `/claim` appends a new
   slice from the campaign's free list.
6. `budget_runs_per_day` is not enforced; collect's report omits telemetry.

For the proof: a lower bound rests on every range having really run, so 1, 3 and 4 bear on the trusted ledger.

## 5. One pin for N=36..52 and a campaign queue (branch `claude/rcfast-pin`, 8800d5b1, on srinjoysom11)
`volunteer/pins/rcfast.json` pins one `u2rs` and one `check42` (both a5a24329, the binaries N50-prime already
uses) for every length, and `settings.queue` makes the scheduler serve the first queued campaign with open tasks.
Branched from your `main` 42b6e9b6. Nothing is deployed. To switch on:
1. Merge: `git pull https://github.com/srinjoysom11/-K-NOT_THEORY claude/rcfast-pin` on `main`.
2. Paste `controller/dist/pandmonium-worker.mjs` into the Cloudflare worker.
3. Actions tab, vol-campaign, spec `{"action":"pin","id":"rcfast"}`.  It makes N36-rc .. N48-rc and keeps N50-prime.
4. On /admin, set "Campaign queue" to
   `N36-rc,N38-rc,N40-rc,N42-rc,N44-rc,N46-rc,N48-rc,N50-prime` and save.
No target is above 52, so N=52 has nothing to search and gets no campaign.  These campaigns are prime targets only
(P=1).  Forks need no sync for this (`vol-run.yml` is unchanged).  N48-prime ran on an older binary, so the Lean
theorem does not cover it; N48-rc repeats it.

Flag limits of the Lean proof, for your `bench-gwk` results: every `-gwk` from 1 to 10 is covered, and `-walk 8 HI`
only up to `HI = 32`.  So `N/2+8` is covered up to N=48 and not at N=50 (33) or N=52 (34).  Ask before adopting it.
A change to the preset in `main.rs` needs no new translation; a change to `search.rs`, `gw3.rs`, `reducer.rs` or
`cfg.rs` does.
