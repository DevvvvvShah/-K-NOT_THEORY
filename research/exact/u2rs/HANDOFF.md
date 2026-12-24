# PR 26: proof of the rcFast search, one pin for N=36..50, scheduler changes

This branch is `chai314` `main` (`42b6e9b6`) plus the additions below.  It is meant to be merged into `main` as it is.
This file is the PR description: **whoever commits updates it.**

## What to implement
Tick each box in a PR comment as it is done.

- [ ] **1. Deploy the controller first**: paste `research/exact/volunteer/controller/dist/pandmonium-worker.mjs` of this
  branch into the Cloudflare worker (or `npx wrangler deploy` in `controller/`).  It serves the old `vol-run.yml` too;
  the old Worker would waste claims of the new one.  The Worker migrates the database itself on its first request: one
  unique index is replaced (`one_active_assignment_per_fork`), no column changes.
- [ ] **2. Merge** this branch into `main`.
  ```bash
  git pull https://github.com/srinjoysom11/-K-NOT_THEORY claude/issues
  ```
- [ ] **3a. Build `check42` from the merged `main`** (it knows only the targets it was built with): run `vol-build`,
  then put the printed `check42` url and sha256 into `volunteer/pins/rcfast.json` and commit.  Do **not** replace the
  pinned `u2rs`: it stays the released `a5a24329` binary.
- [ ] **3b. Make the campaigns**: Actions tab, `vol-campaign`, spec `{"action":"pin","id":"rcfast"}`.  It reads
  `volunteer/pins/rcfast.json`, makes `N36-rc` to `N48-rc` and `N52-rc`, keeps `N50-prime`, and sets `min_commit` to the merge, so
  that forks sync before they run.
- [ ] **4. Start the queue**: on `/admin`, set "Campaign queue" to
  `N36-rc,N38-rc,N40-rc,N42-rc,N44-rc,N46-rc,N48-rc,N50-prime,N52-rc` and save.
- [ ] **5. Watch the first runs**: each run starts with 80 tasks or fewer and claims the rest; `N36-rc` should finish in
  minutes.  On `/admin`, a run in state `draining` next to a new run of the same fork is normal.
- [ ] **6. Start `vol-audit` once by hand** (Actions tab) when a campaign has rows, and check that `audits.ndjson` appears.
  It needs no `VOL_SECRET`.  `ALERT_WEBHOOK` must be set in the Worker for alerts.

`N=52` can run now: `Targets.lean` has 19 prime targets of length 54 (Scharein et al. 2009, table A1), which a
length-52 search tests.  Six more knots of length 54 are left out (10_130, 10_133, 10_136, 10_141, 10_143, 10_147):
no linear quandle tells them from 7_5, 7_6, 8_21, 8_5, 8_10, 8_11.

A bound of 54 also needs every shorter length tested against these targets.  `N50-prime` was made with the old target
list and checker, and words are not kept, so **for the 54-step bounds length 50 has to be run again** (for example as
`N50-rc`); its own 52-step bounds are unaffected.

**The account is on Cloudflare's Free plan.**  Limits per invocation, read on 24 Dec 2026 from Cloudflare's D1 and
Workers limits pages: 50 external subrequests, 1,000 D1 queries (a `batch()` counts as one), 10 ms CPU.  Per day:
100,000 requests, 5 million D1 rows read, 100,000 written.  The Worker counts its external requests and stops at 46
(`controller/infra/net.mjs`).  What does not fit is done by the next invocation, for example the webhook of the run just
started, so there is no new setting or cron trigger.  With 12 forks the worst pass in the tests made at most 46 requests
(the build before: 167).  CPU time is not measured: after deploying, check the Worker's logs for "exceeded CPU".
**Watch the daily D1 writes** (dashboard, D1, Metrics): 12 forks through the whole queue were simulated at 89,000 changed
rows in 9 hours, index rows not counted.  Beyond 100,000 D1 refuses everything until 00:00 UTC.

## What the additions are
| Part | What changes |
|---|---|
| Pin | `pins/rcfast.json`: one `u2rs` and one `check42` (a5a24329) for every length; `-split 10` for N=40..46 (about 22k tasks, not 77k to 319k) |
| Queue | each scheduler pass serves the first queued campaign with open tasks |
| Claims | sized from the tasks that wait, the number of lanes and the measured speed; no constant per campaign.  A lane gives back what it did not finish; a lost answer is repeated |
| Lanes | each core of a VM claims for itself with a one-thread search, so no core waits for the longest task of the others |
| Takeover | a run without waiting tasks takes free ones, else half of what waits in another run (`lib/alloc.mjs`, `handlers/pool.mjs`) |
| Ending runs | a fork gets its next run while the last tasks of the former one end and while it is collected |
| Failures | a failed collect is tried again instead of losing the run; network errors no longer pause a fork for six hours |
| Range audit | reads sealed and unsealed rows (it saw none of the new ones before), runs them with an overflow-checked build of `source_commit`, records them, pauses and alerts on a mismatch |
| Word archive | part of `vol-collect`; also sealed for campaigns with fewer than 2,000 rows, when they are complete |
| Quorum-2 | removed.  It would have been on by default for all range campaigns |
| Proof | `research/exact/u2rs` (Lean), `research/exact/lean44`; definitions and references for a referee in `u2rs/DEFINITIONS.md` |
| Longer N | the length limit is in `lean44/L42/Limits.lean`; what else limits N is listed in `u2rs/SCALING.md` |


## What Lean proves
`U2rsBridge.lower_bound_of_search` (`u2rs/bridge/Bridge/Campaign.lean`): take a knot that is `PlanePrime` (every
textbook prime knot is) and not the unknot, and `L <= 54`.  If at every even length from 8 to `L-2` a range campaign ran
to the end and no output word is the knot or its mirror image, then no lattice polygon of the knot is shorter than `L`.
Assumptions and what stays trusted: [`PROOF_STATUS.md`](PROOF_STATUS.md).

Check it (Lean 4.36.0; the first build fetches Aeneas and Mathlib; some modules need over 15 GB of memory):
```bash
cd research/exact/u2rs/lean && lake update && lake exe cache get && lake build
```
```bash
cd research/exact/u2rs/bridge && lake build
```
This setup from a clean clone has not been tried.

## Left to do (none of it blocks steps 1 to 6)
- Lengths 8 to 34 need runs the theorem covers before any lower bound follows.  Runs with `tau = 0` do not count, and
  `rcFast`'s default walk setting is not covered at N=8 to 14 (use `walk_hi <= N-2`, below 8 at N=8).
- Range certificates from finished campaigns (`u2rs/bridge/gen_cert.py`).
- The attestation points in the audit notes of the PR comments.
- None of the scheduler, lane, audit and archive changes has run on GitHub yet; they are tested with the real Worker and
  the real workflow steps against fakes of GitHub and of the binaries (`py/tests/test_end_to_end.py`, `controller/sim.mjs`).
- Delete the unused `Partition*` proof files.
- `-walk` above 32 steps (`N/2+8` at N=50) is not covered by the proof; any `-gwk` from 1 to 10 is.
