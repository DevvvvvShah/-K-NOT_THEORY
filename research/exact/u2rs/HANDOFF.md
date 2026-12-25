# PR 26: proof of the rcFast search, one pin for N=36..50, scheduler changes

This branch is `chai314` `main` (`42b6e9b6`) plus the additions below.  It is meant to be merged into `main` as it is.
This file is the PR description: **whoever commits updates it.**

## What to implement (PR 27: N = 54 and 56)
`main` already has PR 26 (proof, rcFast pin, scheduler, targets of length 54).  This branch adds N = 54 and 56.

- [ ] **1. Merge** `claude/n54` into `main`.
- [ ] **2. Build the binaries for N = 54 and 56** (one build serves both) from the merged `main` with `vol-build`: a `u2rs` (the released `a5a24329` one
  rejects 54) and a `check42` (it knows only the targets it was built with).  Put their url and sha256 into
  `volunteer/pins/rcfast.json` under `by_n` -> `"54"` and `"56"`.  Leave `runner.u2rs` and `runner.check42` alone.
- [ ] **3. Make the campaign**: `vol-campaign`, spec `{"action":"pin","id":"rcfast"}`.  It makes `N54-rc`
  (1,298,236 tasks, split 13) and `N56-rc` (5,006,691 tasks, split 14), and keeps the others.
- [ ] **4. Queue** `N54-rc` after `N52-rc`, then `N56-rc`, and watch its first runs: the longest task is estimated at about 3 hours of
  one core, extrapolated from N = 50, against a 5-hour run.  A task longer than a run never finishes.

**A bound of 56 needs every even length from 8 to 54 tested against the 40 targets of length 56.**  The campaigns up
to N = 52 use a `check42` that does not know them, so those lengths need a new run, or their archived words need
checking with the new `check42`, if the archive has them.  Bounds up to 54 are not affected.

`walk_hi` is capped at 32 (`main.rs`): the walk packs its counts 5 bits each.  It changes speed only.
N = 56 is roughly five times N = 54: an estimated 400,000 core-hours, about two months at the fleet rate measured on
N = 48.  A bound of 58 (10 targets) needs every even length from 8 to 56 tested against them.
Six knots of length 54, five of length 56 and one of length 58 are left out: no linear quandle separates them from a shorter knot.

**The account is on Cloudflare's Free plan.**  Limits, read on 25 Dec 2026 from Cloudflare's pages.  Per invocation: 50
external subrequests, 1,000 D1 queries (a `batch()` counts as one), 10 ms CPU.  Per day, reset at 00:00 UTC: 100,000 Worker
requests, 5 million D1 rows read, 100,000 D1 rows written.  On 25 Dec the written rows ran out at 09:30 UTC: a claim cost
7 of them, because it set columns that are in five indexes.  Now it costs 2 to 3, one VM claims for its four cores, and
claims grow longer as the day's budget is used (`controller/lib/quota.mjs`).  Simulated day with 12 forks: 37,000 written
rows, 1.2 million read, 26,000 requests; with the build of 24 Dec 364,000 written.  The Worker keeps its own count
(`usage` in the settings on `/admin`); it starts at zero on the day it is deployed.  CPU time is not measured.

**Deploy the Worker first, then merge** (`vol-run.yml` changed; the new Worker serves runs of the old one).  The Worker
migrates the database itself (drops `idx_assignments_run_id`).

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
