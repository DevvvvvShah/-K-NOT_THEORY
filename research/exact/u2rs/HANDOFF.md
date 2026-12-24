# PR 26: proof of the rcFast search, one pin for N=36..50, scheduler changes

This branch is `chai314` `main` (`42b6e9b6`) plus the additions below.  It is meant to be merged into `main` as it is.
This file is the PR description: **whoever commits updates it.**

## What to implement
Tick each box in a PR comment as it is done.

- [ ] **1. Merge** this branch into `main`.
  ```bash
  git pull https://github.com/srinjoysom11/-K-NOT_THEORY claude/issues
  ```
- [ ] **2. Deploy the controller**: paste `research/exact/volunteer/controller/dist/pandmonium-worker.mjs` into the
  Cloudflare worker (or `npx wrangler deploy` in `controller/`).  `schema.sql` is unchanged: no database migration.
- [ ] **3. Make the campaigns**: Actions tab, `vol-campaign`, spec `{"action":"pin","id":"rcfast"}`.  It reads
  `volunteer/pins/rcfast.json`, makes `N36-rc` to `N48-rc`, keeps `N50-prime`, and sets `min_commit` to the merge, so
  that forks sync before they run.
- [ ] **4. Start the queue**: on `/admin`, set "Campaign queue" to
  `N36-rc,N38-rc,N40-rc,N42-rc,N44-rc,N46-rc,N48-rc,N50-prime` and save.
- [ ] **5. Watch the first runs**: `N36-rc` has 5,832 tasks and should finish in one pass; a new fork's first claims
  must total at most 10,000 tasks.

Do **not** run `vol-build` to re-pin these campaigns: they pin the released `a5a24329` binaries on purpose.
(`check_merge_safety.py` passes and suggests it because `lean44` changed.)

## What the additions are
| Part | What changes |
|---|---|
| Pin | `pins/rcfast.json`: one `u2rs` and one `check42` (a5a24329) for every length; `-split 10` for N=40..46 (about 22k tasks, not 77k to 319k) |
| Queue | each scheduler pass serves the first queued campaign with open tasks |
| Claims | a run without history gets its fair share of the pool instead of 10,000 tasks; the first claims of its 20 VMs total 10,000 |
| Takeover | a run that used up its slice takes unassigned tasks, or the unclaimed far end of the busiest run's slice, one claim at a time (`moreWork` in `handlers/callbacks.mjs`): slice sizes then matter little, whatever the fork or binary |
| Quorum-2, word archive | opt-in (`range_quorum`), from the earlier open issues; merged with work stealing, tested, never run live |
| Proof | `research/exact/u2rs` (Lean), `research/exact/lean44` |

N=52 is in the pin but gets no campaign: no target is longer than 52, so there is nothing to search.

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

## Left to do (none of it blocks steps 1 to 5)
- Lengths 8 to 34 need runs the theorem covers before any lower bound follows.  Runs with `tau = 0` do not count, and
  `rcFast`'s default walk setting is not covered at N=8 to 14 (use `walk_hi <= N-2`, below 8 at N=8).
- Range certificates from finished campaigns (`u2rs/bridge/gen_cert.py`).
- The nightly range audit and attestation points in the audit notes of the PR comments.
- Delete the unused `Partition*` proof files.
- `-walk` above 32 steps (`N/2+8` at N=50) is not covered by the proof; any `-gwk` from 1 to 10 is.
