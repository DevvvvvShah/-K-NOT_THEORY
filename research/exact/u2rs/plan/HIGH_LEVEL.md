# High-level plan: from today's theorems to the campaign lower bounds

Oracle, 2026-12-23. Read against `claude/ship-fast` (16d83453) and `claude/uproof-wire3` (81410ac7). Paths are relative to
`research/exact/u2rs/` unless they start with `lean44/`. Sizes are new or changed Lean lines (rough), not times.
"Measured" = I ran the ship-fast Rust source today. "Read" = from the code. "Guess" is marked.

## 0. What I found, and the decisions it forces

1. **The N=48 campaign is 95 % done on a binary that we do not prove.** Ledger: 309,237 of 324,710 tasks, binary 3a41c4b4.
   Its `gw3.rs` is an older kernel (cap 6, no `cobl`, u32 memo key). No planned proof covers it.
2. **The N=50 campaign has 0 tasks done.** Its binary can still be replaced at no loss. This is urgent.
3. **Measured: our source gives the same task counts**: `48 --preset rcFull` 324,710; `50 --preset rcFast -gwk 8` 326,566
   (`-gwk 8` must be passed: our preset still says 7). Equal counts do not prove equal lists.
4. **Measured: a build with `overflow-checks = true` works.** No panic, and the same words and counters at n = 30 (rcFast) and
   n = 34 (rcFull). Cost: 1.8x at n = 30, 2.2x at n = 34. Both presets also ran clean at n = 6..26. Nothing long was run at 48 or 50.
5. **A setting that is already proved is affordable (route A).** Measured, 2 threads, walk to n/2+6, gwk 7, gwsel 2:

   | flags on top of lib, crank, cycleaf, face, tour, hk, pre1, ax1d | n = 30 | n = 34 |
   |---|---|---|
   | A: nothing more (covered by `Opts` today) | 13.6 s | 170 s |
   | B: + prime, stair, plane4 | 5.7 s | 82 s |
   | D: + tau | 8.7 s | 117 s |
   | C: + both (= rcFast) | 3.8 s | 52 s |

   A costs 3.3x to 3.5x rcFast. A uses no plane rule, so it also needs **no primality hypothesis** and covers composite knots.
   The ratio at n = 48 is not measured and will probably be larger.
6. **The current theorem cannot be applied to the live runs**, for four separate reasons: the flags (prime, stair, plane4, tau), the old
   kernel, unchecked overflow, and one fixed `Cfg` for all runs while `-threads` differs between runners (section 9).

Decisions for the user (they touch the live repo; no agent should do them alone):
- D1: before N50-prime starts, pin a binary built from the ship-fast source with overflow checks.
- D2: for N=48, rerun on that binary. Do not prove the old kernel. The finished run stays as an independent cross-check.
- D3: choose the flags of the rerun: route A (theorem nearly there, more CPU) or rcFast (needs sections 2 to 4).
  Time about 50 random tasks of each at n = 48 before choosing.

## 1. Any even N (8 <= N <= 50) instead of 48. DO THIS FIRST
**What.** `Opts.n = 48`, `w.length = 48` and the literals 48/47/46 in Refine and WalkFinish become a variable. This gives N=50 and all
the shorter lengths of `hshort` with one change.
**State.** wire3 has done walk_hi <= 31 and the word hypotheses <= 50 (Face, Lib, Travel, Tau).
**Approach.** `Opts c`: `8 <= c.n.val <= 50` (6 if `-lib` is off), even. Theorems take `hN : w.length = c.n.val`, `N := w.length`.
Generalise `split` to `1 <= split <= N-1` (`collect_finds` is nearly there). Do not do "48 <= N <= 50" as wire3 notes: it saves little and
loses `hshort`.
**Risk: false for small N as naively stated.** `AtWalk.ends` needs a placed tail letter. At depth 1 there is none, and the walk runs there if
`walk_hi >= N-1`. That happens for rcFast at N <= 14. Add to `Opts`: `walk_hi + 2 <= n or walk_hi < 8`. rcFull satisfies it for N >= 8, rcFast for
N >= 16. Also check every `omega` that used 48 for a lower bound (`ends`, `RepOk`, `child_code`).
**Size.** 300 to 500 changed lines in about 25 files, mostly mechanical. **Depends on** nothing.
**Parallel.** No: it touches every Refine file. One agent, alone, then merge. All other wiring starts after it.

## 2. prime/stair/plane4, part R: Rust-only subtrees restore the state
**What.** `Refine.kept_sound` must hold with prime on: every returned call gives back `crs, cmn, cmx, cdef, badl, runm`.
**Approach (differs from the wire3 notes).** wire3 wants `Book` in the invariant of `kept_sound`. That is not needed. The restore is exact
save/undo, so prove it by inversion of `ok` runs, from any state:
- `prime_inv`: if `step_prime_in s .. = ok (pv, s1)` then only the six fields differ; `pv.ok = false -> s1 = s`; and `step_prime_out` applied to any `x`
  that has the six fields of `s1` gives `x` with the six fields of `s`.
- the same for `plane_step`/`plane_undo` around `leaf` in `closing`.
- `face_frame` with prime: only `nlo, nhi, cdef` change, and `cdef` only if `fchg`.
Put the new equalities in a new structure `PlaneKeep s s'` next to `DfsRestore` (a field of `Kept`, and in the conclusion of `TreeFacts`). Do not
add fields to `Main.DfsRestore`: it is built with anonymous constructors in several files.
**Risk.** Low. `cdef` is restored by two mechanisms (`step_pop` if `fchg` or `zr4` changed, then `step_prime_out`); follow the order exactly.
**Size.** 500 to 800. **Depends on** 1. **Edits** new `Refine/PlaneKeep.lean`, `Restore.lean`, `TestsGw.lean`, `face_frame` in `Step.lean`, `TreeFacts` in
`Tree.lean`. **Parallel** with 3 if the two agents first agree on `Opts` and `PlaneKeep`.

## 3. prime/stair/plane4/face/aotc/aotp, part S: the node of w is not cut
**What.** Replace `NodeInv.cdef0` by a plane invariant and use the finished lemmas of Proofs/Plane and Proofs/Travel.
**Approach.**
- Cover exactly two shapes, not every mix: (a) prime, stair, plane4 off, as today; (b) prime, stair, plane4, face all on. `Opts`: `stair = prime`,
  `plane4 = prime`, `prime -> face`. This removes the stair-off lemmas from the wiring.
- `PlaneInv w s st` (asked only if prime): `Book s (chainS s) (H+T)`, `StairB`, `StairW`, `Rep s w`.
- `WordHyps.prime`: `PlaneOK`, `OuterRulesP`, `Plane4OK`, `FaceWord`. The bridge already derives all from `AllRules`.
- Steps: root (`book_root`, `stairW_root`) -> `prime_sound_stair` + `prime_in_stair_spec` in Body -> push (`chainS_head/tail`) -> `face_sound` in tests ->
  `cdef q <= gq` for `pre1` and `aot` (`owed_spec`) -> `closing` (`Plane.closing_step`, done by wire3).
- One adapter lemma first: `Book + Rep -> Travel.PlaneState` for each axis. The Plane and Travel folders formalise the same thing twice (`crossL (chainOf ..)`
  against `crS`; `Rep` against `WordPlanes`). Without the adapter each use pays for it again.
**Risk.** Medium. Hypothesis mismatch, not maths: `pre1_ok` runs after the push and the face recount but on the parent's list, so the bound must be about the
state after `step_face`. `step_face` returns `Book` for the old chain expression; rewrite with `chainS_of_shows`. No false statement found.
**Size.** 800 to 1,300. **Depends on** 1. **Edits** `Node, Body, Enter, Step, GapOK, LeafNode, StartNode, Tree`, new `Refine/PlaneNode.lean`.

## 4. tau (tau 1, tauz, tauax)
**What.** Allow `c.tau = 1`: `upd_tau`, the ray obligation, `zr4`, and the leaf cut.
**Approach.**
- The ray obligation enters the L42 list like `-crank`/`-lib` ones: a one-site list `[x]`, x its gap vertex (`TauPost.Added`, then `good_ext`).
- Replace `NodeInv.ray : rayidx = -1` by: every pending entry equal to `rayidx` has all sites on y = z = 0 and `c1[1] = c1[2] = 0`. `gapOK` then proves
  `PreOK.ray`, so the general `Travel.aot_ok_full_spec` applies. `Tau/Aot.lean` (720 lines) covers only `ax1d = false`: leave it unused.
- Remove `no_ray` from what the walk proof reads (`AtWalk.pend`, `AtWalk.ray`). The walk uses `rayidx` only for counters (read).
- `ZrHyp.up` (w is not flat) has no lemma. It follows from the face rule: if all z = 0, the arc 0..n-1 is a `FaceArcG` for n >= 6.
- Leaf: `tau_leaf_cut_spec` exists; remove `InScope (tau = 0)` from Main.
**Risk. One frame statement is false without a new invariant.** If `upd_tau` fired when `zr4` is already 1, it would recompute `cdef[2]` while `zr4` does not
change and `fchg` is false, so `step_pop` would not restore `cdef`. In real runs `tst` prevents it. So `PreOk` needs `zr4 != 0 -> tst[nh+nt] != -1`, and
`PlaneKeep` needs "rows 0..nh+nt of `tst` are kept". On the path of w no `tst` invariant is needed.
**Size.** 700 to 1,100. **Depends on** 1, 2, 3 (tauz needs `Rep`/`Book`). Can start in parallel in new files: `tau_obl` frame, the non-flat lemma, the ray version of
`gapOK`, `no_ray` removal. **Edits** at the end: `Upd2, OblKeep, Restore, Node, GapOK, Enter, Step, LeafNode, Main`.

## 5. N = 50
Not a separate proof after section 1. Left: `walk_hi = 31` is the hard limit, because the walk packs step counts in 5 bits. N=52 with the preset would use 32
and is not covered; run it with `-walk 8 31`.

## 6. Shorter even lengths (`hshort`)
**What.** The bound needs every even n < L, not just 48.
**Approach.** No new maths: section 1, then run the same binary at n = 6, 8, .., 46 and state one `Finished n c t`. Each step of 2 costs about 4x (repo note),
so all shorter lengths together cost about a third of n = 48. n = 6: run with `-lib` off (`LibWord` needs length 8).
**Risk.** Low. The old N=42 results use other code; do not mix them in. **Size.** 100 to 200, bridge only. **Depends on** 1.

## 7. Termination: do not prove it
The theorem speaks of runs that return, and `Finished` asks for one returned run per task, which we observe. A finite tree is not enough for a proof: totality also
needs "no overflow and no full table", and the second may be false (a push at `nobs = 224` panics by design). High cost, no gain.

## 8. Overflow and binary/source mismatch: fix by build, not by proof
**What.** The model fails on overflow; the release build wraps.
**Approach.** `overflow-checks = true` in `[profile.release]`. A returned run then had no overflow, which is what the model needs. Port `-gwk 8` at n >= 50 and `-nolib`
from chai314/main into `main.rs` (not translated, so no Lean change). Keep the kernel files byte-identical to the translated ones, run `check_generated.sh` once,
record the commit and hash. `vol-run.yml` already treats a non-zero exit (so a panic) as fatal for the range.
**Alternative.** A no-overflow proof over all Rust-only nodes: thousands of lines to save about 2x CPU. Not worth it.
**Risk.** The CPU cost (1.8x to 2.2x). **Size.** Under 30 lines of config. **Parallel** with everything. Needs D1.

## 9. The statement: does a real campaign satisfy the hypotheses?
Reading the current theorem against a real run, these do not fit:
- **One `Cfg` for all.** `Finished48` uses one `c` for `collect_prefixes` and all runs, but `threads` is a field of `Cfg` and differs per runner. Fix: `IsTask` depends
  only on `w` and the depth, so let the list come from `c0` and each run from its own `c'` with `Opts c'`. About 50 lines.
- **`sepW` to `Sep`.** The checker computes `sepW`; the theorem wants `Sep` with the direction in `colDirs`. `sepCheck_sound` drops that membership. Easy lemma.
- **`RefOK`** was only evaluated, not proved (43 targets, `refcheck/results.txt`). Try `decide +kernel` per target; measure one first.
- **`PlanePrime (wpoly w0)`** stays a hypothesis for each prime knot in route C. Proving primeness of 8_x knots in Lean is not worth it.
- **Non-vacuity.** `campaign_options_fast` shows that `Opts` can be met, not that `Search.new` or a run returns `ok`. The overflow-checked Rust run is good
  evidence. I tried to `#eval` the model at n = 6 and stopped it after 8 minutes without an answer; try a compiled executable once, and drop it if slow.
**Size.** 200 to 400. **Edits** bridge and the end of `Top.lean`/`GapWalk.lean`. **Parallel** with 2 to 4 after 1.

## 10. Route A theorem: no primality (new component, cheap)
**What.** `campaign_finds_prime_knot` asks for `PlanePrime` although today's `Opts` uses no plane rule.
**Approach.** `lean44/L42/MathPath/NoPrime.lean` already has the maths (`GoodNP`, `joint_normal_form`). `wordHyps_of_allRules` never uses `PlaneOK`. State the bridge
for `GoodNP` and get `lower_bound` for any knot, composites included.
**Risk.** Low; `NoPrime.lean` is not in the bridge build yet and may need porting to Lean 4.36 (`bridge/port`). **Size.** 100 to 250. **Depends on** nothing (1 for other N).
**Edits** bridge only. Parallel with everything.

## 11. From the ledger to `Finished` (trust, not Lean)
Stays outside Lean: rustc, Charon and Aeneas; `driver.rs` (prefix packing, range and permutation, sorting); the runners and the ledger; the compiled `check42`.
Cheap hardening: a small script that checks the ranges cover 0..T (`RangePerm.lean` has the maths), that the binary hash is the pinned one, and that `sepW` holds on
the stored words. The range job stores the words only when a separation fails, otherwise a count and a hash; for the rerun, keep all words so that
`Sep` can be rechecked later. Write the list of assumptions in PROOF_STATUS.md.

## Order and staffing
At most two Lean builders at once (4 cores, 15 GB).

| Step | Agent 1 (wire3, Refine) | Agent 2 | No Lean build |
|---|---|---|---|
| 1 | section 1 | section 10 (bridge) | D1: checked binary; time A against rcFast at n = 48 |
| 2 | section 3, adapter lemma first | section 2 | decide D2, D3; start the n <= 46 runs |
| 3 | finish 3, merge 2 | section 4, new files only | section 11 script |
| 4 | section 4 wiring | sections 9 and 6 (bridge) | |
| 5 | full build, axioms check, PROOF_STATUS.md | | |

After step 1 plus sections 6, 9 and 10 there is a complete route A theorem with no primality assumption. Sections 2 to 4 then only buy CPU time (about 3.4x at
n = 30..34) and cover rcFull/rcFast as deployed. **If the timing at n = 48 shows that route A is affordable, publish with it and treat 2 to 4 as an upgrade.**

Rules for the executing agents: agree on the final `Opts`, `NodeInv` and `PlaneKeep` text before two agents start; state all lemmas with `sorry` and check that the top theorem
follows before filling; regenerate the `*Gen.lean` files only if a frame tuple changes; stop and report if a statement looks false.
