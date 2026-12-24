# Code proof of the u2rs kernel: where it stands (2026-12-24 UTC)

This file is the single source of truth. Update it in place; do not append new "since then" sections.

## Top theorems (axioms: propext, Classical.choice, Quot.sound)
| Theorem | Where | Says |
|---|---|---|
| `Refine.campaign_misses_nothing_opts` | lean/U2rs/Proofs/WalkFinish/GapWalk.lean | every length from 6 to 52 (`c.n`), any split from 1 to n-1, `Opts c`, `WordHyps c w`: some listed task outputs `w` in every returning run |
| `U2rsBridge.campaign_finds_prime_knot` | bridge/ (`cd bridge && lake build`) | the same, for a word of any prime knot type of shortest length `c.n` |
| `U2rsBridge.lower_bound_of_finished` | bridge/Bridge/Bound.lean | a finished campaign (`Finished c split t`) at every even n from 6 to below `t.L` gives the bound `t.L` (`t.L <= 54`) |
| `U2rsBridge.lower_bound_of_search` | bridge/Bridge/Campaign.lean | **the statement to quote**: a knot that is `PlanePrime` (every textbook prime knot is) and not the unknot, `L <= 54`: if at every even n from 8 to below `L` a range campaign ran to the end and no output word is the knot or its mirror image, no polygon of the knot is shorter than `L` |
| `U2rsBridge.lower_bound_of_campaigns` | bridge/Bridge/Campaign.lean | the range-campaign form; no hypothesis about the kernel (`Bridge/Kernel.lean`, `kernelFinds` from `Opts`) |

`Opts` has every rule of `--preset rcFast` on or free: it requires `tau = 1`, `tauz`, `tauax`, `prime`, `stair` and
`plane4`, and leaves free -lib, -crank, -cycleaf, -reduce, -face, -aotc, -aotp, 1 <= gwk <= 10 (no lower bound is
asked), any -gwsel, walk_hi <= 32, -tour (-hk <= 8, -hkw), -pre1, -ax1d.  Runs with `tau = 0` or without -prime are
no longer covered by the top theorem.  `Refine.opts_any_n` (Refine/Top.lean) shows that `Opts` is satisfiable with
every flag of the preset on, with examples at N = 6, 36, 48, 50 and 52 (N = 52: walk_hi 32, gwk 9, split 12).  With -prime
the word hypothesis `WordHyps.prime` (`Plane.PrimeWord`) is asked; the bridge derives it from `AllRules`.

Lengths and `walk_hi`: `Opts` asks 6 <= n <= 52 and `walk_hi_n`: `walk_hi + 2 <= n` or `walk_hi < 8` (the walk must
not run before the first tail letter is placed).  With rcFast (`walk_hi = n/2 + 6`):
- n = 16 to 52: the condition holds.
- n = 8, 10, 12, 14: it fails, so these rcFast runs are NOT covered.  At n = 8 the walk cannot run at depth 1
  (`r = 7 < 8`), so only the form of the condition excludes it.  At 10, 12, 14 the walk does run with an empty tail;
  plan/05_n52_smallN.md part B expects the proof to go through (`t0 = -1`), which is not yet proved.
- n = 4, 6: no surviving word exists (`L42.SP.survive_len8`), so there is nothing to find.
- n above 52: not covered (`n <= 52`).  The lower-bound theorems allow `t.L <= 54`.

## What the live campaigns need (chai314/main, vol/ledger) and is still missing
| Campaign | Flags | Missing |
|---|---|---|
| N48-prime (rcFull, commit 3a41c4b4) | prime, stair, plane4, tau 1, tauz, tauax, face/aotc/aotp | no option; the binary is an older kernel (below) |
| N50-prime (rcFast, commit a5a24329) | the same, plus gwsel 2, gwk 8, walk_hi 31, N = 50 | no option (N = 50 and walk_hi 31 are covered) |
| N52 (rcFast) | the same, gwk 9, walk_hi 32, split 12, N = 52 | no option |

The tau rule is wired into the top theorem: the node invariant carries `Tau.RayOk` (the ray obligation) and
`Tau.TstAt` (`zr4` is set only when the tau state is decided), `update2` is `Refine/Upd2Tau.lean`, and the leaf uses
`Tau.tau_leaf_cut_spec`.  The range driver's permutation and claiming protocol are proved (Proofs/Driver.lean,
Protocol.lean).

## The final statement, and what stays trusted
`U2rsBridge.lower_bound_of_campaigns (t : Target) (w0)`: if `w0` is a polygon (`IsPolygon w0`), its knot type is prime
for planes (`PlanePrime (wpoly w0)`), the reference passes the quandle check (`RefOK t w0`), `t.qs` is not empty,
`t.L <= 54`, and every even `n` from 8 to below `t.L` has a finished range campaign (`FinishedRange n t`, with a
non-empty task list), then every polygon word of that knot type has length at least `t.L`.  Only the campaigns,
`PlanePrime` and the reference check are assumptions about the world.  `PlanePrime` is not proved for any knot.

Trusted, not proved:
- **No overflow.** The theorems speak of runs that return; a release build wraps silently, so this applies to a binary
  only with `overflow-checks = true`.
- **Charon and Aeneas**: that `Types.lean` and `Funs.lean` mean what the Rust source means.
- **The external models** in `lean/U2rs/FunsExternal.lean`: hand-written definitions of `abs`, `count_ones`,
  `trailing_zeros`, the bounds-check panic and `Vec::clear`.  (`FunsExternal_Template.lean` declares them as `axiom`;
  it is generated, and nothing imports it.)
- **The driver's threads and task packing** (`driver.rs`, `main.rs`): the range permutation and claiming protocol are
  proved, the threading and the command line are not.
- **The binary matches the source** (`a5a24329`).
- **The run ledger**: that each call recorded as finished did run, with those options and that output
  (`RangeCall.tasks`, `RangeCall.ran`).
- The Lean kernel, and that the definitions in `lean44` (polygon word, knot type) say what is meant.

- Termination of the Rust run.
- The deployed binaries: the theorems are about the translation of this branch's source, which is that of
  a5a24329 (`src/`; the Rust and L42 cell boxes are equal). That a binary was compiled from it is not proved.
  3a41c4b4 is an older kernel.
- Integer overflow: a release build wraps silently; a theorem about returning runs applies to a binary only with
  `overflow-checks = true`.
- Lower bounds need every even length below the bound.
