# Code proof of the u2rs kernel: where it stands (2026-12-23, evening UTC)

This file is the single source of truth. Update it in place; do not append new "since then" sections.

## Top theorems (axioms: propext, Classical.choice, Quot.sound)
| Theorem | Where | Says |
|---|---|---|
| `Refine.campaign_misses_nothing_opts` | lean/U2rs/Proofs/WalkFinish/GapWalk.lean | N = 48, options `Opts`, `WordHyps c w`: some listed task outputs `w` in every returning run |
| `U2rsBridge.campaign_finds_prime_knot` | bridge/ (`cd bridge && lake build`) | the same, for a word of any prime knot type of shortest length 48 |
| `U2rsBridge.lower_bound_of_campaign48` | bridge/ | colour bound `t.L <= 50`; shorter lengths are a hypothesis |

`Opts` covers: -lib, -crank, -cycleaf, -reduce, -face (only with -prime off), -gwk <= 10, any -gwsel,
walk_hi <= 31, -tour (-hk <= 8, -hkw), -pre1, -ax1d, -aotc/-aotp (only with -prime off, where they do nothing).

## What the live campaigns need (chai314/main, vol/ledger) and is still missing
| Campaign | Flags | Missing |
|---|---|---|
| N48-prime (rcFull, commit 3a41c4b4) | prime, stair, plane4, tau 1, tauz, tauax, face/aotc/aotp with prime | all of these |
| N50-prime (rcFast, commit a5a24329) | the same, plus gwsel 2, gwk 8, walk_hi 31, N = 50 | also N = 50 (walk_hi 31 is now covered) |

Branch claude/uproof-wire3: the word hypotheses for -lib, -face, -tour and tau allow length 50, and
`Plane.closing_step` covers the plane step of `closing` under -prime.  Neither is in the top theorem yet at N = 50 or
with -prime.

Their per-function lemmas exist: Proofs/Plane, Face, Tau, Travel. What remains is threading them through
Update2, Main and Refine (Proofs/Refine/PROGRESS.md has the concrete next steps).

## Not covered by any theorem, by design or not yet started
- Termination of the Rust run.
- The deployed binaries: the theorems are about the translation of this branch's source. a5a24329 differs
  (no -selfc, a debug histogram, search box z <= 24 instead of 26); 3a41c4b4 is an older kernel.
- Integer overflow: a release build wraps silently; a theorem about returning runs applies to a binary only with
  `overflow-checks = true`.
- Lower bounds need every even length below the bound.
