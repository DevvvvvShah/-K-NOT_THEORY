# Code proof of `--preset rcFast`: where it stands (2026-12-23)

Target: the Aeneas output of the kernel never cuts the representative that `L42/MathPath/RcFast.rcFast_survivor`
provides (branch `claude/proof-rcfast`, merged into `claude/issues`). **Not reached.** The maths is proved for
prime knots; nothing yet shows the program computes it.

## Proved (checked 2026-12-23)
`Refine.campaign_misses_nothing_final` and `search_misses_nothing_final` (Proofs/WalkFinish/GapWalk.lean), axioms
propext, Classical.choice, Quot.sound, no assumption about the walk search. For the options pinned by `Campaign`
(N = 48, default cap and selection, none of rcFast's additions): some task listed by `collect_prefixes 12` outputs
`w`, for every `Survive`, `TauOK` word of length 48, in every run that returns. Termination is not proved.

Proved at node/leaf level, not yet wired to the top: -lib, -face, -crank, -cycleaf, -prime, -stair, -plane4,
-tau 1, -tauz, -tauax, -reduce (never drops the representative), walk obligation selection (any -gwk <= 10, -gwsel),
-aotc, -aotp, -pre1, -ax1d, -tour, -hk/-hkw.

## Wired since (claude/uproof-wire, Proofs/Refine/PROGRESS.md)
`campaign_misses_nothing_opts` also covers -cycleaf, -reduce, -face (without -prime), -gwk <= 10, -gwsel and
walk_hi <= 30, under `WordHyps`.  Since claude/uproof-wire2 it also covers -crank and -lib.  The other options, including the preset's face with prime, are still off.  The two
sections around this one are older and list some of these as unwired.

## Covered by `campaign_misses_nothing_opts` (2026-12-23)
-cycleaf, -reduce, -face (with -prime off), -gwk <= 10 / any -gwsel, walk_hi <= 30, -tour (-hk <= 8, -hkw), -pre1,
-ax1d; -aotc/-aotp only with -prime off, where they do nothing. Still pinned off: -lib, -crank, -prime, -stair,
-plane4, -tau 1 (-tauz, -tauax), N other than 48. So it does not yet cover the rcFast preset.

## Joined to the maths (2026-12-23), research/exact/u2rs/bridge (`cd bridge && lake build`)
`U2rsBridge.campaign_finds_prime_knot`: for a prime knot type whose shortest length is 48, some task listed by
`collect_prefixes 12` outputs a word of that type in every returning run (options `Opts`; axioms standard).
`lower_bound_of_campaign48` adds the colour test: bound `t.L <= 50` if the shorter even lengths are separated
(hypothesis `hshort`, not supplied by any code theorem) and every 48-letter output is separated.
25 `lean`/`lean44` files have repaired copies under `bridge/port` for Lean 4.36; a change to an original with a
copy must be ported again.

## Never proved, on any kernel
- Termination of the Rust run (the theorems are about runs that return).
- Every option `rcFast` adds to the default: prime, stair, aotc, aotp, face, plane4, crank, cycleaf, tau 1, tauz,
  tauax, ax1d, hk/hkw, pre1, tour, reduce (the BFS reducer), lib (node and leaf), gwk 7 / gwsel 2 (`gw_select`),
  walk_hi = N/2+6, N other than 48.

## Also needed for a minimum-length statement
`lower_bound_pruned` needs a search at every even length below the bound, not at N alone.
