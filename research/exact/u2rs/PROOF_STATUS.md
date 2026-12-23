# Code proof of `--preset rcFast`: where it stands (2026-12-23)

Target: the Aeneas output of the kernel never cuts the representative that `L42/MathPath/RcFast.rcFast_survivor`
provides (branch `claude/proof-rcfast`, merged into `claude/issues`). **Not reached.** The maths is proved for
prime knots; nothing yet shows the program computes it.

## Builds (checked 2026-12-23)
`lake build U2rs` succeeds. `Refine.campaign_misses_nothing` holds for the default options at N = 48 (axioms:
propext, Classical.choice, Quot.sound), assuming `WalkFinish`. `Campaign` pins `-lib` off, `-gwk 6`, `-gwsel 0`,
`-selfc` off. `Proofs/Lib` proves the `-lib` node and leaf rules (`upd_lib_spec`, `lib_leaf_ok_spec`), not yet
connected to the top theorem (needs `224 ≤ obs.length` and `LibLeaf` from the leaf construction).

## Never proved, on any kernel
- `WalkFinish` (the walk search terminates successfully).
- Every option `rcFast` adds to the default: prime, stair, aotc, aotp, face, plane4, crank, cycleaf, tau 1, tauz,
  tauax, ax1d, hk/hkw, pre1, tour, reduce (the BFS reducer), lib (node and leaf), gwk 7 / gwsel 2 (`gw_select`),
  walk_hi = N/2+6, N other than 48.

## Also needed for a minimum-length statement
`lower_bound_pruned` needs a search at every even length below the bound, not at N alone.
