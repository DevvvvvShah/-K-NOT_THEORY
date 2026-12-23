# Code proof of `--preset rcFast`: where it stands (2026-12-23)

Target: the Aeneas output of the kernel never cuts the representative that `L42/MathPath/RcFast.rcFast_survivor`
provides (branch `claude/proof-rcfast`, merged into `claude/issues`). **Not reached.** The maths is proved for
prime knots; nothing yet shows the program computes it.

## Builds again on the rcFast kernel
Rel, Geo, Update2Split (now generated: `lean/U2rs/Proofs/gen_update2_split.py`), Update2, Curtain, Pend,
WalkDfs/Memo, WalkTables/BvTable, WalkTablesPrep/Dominate, Main, Sat, Refine/Enter.
All of this assumes the default options: `-lib` off (`Campaign.lib`), `-gwk 6`, `-gwsel 0` (hypotheses of
`gw_dominate_spec`, not yet threaded to the top).

## Fails, in the order to repair
1. The walk's cover bits moved from the low bits of `cinf` to a new array `cobl` (kernel `gw_sites`, cleanup at
   the end of `gwalk3`). `CinfTracked` / `CinfClean` must be joined by the same for `cobl`: clean before a walk,
   changes listed in `w_cl`, cleared after. Touches WalkTablesPrep/{Common,Sites,Collect,Dominate,Entries},
   WalkDfs/{Gwalk3,SitesProof}, Refine/{Node,StartNode,Enter,Step,Restore,TestsGw,Tree,CleanSites}.
2. WalkTables/Heuristic (subset tables), WalkDfs/Sound (walk search: `cobl` read, 10-bit keys).
3. Whatever those hide: the refinement top (Refine/Final) has not been rebuilt.

## Never proved, on any kernel
- `WalkFinish` (the walk search terminates successfully).
- Every option `rcFast` adds to the default: prime, stair, aotc, aotp, face, plane4, crank, cycleaf, tau 1, tauz,
  tauax, ax1d, hk/hkw, pre1, tour, reduce (the BFS reducer), lib (node and leaf), gwk 7 / gwsel 2 (`gw_select`),
  walk_hi = N/2+6, N other than 48.

## Also needed for a minimum-length statement
`lower_bound_pruned` needs a search at every even length below the bound, not at N alone.
