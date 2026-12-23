# WalkFinish / TableHyps: progress

Goal: `TableHyps` (Finish2.lean), so that `campaign_misses_nothing` holds with no assumption.

## Checks (committed, `lake build U2rs` green up to TablesProof)
- Cells.lean: the sites `gw_collect` lists are distinct.
- Sites.lean: `gw_sites_full` (the site table).
- GapSite.lean: `gapT_atSites` (the tables against the gap of `w`).
- TablesProof.lean: `wh_gap` (w_h never cuts the gap, both branches), `wc_gap` (wc_pass passes on the gap).

## Left
- GapWalk.lean (WIP, not in U2rs.lean yet): builds env and the walk, proves `tableHyps` and
  `campaign_misses_nothing_final`. Written in full; fixing its compile errors.

## Next step
`lake env lean U2rs/Proofs/WalkFinish/GapWalk.lean`, fix errors, add it to U2rs.lean, `#print axioms`.
(lf.py cannot stub WalkTables/BvD.lean line 48, so lf.py check fails for modules that import it.)
