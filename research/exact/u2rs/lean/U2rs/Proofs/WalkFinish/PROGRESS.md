# WalkFinish / TableHyps: done

`TableHyps` is proved (`GapWalk.tableHyps`), so `U2rs.Refine.campaign_misses_nothing_opts` and
`search_misses_nothing_opts` have no assumption about the walk search (axioms: propext, Classical.choice,
Quot.sound). `lake build U2rs` is green.

Scope: the options `Opts` (Refine/Node.lean), any split, and runs that return `ok`.

Order of the proof: Finish.lean (gw_finish control flow), Finish2.lean (caches and memos), Cells.lean, Sites.lean,
GapSite.lean (tables along the gap), TablesProof.lean (bounds), GapWalk.lean (relaxed system and walk).
