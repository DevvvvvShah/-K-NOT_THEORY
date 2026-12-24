import U2rs.Proofs.Leaf.Part1
import U2rs.Proofs.Leaf.Part2
import U2rs.Proofs.Leaf.Part3

/-! # Rust `full_ok` against L42 `leafOk`: the list-level part

`full_ok` (search.rs:1638) runs five tests on a finished word `dirs` (letters) and `pos` (vertices):
DMON4 (`dirs[n-1]^1 > dirs[0]`), `full_no_back` (no letter followed two places later by its inverse), `full_curtains`
(for two cyclically consecutive letters of one axis that are inverse, an occupied site next to the stretch),
`full_psi` (corner sites occupied), `full_counts` (z <= y <= x).

This file proves, on lists, the part of that model implied by L42's `leafOk` (Search.lean:765):
* DMON4 and the counts: identical tests (`leaf_dmon4`, `leaf_counts`);
* `NoBack` (full_no_back), from `leafOk` plus the named hypothesis `NoSameUTurn`;
* the curtain pairs (full_pair), from `leafOk` plus the named hypothesis `NoAdj`.

Named hypotheses (not yet proved here; they are facts about the search state at a leaf, to be discharged from the
distinctness of the placed vertices and from the cheap tests):
* `NoAdj w`: no cyclic adjacent reversal `w_{i+1} = rv w_i` (a closed walk through distinct vertices with
  `n >= 3` cannot reverse at once; for the search this follows from `headCheap`/`tailCheap` on the open ends and
  from distinctness at the closing letter);
* `NoSameUTurn w`: no `w_i = a, w_{i+1}` on the axis of `a`, `w_{i+2} = rv a` (a repeated vertex).

Not covered: `full_psi` (DMON7 corners) and the generated Aeneas function `full_ok` itself. -/
