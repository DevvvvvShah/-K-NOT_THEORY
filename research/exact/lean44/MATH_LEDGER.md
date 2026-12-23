# Ledger: the mathematics behind the search, and what is proved in Lean

Goal: every mathematical lemma that the algorithm relies on is a Lean theorem. This is about the mathematics, not the
Rust code. "Proved" means: in a file that `L42/LemmaM/check.sh` reports as OK, axioms propext, Classical.choice, Quot.sound.

| Rule or lemma | Flags | Where | State |
|---|---|---|---|
| Knot classes closed under rotation, reversal, symmetry, flips, U-turns | all | `Lean42.knotClass` | proved |
| Normal form DMON1-7, tau, composed moves, face rule, jointly | base, `-tau`, `-lib`, `-face` | `representative_kept` (L42/Reduce.lean) | proved |
| Two-ended search complete; GW3 walk bound | base, `-walk` | `search_complete`, `gwSound` | proved |
| Per-plane travel and debt | `-aotc -aotp -aotm` | L42/SP/Aot.lean, Plane.lean | proved |
| Two-crossed plane gives two runs | `-stair -onemax` | LemmaM/Runs.lean | proved |
| Lemma M; onemax; outer stair | `-stair`, `-onemax` | LemmaM/Main.lean `lemma_M`, `onemax_bottom`, `onemax_top`, `outer_stair` | proved |
| Lemma 3 (interior planes) for prime knots | `-prime`, `-aotp` | MathPath/Main.lean `prime_planes` | proved, for `PlanePrime` knots |
| One shortest word passes all the rules at once | all | MathPath/Main.lean `one_word_all_rules` | proved, for `PlanePrime` knots |
| Lower bound | | MathPath/Main.lean `lower_bound_main` | proved from the inputs below |
| The tau ray met: z = 1/2 crossed 4 times | `-tauz` | LemmaM/Main.lean `tauz_crossings` | proved |
| F2, all axes, both sides, cyclic | `-plane4`, `-cycleaf` | MathPath/Face2.lean `plane4`, `no_faceG_cyclic` | proved |
| Crankshaft, jointly with the normal form | `-crank`, `-cycleaf` | MathPath/NormalFormMain.lean `joint_normal_form` | proved |
| Colour counts are invariants | identification | MathPath/ColourMain.lean `colour_invariant` | proved |
| Held-Karp and spanning-tree bounds | tour, `-hk -hkw` | MathPath/Travel.lean `route`, `tree` | proved |
| Escape-window bound | `-ax1d` | MathPath/Travel.lean `window` | proved |
| Leaf reducer: reachable shorter word | reducer | `reach_class` | proved |

Flags of `--preset rcFull` with no row of their own: `-pre1` and `-tauax` are weaker forms or special cases of the travel
bound (`-aot -aotm -aotc`); `-mstonly`, `-tourcap`, `-walkc`, `-w3*`, `-gwlim` choose which valid bound is evaluated;
`-alt`, `-adapt`, `-split` choose the end that is extended (`search_complete` holds for every choice).

| Pruned two-ended search complete, for any mix of sound rules and any choice of end; its lower bound | all | MathPath/Pruned.lean `pruned_search_finds`, `lower_bound_pruned` | proved, for `PlanePrime` knots |
| Open obligations are met in the gap; route and tree cuts are sound | `-tour -hk -hkw -crank -lib` | MathPath/Pruned.lean `gap_obligations`, `gap_route`, `gap_tree` | proved |
| Cuts at a node: requirement table (2 or 4 crossings, bad levels, tau), owed crossings, route over planes, window, parity and order | `-prime -stair -plane4 -tauz -aotc -aotp -ax1d -pre1` | MathPath/Cuts.lean `four_of_levels`, `tau_four`, `gap_owed`, `gap_route_planes`, `gap_axis`, `gap_window`, `three_axes` | proved |
| Obligation cells of crankshaft, library (table checked by the kernel) and tau | `-crank -lib -tau` | MathPath/Cuts.lean `crank_cells`, `lib_cells`, `ray_cells` | proved |
| Same completeness and lower bounds for any knot, prime or not, without the interior plane rule | all but `-prime` and what needs it | MathPath/NoPrime.lean `search_finds_any_knot`, `lower_bound_any_knot`, `lower_bound_main_any_knot` | proved, no primeness |

## `--preset rcFast` (added 2026-12-23)

`rcFast` is `rcFull` with `-gwk 7 -gwsel 2` and the walk run up to r1 = N/2+6.  Length <= 52.

| Test | Where | State |
|---|---|---|
| any cap and any choice of walk obligations (`-gwk`, `-gwsel`), any walk window | Walk `gap_heuristic`, StepTests `walk_witness` | proved |
| walk detour heuristic (`d_chunk`), tail entry (`ent_dist`), no `x x̄` / `x y x̄` | Walk `detour`, `tail_leg`, `no_back`, `no_hook` | proved |
| axis-count test (`wc_pass`) | Walk `wc_sorted` with Cuts `gap_window` at the longer head | proved |
| start-of-word rule, first letter not u, running axis counts | StepTests `start_rules`, `count_rule` | proved |
| one shortest word of a prime knot type passes all of the above and all rules at once | RcFast `rcFast_survivor` | proved |

Not proved here:
- That the walk's DFS with its dominance memo and dead-direction bits, and the Held-Karp table, compute what these
  statements say (`memo_mono` is only the monotonicity they rest on).  This is about the program, like the rest of
  the u2rs proofs.
- *Textbook prime implies `PlanePrime`* (below): cited, not proved.
- Composite knots: the plane rules do **not** keep them, so no statement for them holds with `-prime`.
- `length n` means: n is the shortest length of the type.  A search at length N says nothing by itself about words
  shorter than N; the lower bound needs a run at every even length below the bound (`lower_bound_pruned`, `hsep`).

Everything is built by `lake build L42.MathPath.NoPrime`.  Not part of this ledger: that the Rust program implements these
rules and visits every word that passes them (the u2rs proofs).  `CompCert2` is about the Lean search of L42/Search.lean.

Facts that stay inputs, not lemmas of the algorithm:
- *The knot K is prime* (`PlanePrime P`). The results are about prime knots only (campaign with P=1); composite targets get no bound
  from a search with the plane rule. It is used by `-prime`, `-stair` at interior planes, `-aotp` with debt 4 and `-plane4`'s widening.
  Two things are cited, NOT proved in Lean:
  1. each target is prime in the textbook sense (knot tables);
  2. textbook prime implies `PlanePrime P`. Textbook (Lickorish, Ch. 2): a sphere that meets K transversally in two points bounds a ball
     on one side that meets K in an unknotted arc. `PlanePrime`: for a polygon of type K (up to a lattice symmetry) that meets a horizontal plane in just two points X, Y,
     with an arc on each side, one of the arcs can be brought to the segment XY by triangle moves inside its closed half-space, X and Y fixed.
     Sketch: the plane with the point at infinity is such a sphere, so one arc is unknotted in its half-space; an unknotted arc is
     isotopic there, ends fixed, to the segment, and a piecewise linear isotopy is a sequence of triangle moves.
  Without the plane rule neither is needed (MathPath/NoPrime.lean).
- *The campaign's computation* (`CompCert2`) and the reference colour counts (`refCheck`), which are finite computations.

## Proof plans (all done; rules as in LEMMA_M_PLAN.md, "Working rules"; statements in L42/MathPath/Defs.lean)

### Prime.lean: `theorem plane (hS : SweepStmt) (hG : GeodesicStmt) (hR : RunsStmt) : PlaneStmt`
1. `glue`: for l an arc X..Y (ArcSimple, points with h ≤ σ hz) and lo strictly on the other side with Y::lo++[X] ArcSimple, lo ≠ [],
   the closed polygon l ++ lo is Simple: its edges are chain l ++ chain (Y::lo++[X]); a common point of the two parts is at
   height h, hence X or Y.
2. An `ArcMove` of l gives a DeltaMove of the rotated polygon: the triangle lies in the closed half-space, the lower part meets it at most
   in X, Y, which are points of the arc. So ArcTrivial gives Equiv (X::(up ++ Y::lo)) (X::Y::lo) and Simple of the latter. Induct on
   EqvGen carrying: first point X, last Y, all heights fine, ArcSimple. The case [X,Y] itself is ArcSimple.
3. For a shortest word w with crossCount w A p < 4 and vertices below p and above p+1: Runs gives a twice crossed
   plane. Use a lattice symmetry and a rotation (`knotClass`) to make A the z-axis and the upper run a prefix s, as in LemmaM's NormStmt. X and Y are the midpoints
   of the two crossing edges (put on with bisections, see `StepBisect`, `Simple`; or `DeltaMove` with a degenerate triangle).
4. PlanePrime says upper or lower is trivial; the lower case is the upper case for the reflected word (compose f with the z-reflection).
5. Trivial upper arc: polygon ~ X::Y::lo. `hS` applied to X::([A] ++ ([B] ++ Y::lo)) (heights X < A = B > Y) gives
   the polygon with the segment A B, and `hG` the lattice word with a geodesic from A to B. Minimality: |s| ≤ dist(A,B). But s climbs from level p+1 to a level ≥ p+2 and back, so
   |s| ≥ dist(A,B) + 2. Contradiction. `L42/LemmaM/Assembly.lean` has the word-level half of this argument (`exists_ell`, `usum_dist`, `norm`): copy from it freely.
   If A = B the upper arc has a repeated vertex, excluded by Nodup.

### Crank.lean: `theorem joint : JointStmt`
1. `crank_type`: if w = pre ++ 4 :: replicate k b ++ 5 :: post (after rotation) and the k+1 points P+c+tb are free, then the word with c b^k (rev c) in place of 4 b^k 5 is a polygon of
   the same KnotType. Four Delta moves at the polygon level (U0=P+u, U1=Q+u, C0=P+c, C1=Q+c, bar straightened first by
   flat moves): P U0 U1 Q -> P C0 U0 U1 Q -> P C0 U1 Q -> P C0 U1 C1 Q -> P C0 C1 Q. The middle triangles lie in the diagonal plane x_u + x_c = const, which a
   unit lattice edge meets only in a lattice point or in an edge along b, so only the columns of U and C matter. The points P+tb and P+u+c+tb may be occupied: do
   not pass through them.
2. psi_Z drops by k+1; axis counts change by -2 (z), +2 (axis of c); if y and x get out of order they were equal, and the x-y swap (keeps psi_Z) sorts them.
3. `joint`: repeat the proof of `representative_kept` / `exists_survivor3` (L42/Reduce.lean) and add CrankOK from hmin3 (least psi_Z among sorted shortest words of the type).

### Colour.lean: `theorem colour : ColourStmt`
1. Generalise `step_colP`, `chain_colP` (Lean42/Chain.lean) and `colP_equiv` (Lean42/TopHypProof.lean) from R7 to any finite quandle R: the steps `delta_coll`, `delta_colEq`, `colP_rotate`,
   `colP_translate` already take R. Reversal: avoid it by splitting `Equiv P Q` into an orientation-preserving relation to Q or to Q.reverse (Delta moves, rotation, translation
   commute with reversal up to rotation). `refCheck` covers both orientations.
2. The quandle of an `LQ`: Fin k → ZMod p with x ▷ y = T x + (1-T) y or its inverse; match the convention of `L42.Col.qRows` and `Lean42.Gauss`.
3. Bridge: colCount q cs = colP (quandle of q) at D for a regular diagram, both inequalities (Lean42/Match.lean, ColSem.lean `colG_le_card`, ColLower.lean `card_le_colG`, FoxBridge.lean and CertLink.lean are the model for Z/7 and Len52's diagram;
   L42.Col.diagram has the same algorithm: relate it to Len52's by definitional comparison). cs = [] separately: then the code is empty, colP = p^k, which is not allowed.
4. Symmetry images: `isSym_table`, `wpoly_map` as in `topHyp6_P36`.

### Travel.lean: `theorem route : RouteStmt`, `tree : TreeStmt`, `window : WindowStmt`
Order the sites by first visiting time; dist1 between two times is at most their difference (triangle inequality). The tree is the visiting path, hung from index 0.
Window: i = number of j with b j ≥ min g; everything after i is met above; then the one-axis travel bound from the least to the greatest value.
