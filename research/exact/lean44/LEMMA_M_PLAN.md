# Lemma M, onemax and the outer stair rule: proof plan

**Lemma M.** Let w be a shortest word of a knot type. If a mid-plane is crossed exactly twice and one
side of it, seen from the plane, goes weakly up and then weakly down, that side is a geodesic.
No primeness is used. Consequences: *onemax* (the two outermost mid-planes of an axis are not both crossed
only twice) and the *outer stair* rule (an outermost level visited once is a monotone lattice path).

Not covered: the plane rule at interior planes (`PlaneHyp`, Lemma 3 of PROOF.md). It needs connected sums
and primeness and does not follow from Lemma M.

Exact statements: `L42/LemmaM/Defs.lean` (compiles; read-only). One file per task:

| File | Proves | May assume (as a hypothesis) |
|---|---|---|
| Sweep.lean | `theorem sweep : SweepStmt` | |
| TiltSimple.lean | `theorem tiltSimple : TiltSimpleStmt` | |
| TiltEquiv.lean | `theorem tiltEquiv (h : TiltSimpleStmt) : TiltEquivStmt` | TiltSimple |
| Geodesic.lean | `theorem geodesic : GeodesicStmt` | |
| Runs.lean | `theorem runs : RunsStmt` | |
| Rules.lean | `theorem onemaxBot (hM : LemmaMStmt) (hR : RunsStmt) : OnemaxBotStmt`, `onemaxTop`, `outerStair` likewise | LemmaM, Runs |
| Reduce.lean | `theorem lemmaM (h : NormStmt) : LemmaMStmt` | Norm |
| Assembly.lean (coordinator) | `NormStmt` from the four geometric results | |

## Working rules (all tasks)

1. Work in `/home/user/chai314/wt-lemmam/research/exact/lean44`. Create and edit ONLY your own file(s), plus
   scratch files under your own folder `/tmp/claude-0/s/007451722107/scratchpad/lm_<file>/`. Never edit Defs.lean or any
   existing file. No git commands that change anything (no add, commit, stash, checkout); the coordinator commits.
2. Start: `import L42.LemmaM.Defs` (plus Lean42/L42 modules you need), `namespace Lean42.LemmaM`,
   `open Lean42 Lean42.Spec`. `Equiv` here is `Lean42.Equiv` (polygons), not Mathlib's.
3. Check with `L42/LemmaM/check.sh L42/LemmaM/<File>.lean [theorem names]`. Only a verdict line `== OK` counts as
   verified. No output, a timeout or a kill means NOT verified. Finish with the check that prints
   the axioms: only propext, Classical.choice, Quot.sound are allowed.
4. The finished file has no `sorry`, `axiom`, `native_decide`, `admit`. While working, `sorry` is a good
   tool: first write all lemma statements with `sorry`, check that the final theorem follows, then fill them.
5. Test one lemma at a time in a small scratch file (it checks in seconds). Don't recheck a long
   file after each small edit. On failure read the actual goal before editing.
   If the same lemma fails about 5 times, change the approach (split it, restate it more abstractly).
6. Never change a target statement. If one looks false, stop and report a concrete counterexample.
7. Report honestly: what is `== OK`, what still has `sorry`, and the exact remaining goals.
8. Never run `lake build` or `lake clean`, and don't start agents. The check script limits parallel runs.
9. Project: Lean 4.25.2 with Mathlib. `autoImplicit` is false. Points are `Pt = Fin 3 → ℚ`; use `mem_seg`,
   `mem_tri` (Lean42/Geom.lean) to get coefficients, then `congrFun h i` for coordinates, then `nlinarith`/`linarith`.

Reusable: Lean42/Polygon.lean (`edges`, `Simple`, rotation lemmas), Delta.lean (`DeltaMove`, `deltaMove_mk`,
`Equiv.*`, `Simple.map`), Lat.lean (`LatPoly`, `edge_det`, `lat_pt_on_edge`, `latPoly_simple`), Moves.lean
(`flip_equiv`, `uturn_equiv`: model proofs of Delta moves), Words.lean (`wpoly`, `ptwalk`, `toPt_vtx`,
`isPolygon_iff`, `simple_wpoly`), Knot.lean (`knotClass`), L42/SP/Plane.lean (crossing counts).

A Delta move `a::b::R -> a::c::b::R` needs both simple and `tri a b c ∩ pset P = seg a b`, P the polygon
WITHOUT c. Degenerate (flat) triangles are allowed, so putting a point on an edge is a move.
Moves at another place in the list: rotate first (`Equiv.rotate`), also show `Simple` is rotation invariant.

## Sweep.lean

First prove, with every `R ≠ []`:
- `simple_rotate`: Simple L ↔ Simple (L.rotate k).
- `bisect`: Simple (u::v::R), x ∈ seg u v, x ≠ u, x ≠ v ⇒ Simple (u::x::v::R) ∧ Equiv (u::v::R) (u::x::v::R).
- `cap`: Simple (u::t::v::R), hz u = hz v < hz t, all of R lower than hz u ⇒ Simple (u::v::R) ∧ Equiv.
  The triangle u v t lies at heights ≥ hz u; the rest is lower except where it touches u and v.
- `ladder`: Simple (a'::a::b::b'::R), hz a' = hz b' < hz a = hz b, R lower than hz a' ⇒ Simple (a'::b'::R) ∧ Equiv.
  Remove a across triangle a' a b, then b across a' b b' (this is `cap`). For the first, segment b b' must meet the
  triangle a' a b only in b. If it met it elsewhere, b' - a' = -c (b - a) with c > 0, and then the edges
  [a',a] and [b,b'] would cross, against Simple. New edge a'b against b b': only b is common since the heights
  on both are strictly monotone and b' ≠ a'.
Then the theorem by strong induction on the measure 2*(up.length + down.length) + (0 if the junction is flat, else 1).
Let a = last vertex of a0::up, b = first of down++[b0]; a' before a, b' after b. The list is rotated so that the arc's top
comes first; everything outside the top four vertices is lower than max (hz a') (hz b').
- up = down = []: nothing to do.
- a and b at different heights, say a higher (the other case is the mirror; use `Equiv.reverse` or repeat):
  let h = max (hz a') (hz b). Put a point at height h on the edge [a',a] or [a,b] whose lower end is
  below h (if hz a' = hz b no point is needed), then `cap` removes a. If the point is on [a',a] the junction is now flat with the
  same number of arc vertices; if it is on [a,b], up lost a and down gained the point: flat again, same number.
  If hz a' = hz b the number drops.
- a and b at the same height (so both up and down are nonempty): if hz a' = hz b', `ladder` drops two vertices. If hz a' > hz b',
  put a point on [b,b'] at height hz a', then `ladder` drops one vertex in all. Mirror otherwise.

## TiltSimple.lean

Lattice polygon L, new vertices v + δ(v) e_z with 0 ≤ δ < 1/2. Distinct vertices stay distinct (integer part).
Edges of L are unit steps. For two different edges [u,v], [u',v'] take a common point x of the raised edges:
x = (1-s)(lift u)+s(lift v) = (1-t)(lift u')+t(lift v').
- both horizontal: levels are integers and δ < 1/2, so same level; the xy-parts of the original edges then meet, so the
  original edges have the common point (1-s)u+s v (heights equal: same level), and Simple L (`latPoly_simple`) says it is an endpoint of both.
  So s, t ∈ {0,1} and x is the raised endpoint.
- both vertical: same column. If they share no vertex the heights are apart: [k, k+3/2) and [k+2, ..). If they share v,
  it is the middle one (vertices distinct), and heights below/above lift v meet only there.
- one vertical (column c, from level k to k+1), one horizontal at level l: l = k or k+1; the horizontal one meets column c only at an end point,
  because its xy-part is a unit lattice step; that end point is a vertex of L in column c at level k or k+1, so by Nodup it is an end of
  the vertical edge, and x is its raise.
A good way: write lemmas about integers and rationals (s in [0,1], integer coordinates) first, then assemble.

## TiltEquiv.lean

Raise one vertex at a time. Induct over a prefix (or a Finset of already raised vertices) with
δ_i = δ on the raised ones, 0 elsewhere; `TiltSimpleStmt` gives Simple at every stage. One stage: v has height offset 0,
v' = v + η e_z, 0 < η < 1/2 (η = 0: nothing); its neighbours u, w may be raised already. Rotate to put u, v, w first. Show
Equiv (u::v::w::R) (u::v'::w::R):
- original w is not directly above v and original u is not directly below v: insert v' between u and v
  (triangle u v v'), then remove v (triangle v' w v).
- otherwise insert v' between v and w (triangle v w v'), then remove v (triangle u v' v). Here either w is above v (v' lies on the
  edge v w: a flat triangle) or u is below v (v lies on the segment u v': flat).
The five-vertex polygon must be simple and the triangles must meet the polygon only in the replaced edge. All triangles lie in
a vertical plane over a unit lattice edge at v; another edge meets such a thin region (heights within the raised edge)
only as in the TiltSimple analysis. Useful trick: prove a general lemma "a point of a raised edge not at v, lying in the
thin triangle, is impossible" from TiltSimple applied to many δ at once: a point of triangle u v v'
other than on the column of v lies on the segment from u to v + s η e_z for some s ∈ [0,1], that is, on an edge of the polygon
raised by another admissible δ, and TiltSimple for THAT δ gives disjointness from all other edges. This
avoids almost all case analysis. The column of v itself (points v + s e_z, 0 ≤ s ≤ η) is handled the same way: they are the vertex v itself for
the δ with value s at v.

## Geodesic.lean

g = ell i dx j dy; vertices of 0 and B = usum g and all of g lie at height 0; the rest is lower.
1. `IsPolygon (g ++ r)` through `isPolygon_iff` / vset facts: g's points are distinct (monotone path), at height 0; the others are lower and distinct;
   length ≥ 4 because r goes from height 0 to below and back and must also move horizontally.
2. `simple_wpoly` gives Simple for the lattice polygon. Remove g's inner points one at a time. General lemma: Simple (p::q::t::R)
   with hz p = hz q = hz t = 0, R nonempty and lower than 0, p ≠ t, and q not making a backtrack
   ⇒ Simple (p::t::R) and Equiv: the triangle is at height 0 where the rest only has p and t. If inner points
   of g remain at height 0, they are in R: so generalise: remove points in the straight dx-run first (q on seg p t: a flat triangle, no condition on R
   beyond Simple), then the dy-run, then the corner (now R is really lower).
   Lemma for flat removal: Simple (p::q::t::R), q ∈ seg p t ⇒ Simple (p::t::R) ∧ Equiv, for 3 ≤ (p::t::R).length.

## Runs.lean

Use `Gw`, `Gw_per`, `Gw_step`, `crossCount_eq`, `total_even`, `total_pos`, `crS_add`, `crS_par`, `crS_pos`, `crS_shift` of L42/SP/Plane.lean.
crossCount is even and positive, so < 4 gives 2. Take a cyclic start a where side changes from ≤ p to ≥ p+1 (it exists because both sides occur);
let m be maximal such that a..a+m are all ≥ p+1. The change into a and the change out after a+m use up both crossings, so all of
a+m+1..a+N-1 are ≤ p (else there is a third crossing). End vertices have level exactly p+1 (steps change a level by at most 1).
The same with ≤ p for the third part. Prove one general lemma about a periodic Nat → Int function and apply it to G and to -G (or 1-G).

## Rules.lean

- onemaxBot: suppose both counts are < 4. RunsStmt at plane p+1 (below: levels ≤ p+1) gives a run a..a+m with ends at level p+1 and
  all others ≥ p+2. RunsStmt at plane p says that the vertices of level p are one cyclic run; it lies inside a..a+m, so the levels along the run are p+1..p+1, p..p, p+1..p+1
  (each block nonempty). LemmaMStmt with σ = -1, c = -(p+1), k = first index of level p, gives m = dist1 of the
  ends. But the ends are both at level p+1 and the path has at least two steps along axis A, so m ≥ dist1 + 2. Contradiction.
- onemaxTop: the mirror statement; do it with σ = 1, not by transforming words.
- outerStair: RunsStmt gives the run; all its levels equal q, so LemmaMStmt applies with k = 0: m = dist1. A path of m unit steps with m = dist1 of its ends cannot use a
  direction and its opposite: each coordinate difference is (#plus - #minus), and m = Σ(#plus + #minus).
  Lemma needed: vtx (t+1) = vtx t + unit (dir t), cyclically (closing step included).

## Reduce.lean

Given w, A, σ, a, m, k as in LemmaMStmt. (1) Rotate by a (`(knotClass P).rot`, iterate): w1 with vtx w1 t = cv w a t - cv w a 0;
length unchanged, so still Shortest. (2) Apply an IsSym f taking axis A with sign σ to +z (write f as an explicit table for each of the six cases):
z of the new vertex t = σ*(crd A (cv w a t) - crd A (cv w a 0)), and |x|+|y| of the new vertex equals the sum of |other two differences|.
Prove these by induction from `vtx (d::w)` step lemmas. (3) Split w2 = take m ++ drop m and apply NormStmt. The A-difference of the ends is 0, so dist1 is the
sum of the other two.
