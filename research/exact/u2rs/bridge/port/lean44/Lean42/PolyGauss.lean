/-
  Lean42.PolyGauss -- the signed Gauss code of a polygon for the projection of direction (a, b), with
  crossing names that do not depend on how the vertices are numbered.

  Goal (TOPHYP_PLAN.md, milestone M1).  The number of colourings of a polygon (`colP`) must be unchanged by
  the generators of `Equiv`: translation, rotation of the vertex list, reversal, and Delta-moves.  This
  file does the first two.  The count is the one of `Lean42/Gauss.lean` (`colG`), applied to the code below.

  The projection.  For rationals a, b the point (x, y, z) is drawn at (x + a z, y + b z) (the projection
  along (-a, -b, 1)); of two points with the same drawing, the one with larger z is over.  Taking a, b
  as parameters (and not fixing them as `Diagram.lean` does) lets one theory serve every direction used
  in the executable test, `colDirs` of L42/Col/Check.lean (D = (Dx, Dy, Dz) with Dz > 0 is a = -Dx/Dz,
  b = -Dy/Dz).

  The code.  For an edge e and every other edge e' that shares no endpoint with e (a "non-adjacent"
  edge), the drawings of e and e' cross in at most one point that is interior to both (when it exists
  and is a proper crossing).  The crossing is named by the pair (over edge, under edge), a pair of pairs
  of points: the name is intrinsic, so renumbering the vertices does not change it.  The code lists, for
  each edge of the polygon in order, the events on that edge sorted by the parameter along the edge.
  An event says: which crossing, whether this edge is over there, and the sign of the crossing, `true`
  iff (direction of the over edge, direction of the under edge) is a positive basis of the plane.

  Two facts are used about this definition.
  * Rotating the vertex list rotates the list of edges, hence rotates the code (`gevs_rotate`).  The
    events on one edge do not depend on the order of the edge list when no two of them have the same
    parameter (a polygon regular for the projection: no triple point on an edge).
  * Translating the polygon renames the crossings by the translation of the edges (`gevs_translate`).
-/
import Lean42.Polygon
import Lean42.Gauss

namespace Lean42
open Quandles

/-! ## 1. Sorting events along an edge -/

/-- sort (parameter, data) pairs by the parameter -/
def sortPar {β : Type} (l : List (ℚ × β)) : List (ℚ × β) :=
  l.mergeSort fun x y => decide (x.1 ≤ y.1)

theorem sortPar_perm {β : Type} (l : List (ℚ × β)) : (sortPar l).Perm l :=
  List.mergeSort_perm _ _

theorem sortPar_pairwise {β : Type} (l : List (ℚ × β)) :
    (sortPar l).Pairwise fun x y => decide (x.1 ≤ y.1) = true :=
  List.pairwise_mergeSort (le := fun x y => decide (x.1 ≤ y.1))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) l

/-- two permutations of one list whose parameters are all different have the same sorted form -/
theorem sortPar_eq_of_perm {β : Type} {l l' : List (ℚ × β)} (h : l.Perm l')
    (hnd : (l.map Prod.fst).Nodup) : sortPar l = sortPar l' := by
  unfold sortPar
  have hp : (l.mergeSort fun x y => decide (x.1 ≤ y.1)).Perm (l'.mergeSort fun x y => decide (x.1 ≤ y.1)) :=
    (List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)
  refine List.Perm.eq_of_pairwise (le := fun x y => decide (x.1 ≤ y.1) = true) ?_
    (sortPar_pairwise l) (sortPar_pairwise l') hp
  intro a b ha hb hab hba
  simp only [decide_eq_true_eq] at hab hba
  have ha' : a ∈ l := (List.mergeSort_perm _ _).subset ha
  have hb' : b ∈ l := h.symm.subset ((List.mergeSort_perm _ _).subset hb)
  exact List.inj_on_of_nodup_map hnd ha' hb' (le_antisymm hab hba)

/-! ## 2. Crossings of two edges -/

/-- an edge is the pair of its end points -/
abbrev Edge := Pt × Pt

/-- the name of a crossing: (over edge, under edge) -/
abbrev CName := Edge × Edge

/-- the drawing of a point for the direction (a, b) -/
def prj (a b : ℚ) (p : Pt) : ℚ × ℚ := (p 0 + a * p 2, p 1 + b * p 2)

/-- for the drawings of two edges: the two direction vectors, their determinant, and the offset of the
    start of `e'` from the start of `e` -/
def pd (a b : ℚ) (e e' : Edge) : (ℚ × ℚ) × (ℚ × ℚ) × ℚ × (ℚ × ℚ) :=
  let p := prj a b e.1; let q := prj a b e.2; let p' := prj a b e'.1; let q' := prj a b e'.2
  let d := (q.1 - p.1, q.2 - p.2); let d' := (q'.1 - p'.1, q'.2 - p'.2)
  (d, d', d.1 * d'.2 - d.2 * d'.1, (p'.1 - p.1, p'.2 - p.2))

/-- the parameters (s, t) at which the two drawn lines meet, s along `e`, t along `e'` (when the lines are
    not parallel) -/
def prms (a b : ℚ) (e e' : Edge) : ℚ × ℚ :=
  let (d, d', den, w) := pd a b e e'
  ((w.1 * d'.2 - w.2 * d'.1) / den, (w.1 * d.2 - w.2 * d.1) / den)

/-- a proper crossing of the drawings of `e` and `e'`: the parameter `s` on `e`, `t` on `e'`, whether `e`
    is over there, and the sign (true iff (over direction, under direction) is a positive basis) -/
structure Xing where
  s : ℚ
  t : ℚ
  eOver : Bool
  pos : Bool

/-- the crossing of the drawings of `e` and `e'`, if they cross in a point interior to both -/
def xing (a b : ℚ) (e e' : Edge) : Option Xing :=
  let (_, _, den, _) := pd a b e e'
  if den = 0 then none else
  let (s, t) := prms a b e e'
  if 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 then
    let ze := e.1 2 + s * (e.2 2 - e.1 2)
    let ze' := e'.1 2 + t * (e'.2 2 - e'.1 2)
    let sg := decide (0 < den)
    if ze' < ze then some ⟨s, t, true, sg⟩ else some ⟨s, t, false, !sg⟩
  else none

/-- two edges share no end point (and are different) -/
def nonAdj (e e' : Edge) : Bool := decide (e ≠ e' ∧ e.2 ≠ e'.1 ∧ e'.2 ≠ e.1)

/-- the event on `e` coming from its crossing with `e'` -/
def evFrom (a b : ℚ) (e e' : Edge) : Option (ℚ × GEv CName) :=
  (xing a b e e').map fun x => (x.s, ⟨if x.eOver then (e, e') else (e', e), x.eOver, x.pos⟩)

/-- the events on the edge `e`, in the order of `es` (unsorted), with their parameters -/
def evOn (a b : ℚ) (es : List Edge) (e : Edge) : List (ℚ × GEv CName) :=
  es.filterMap fun e' => if nonAdj e e' then evFrom a b e e' else none

/-- the signed Gauss code of the edge list `es`: for each edge in order, its events sorted along it -/
def gevs (a b : ℚ) (es : List Edge) : List (GEv CName) :=
  es.flatMap fun e => (sortPar (evOn a b es e)).map Prod.snd

/-- no two events on one edge have the same parameter (no triple point; a regular projection) -/
def ParDistinct (a b : ℚ) (es : List Edge) : Prop :=
  ∀ e ∈ es, ((evOn a b es e).map Prod.fst).Nodup

/-- the number of colourings of the polygon `L` by the quandle `R` for the direction (a, b)

References (from memory, not confirmed): R. H. Crowell, R. H. Fox, *Introduction to Knot Theory*, 1963 (Fox
colourings); D. Joyce, *J. Pure Appl. Algebra* 23 (1982) 37-65, and S. V. Matveev, *Mat. Sb.* 119 (1982) (quandles). -/
def colP (R : Type) [Quandle R] [Fintype R] [DecidableEq R] [Inhabited R] (a b : ℚ) (L : List Pt) : ℕ :=
  colG R (gevs a b (edges L))

/-! ## 3. Rotation of the vertex list -/

theorem evOn_rotate (a b : ℚ) (es : List Edge) (e : Edge) :
    (evOn a b (es.rotate 1) e).Perm (evOn a b es e) := by
  unfold evOn
  exact (List.rotate_perm es 1).filterMap _

/-- rotating the edge list does not change the sorted events on an edge -/
theorem sortPar_evOn_rotate (a b : ℚ) (es : List Edge) (e : Edge)
    (hd : ((evOn a b es e).map Prod.fst).Nodup) :
    sortPar (evOn a b (es.rotate 1) e) = sortPar (evOn a b es e) :=
  (sortPar_eq_of_perm (evOn_rotate a b es e).symm hd).symm

/-- rotating the edge list rotates the Gauss code -/
theorem gevs_rotate (a b : ℚ) (es : List Edge) (hd : ParDistinct a b es) :
    ∃ k, gevs a b (es.rotate 1) = (gevs a b es).rotate k := by
  cases es with
  | nil => exact ⟨0, by simp [gevs]⟩
  | cons x t =>
    have hrot : (x :: t).rotate 1 = t ++ [x] := by simp [List.rotate_cons_succ]
    set g0 : Edge → List (GEv CName) := fun e => (sortPar (evOn a b (x :: t) e)).map Prod.snd with hg0
    refine ⟨(g0 x).length, ?_⟩
    have h1 : gevs a b ((x :: t).rotate 1) = ((x :: t).rotate 1).flatMap g0 := by
      unfold gevs
      apply List.flatMap_congr
      intro e he
      have he' : e ∈ x :: t := (List.mem_rotate).1 he
      simp only [hg0]
      rw [sortPar_evOn_rotate a b (x :: t) e (hd e he')]
    have h2 : gevs a b (x :: t) = g0 x ++ t.flatMap g0 := by
      unfold gevs; rw [List.flatMap_cons]
    rw [h1, hrot, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, h2,
      List.rotate_append_length_eq]

/-- rotating by one commutes with `zip` for lists of equal length -/
theorem zip_rotate_one {α β : Type} (l : List α) (m : List β) (h : l.length = m.length) :
    (l.zip m).rotate 1 = (l.rotate 1).zip (m.rotate 1) := by
  cases l with
  | nil => cases m <;> simp_all
  | cons x xs =>
    cases m with
    | nil => simp at h
    | cons y ys =>
      have hl : xs.length = ys.length := by simpa using h
      simp only [List.zip_cons_cons, List.rotate_cons_succ, List.rotate_zero]
      rw [List.zip_append hl]
      simp

/-- the edges of the rotated vertex list are the rotated edges -/
theorem edges_rotate (L : List Pt) : edges (L.rotate 1) = (edges L).rotate 1 := by
  rw [edges_eq_zip, edges_eq_zip, zip_rotate_one _ _ (by simp)]

/-- rotating the vertex list rotates the Gauss code, for a polygon with no triple point on an edge -/
theorem colP_gevs_rotate (a b : ℚ) (L : List Pt) (hd : ParDistinct a b (edges L)) :
    ∃ k, gevs a b (edges (L.rotate 1)) = (gevs a b (edges L)).rotate k := by
  rw [edges_rotate]
  exact gevs_rotate a b _ hd

/-- rotating the vertex list does not change the number of colourings -/
theorem colP_rotate (R : Type) [Quandle R] [Fintype R] [DecidableEq R] [Inhabited R] (a b : ℚ)
    (L : List Pt) (hd : ParDistinct a b (edges L)) : colP R a b (L.rotate 1) = colP R a b L := by
  obtain ⟨k, hk⟩ := colP_gevs_rotate a b L hd
  unfold colP
  rw [hk, colG_rotate]

/-! ## 4. Translation -/

/-- translate an edge -/
def tE (t : Pt) (e : Edge) : Edge := (e.1 + t, e.2 + t)

/-- translate the two edges of a crossing name -/
def tN (t : Pt) (n : CName) : CName := (tE t n.1, tE t n.2)

theorem tE_injective (t : Pt) : Function.Injective (tE t) := by
  intro e e' h
  simp only [tE, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 h.2

theorem tN_injective (t : Pt) : Function.Injective (tN t) := by
  intro n n' h
  simp only [tN, Prod.mk.injEq] at h
  exact Prod.ext (tE_injective t h.1) (tE_injective t h.2)

theorem pd_translate (a b : ℚ) (t : Pt) (e e' : Edge) : pd a b (tE t e) (tE t e') = pd a b e e' := by
  simp only [pd, prj, tE, Pi.add_apply, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> ring

theorem prms_translate (a b : ℚ) (t : Pt) (e e' : Edge) : prms a b (tE t e) (tE t e') = prms a b e e' := by
  unfold prms; rw [pd_translate]

theorem xing_translate (a b : ℚ) (t : Pt) (e e' : Edge) : xing a b (tE t e) (tE t e') = xing a b e e' := by
  unfold xing
  rw [pd_translate, prms_translate]
  simp only [tE, Pi.add_apply]
  have h1 : ∀ s : ℚ, (e.1 2 + t 2) + s * ((e.2 2 + t 2) - (e.1 2 + t 2)) =
      (e.1 2 + s * (e.2 2 - e.1 2)) + t 2 := fun s => by ring
  have h2 : ∀ s : ℚ, (e'.1 2 + t 2) + s * ((e'.2 2 + t 2) - (e'.1 2 + t 2)) =
      (e'.1 2 + s * (e'.2 2 - e'.1 2)) + t 2 := fun s => by ring
  simp only [h1, h2, add_lt_add_iff_right]

theorem nonAdj_translate (t : Pt) (e e' : Edge) : nonAdj (tE t e) (tE t e') = nonAdj e e' := by
  unfold nonAdj
  have hi := tE_injective t
  simp only [decide_eq_decide]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun h => h1 (by rw [h]), fun h => h2 ?_, fun h => h3 ?_⟩
    · simp only [tE, h]
    · simp only [tE, h]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun h => h1 (hi h), fun h => h2 ?_, fun h => h3 ?_⟩
    · simpa [tE] using h
    · simpa [tE] using h

theorem evFrom_translate (a b : ℚ) (t : Pt) (e e' : Edge) :
    evFrom a b (tE t e) (tE t e') = (evFrom a b e e').map fun x => (x.1, x.2.rename (tN t)) := by
  unfold evFrom
  rw [xing_translate]
  cases xing a b e e' with
  | none => rfl
  | some x =>
    simp only [Option.map_some, GEv.rename, tN]
    split_ifs <;> rfl

/-- renaming the data of an (parameter, event) pair -/
def renEv (t : Pt) (x : ℚ × GEv CName) : ℚ × GEv CName := (x.1, x.2.rename (tN t))

theorem evOn_translate (a b : ℚ) (t : Pt) (es : List Edge) (e : Edge) :
    evOn a b (es.map (tE t)) (tE t e) = (evOn a b es e).map (renEv t) := by
  unfold evOn
  rw [List.filterMap_map, List.map_filterMap]
  apply List.filterMap_congr
  intro e' _
  simp only [Function.comp, nonAdj_translate]
  split_ifs
  · rw [evFrom_translate]; rfl
  · rfl

theorem sortPar_map_renEv (t : Pt) (l : List (ℚ × GEv CName)) :
    sortPar (l.map (renEv t)) = (sortPar l).map (renEv t) := by
  unfold sortPar
  exact (List.map_mergeSort (f := renEv t) (fun a _ b _ => rfl)).symm

theorem gevs_translate (a b : ℚ) (t : Pt) (es : List Edge) :
    gevs a b (es.map (tE t)) = (gevs a b es).map (GEv.rename (tN t)) := by
  unfold gevs
  rw [List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro e _
  rw [evOn_translate, sortPar_map_renEv, List.map_map, List.map_map]
  rfl

theorem parDistinct_translate (a b : ℚ) (t : Pt) (es : List Edge) :
    ParDistinct a b (es.map (tE t)) ↔ ParDistinct a b es := by
  unfold ParDistinct
  constructor
  · intro h e he
    have := h (tE t e) (List.mem_map_of_mem he)
    rw [evOn_translate, List.map_map] at this
    exact this
  · intro h e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    rw [evOn_translate, List.map_map]
    exact h e he

theorem edges_translate (t : Pt) (L : List Pt) : edges (L.map (· + t)) = (edges L).map (tE t) := by
  rw [edges_map]
  rfl

/-- translating the polygon does not change the number of colourings -/
theorem colP_translate (R : Type) [Quandle R] [Fintype R] [DecidableEq R] [Inhabited R] (a b : ℚ)
    (t : Pt) (L : List Pt) : colP R a b (L.map (· + t)) = colP R a b L := by
  unfold colP
  rw [edges_translate, gevs_translate]
  exact colG_rename (tN t) (tN_injective t) _

#print axioms colP_rotate
#print axioms colP_translate

end Lean42
