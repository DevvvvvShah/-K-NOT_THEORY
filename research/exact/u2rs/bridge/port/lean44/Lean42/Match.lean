/-
  Lean42.Match -- the Gauss code of `Len52.diagram` is the Gauss code of `PolyGauss`.  Step M2c-iii of TOPHYP_PLAN.md.

  Both lists are written as lists of events with a key (edge number, parameter on the edge) in the order of the key:
  `gevs` lists, edge by edge, the events sorted along the edge; `codeOf` lists the passages sorted by the key.  Two
  strictly sorted lists with the same elements are equal; the elements are compared through the pair lemmas of
  `PairBridge.lean`.
-/
import Lean42.ListBridge
import Lean42.Rm
import Lean42.ClassTransfer
import Lean42.Words

namespace Lean42
open Len52

/-- forget the sign of an event -/
def GEv.noPos {ν : Type} (e : GEv ν) : GEv ν := ⟨e.cid, e.over, true⟩

/-- the key of an event on edge `i` at parameter `s` -/
def keyI (i : ℕ) (s : ℚ) : Lex (ℕ × ℚ) := toLex (i, s)

/-- the event of edge `i` coming from edge `j`, with its key -/
def entryK (a b : ℚ) (es : List Edge) (i j : ℕ) : Option (Lex (ℕ × ℚ) × GEv CName) :=
  if nonAdj (es.getD i (0, 0)) (es.getD j (0, 0)) then
    (evFrom a b (es.getD i (0, 0)) (es.getD j (0, 0))).map fun p => (keyI i p.1, p.2.noPos)
  else none

/-- all events with keys, unsorted -/
def Uu (a b : ℚ) (es : List Edge) : List (Lex (ℕ × ℚ) × GEv CName) :=
  (List.range es.length).flatMap fun i => (List.range es.length).filterMap fun j => entryK a b es i j

/-- all events with keys, sorted along each edge as in `gevs` -/
def Usort (a b : ℚ) (es : List Edge) : List (Lex (ℕ × ℚ) × GEv CName) :=
  (List.range es.length).flatMap fun i =>
    (sortPar (evOn a b es (es.getD i (0, 0)))).map fun p => (keyI i p.1, p.2.noPos)

theorem evOn_index (a b : ℚ) (es : List Edge) (e : Edge) :
    evOn a b es e = (List.range es.length).filterMap
      (fun j => if nonAdj e (es.getD j (0, 0)) then evFrom a b e (es.getD j (0, 0)) else none) := by
  unfold evOn
  rw [filterMap_index es (0, 0)]

theorem gevs_noPos (a b : ℚ) (es : List Edge) :
    (gevs a b es).map GEv.noPos = (Usort a b es).map Prod.snd := by
  unfold gevs Usort
  rw [flatMap_index es (0, 0)]
  rw [List.map_flatMap, List.map_flatMap]
  simp only [List.map_map]
  rfl

theorem usort_perm (a b : ℚ) (es : List Edge) : (Usort a b es).Perm (Uu a b es) := by
  unfold Usort Uu
  apply List.Perm.flatMap_left
  intro i _
  refine (((sortPar_perm _).map _)).trans ?_
  rw [evOn_index, List.map_filterMap]
  apply List.Perm.of_eq
  congr 1
  funext j
  simp only [entryK, Function.comp_apply]
  split_ifs <;> simp

/-! ## One pair of edges of a word -/

theorem xing_none_swap (a b : ℚ) (e e' : Edge) (h : xing a b e e' = none) : xing a b e' e = none := by
  rw [xing_unfold] at h ⊢
  by_cases h0 : (pd a b e' e).2.2.1 = 0
  · rw [if_pos h0]
  · have h0' : (pd a b e e').2.2.1 ≠ 0 := by
      intro hh; apply h0; rw [pd_den_swap, hh]; simp
    rw [if_neg h0']  at h
    rw [if_neg h0, prms_swap a b e e' h0']
    simp only
    by_cases hc : 0 < (prms a b e e').2 ∧ (prms a b e e').2 < 1 ∧ 0 < (prms a b e e').1 ∧ (prms a b e e').1 < 1
    · exfalso
      have hc' : 0 < (prms a b e e').1 ∧ (prms a b e e').1 < 1 ∧ 0 < (prms a b e e').2 ∧ (prms a b e e').2 < 1 :=
        ⟨hc.2.2.1, hc.2.2.2, hc.1, hc.2.1⟩
      rw [if_pos hc'] at h
      split_ifs at h
    · rw [if_neg hc]

variable {D : V3} {w : List ℕ}

/-- for `i, j` in range, the polygon quantities of the pair -/
theorem pair_none (hz : 0 < D.z) {i j : ℕ} (hi : i < (vset w).length) (hj : j < (vset w).length)
    (h : pr (edgeData D w) (i, j) = PairRes.none) :
    xing (dA D.x D.z) (dA D.y D.z) ((edges ((vset w).map ptOf)).getD i (0, 0))
        ((edges ((vset w).map ptOf)).getD j (0, 0)) = none ∧
      xing (dA D.x D.z) (dA D.y D.z) ((edges ((vset w).map ptOf)).getD j (0, 0))
        ((edges ((vset w).map ptOf)).getD i (0, 0)) = none := by
  rw [pr_examine D w i j hi hj] at h
  rw [edges_getD _ i hi, edges_getD _ j hj]
  have := xing_none_of_examine D _ _ _ _ hz i j h
  exact ⟨this, xing_none_swap _ _ _ _ this⟩

theorem pair_crossing (hz : 0 < D.z) {i j : ℕ} (hi : i < (vset w).length) (hj : j < (vset w).length)
    {c : Crossing} (h : pr (edgeData D w) (i, j) = PairRes.crossing c) :
    ∃ (x y : Xing) (tn un den : ℤ), 0 < den ∧
      xing (dA D.x D.z) (dA D.y D.z) ((edges ((vset w).map ptOf)).getD i (0, 0))
        ((edges ((vset w).map ptOf)).getD j (0, 0)) = some x ∧
      xing (dA D.x D.z) (dA D.y D.z) ((edges ((vset w).map ptOf)).getD j (0, 0))
        ((edges ((vset w).map ptOf)).getD i (0, 0)) = some y ∧
      x.s = (tn : ℚ) / den ∧ x.t = (un : ℚ) / den ∧ y.s = (un : ℚ) / den ∧ y.t = (tn : ℚ) / den ∧
      y.eOver = !x.eOver ∧
      ((c.under = ⟨i, tn, den⟩ ∧ c.over = ⟨j, un, den⟩ ∧ x.eOver = false) ∨
        (c.under = ⟨j, un, den⟩ ∧ c.over = ⟨i, tn, den⟩ ∧ x.eOver = true)) := by
  rw [pr_examine D w i j hi hj] at h
  rw [edges_getD _ i hi, edges_getD _ j hj]
  obtain ⟨x, tn, un, den, hx, hden, hs, ht, hcases, hne⟩ := xing_some_of_examine D _ _ _ _ hz i j h
  obtain ⟨y, hy, hys, hyt, hyo⟩ := xing_swap _ _ _ _ x hx hne
  exact ⟨x, y, tn, un, den, hden, hx, hy, hs, ht, by rw [hys, ht], by rw [hyt, hs], hyo, hcases⟩

/-! ## The passages as keyed events -/

/-- the name `(over edge, under edge)` of crossing number `k` -/
def tauC (es : List Edge) (cs : List Crossing) (k : ℕ) : CName :=
  match cs[k]? with
  | some c => (es.getD c.over.e (0, 0), es.getD c.under.e (0, 0))
  | none => ((0, 0), (0, 0))

/-- the passages as keyed events of `PolyGauss`, unsorted -/
def Vu (es : List Edge) (cs : List Crossing) : List (Lex (ℕ × ℚ) × GEv CName) :=
  (passages cs).map fun p => (keyOf p.1, ⟨tauC es cs p.2.cid, p.2.over, true⟩)

/-- the passages as keyed events, sorted -/
def Vv (es : List Edge) (cs : List Crossing) : List (Lex (ℕ × ℚ) × GEv CName) :=
  (sortedP cs).map fun p => (keyOf p.1, ⟨tauC es cs p.2.cid, p.2.over, true⟩)

theorem vv_perm (es : List Edge) (cs : List Crossing) : (Vv es cs).Perm (Vu es cs) :=
  (sortedP_perm cs).map _

theorem keyI_eq (i : ℕ) (s : ℚ) : keyI i s = toLex (i, s) := rfl

theorem keyOf_mk (i : ℕ) (tn den : ℤ) : keyOf ⟨i, tn, den⟩ = keyI i ((tn : ℚ) / den) := rfl

/-- the facts about the crossings of a successful diagram that the matching uses -/
theorem cs_facts (hz : 0 < D.z) {cs : List Crossing} (h : diagram D w = some cs) :
    cs = (nonAdjPairs (edgeData D w).length).filterMap (crossOf (edgeData D w)) ∧
      (∀ a ∈ nonAdjPairs (edgeData D w).length, pr (edgeData D w) a ≠ PairRes.bad) := by
  have hs := scan_of_diagram h
  refine ⟨by simpa using scan_eq_filterMap _ _ _ _ hs, ?_⟩
  exact (scan_spec _ _ _ _ hs).1

theorem nonAdjPairs_snd_lt {n i j : ℕ} (h : (i, j) ∈ nonAdjPairs n) : j < n := by
  unfold nonAdjPairs at h
  obtain ⟨i', _, hmem⟩ := List.mem_flatMap.1 h
  obtain ⟨j', hj', hp⟩ := List.mem_map.1 hmem
  have h2 := (List.mem_filter.1 hj').1
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  simpa using h2

/-- a pair of `nonAdjPairs` is a pair of non-adjacent edges, in both orders -/
theorem pair_nonAdj {vs : List V3} (hnd : vs.Nodup) {i j : ℕ} (h : (i, j) ∈ nonAdjPairs vs.length) :
    i < j ∧ j < vs.length ∧
      nonAdj ((edges (vs.map ptOf)).getD i (0, 0)) ((edges (vs.map ptOf)).getD j (0, 0)) = true ∧
      nonAdj ((edges (vs.map ptOf)).getD j (0, 0)) ((edges (vs.map ptOf)).getD i (0, 0)) = true := by
  have hij := nonAdjPairs_lt h
  have hj := nonAdjPairs_snd_lt h
  have hi : i < vs.length := by omega
  obtain ⟨h1, h2⟩ := (mem_nonAdjPairs_iff hij hj).1 h
  refine ⟨hij, hj, (nonAdj_iff vs hnd hi hj).2 ⟨by omega, h1, h2⟩, (nonAdj_iff vs hnd hj hi).2 ⟨by omega, h2, h1⟩⟩

/-- conversely, two non-adjacent edges `i, j` give a pair of `nonAdjPairs` (in the order of the indices) -/
theorem nonAdj_pair {vs : List V3} (hnd : vs.Nodup) {i j : ℕ} (hi : i < vs.length) (hj : j < vs.length)
    (h : nonAdj ((edges (vs.map ptOf)).getD i (0, 0)) ((edges (vs.map ptOf)).getD j (0, 0)) = true) :
    (i < j ∧ (i, j) ∈ nonAdjPairs vs.length) ∨ (j < i ∧ (j, i) ∈ nonAdjPairs vs.length) := by
  obtain ⟨h0, h1, h2⟩ := (nonAdj_iff vs hnd hi hj).1 h
  rcases Nat.lt_or_gt_of_ne h0 with hlt | hgt
  · exact Or.inl ⟨hlt, (mem_nonAdjPairs_iff hlt hj).2 ⟨h1, h2⟩⟩
  · exact Or.inr ⟨hgt, (mem_nonAdjPairs_iff hgt hi).2 ⟨h2, h1⟩⟩

theorem entryK_of_xing (a b : ℚ) (es : List Edge) (i j : ℕ)
    (hna : nonAdj (es.getD i (0, 0)) (es.getD j (0, 0)) = true) (xx : Xing)
    (hx : xing a b (es.getD i (0, 0)) (es.getD j (0, 0)) = some xx) :
    entryK a b es i j = some (keyI i xx.s,
      ⟨if xx.eOver then (es.getD i (0, 0), es.getD j (0, 0)) else (es.getD j (0, 0), es.getD i (0, 0)),
        xx.eOver, true⟩) := by
  unfold entryK evFrom
  rw [if_pos hna, hx]
  rfl

theorem xing_of_entryK (a b : ℚ) (es : List Edge) (i j : ℕ) (x : Lex (ℕ × ℚ) × GEv CName)
    (h : entryK a b es i j = some x) :
    nonAdj (es.getD i (0, 0)) (es.getD j (0, 0)) = true ∧ ∃ xx : Xing,
      xing a b (es.getD i (0, 0)) (es.getD j (0, 0)) = some xx ∧
      x = (keyI i xx.s, ⟨if xx.eOver then (es.getD i (0, 0), es.getD j (0, 0))
          else (es.getD j (0, 0), es.getD i (0, 0)), xx.eOver, true⟩) := by
  unfold entryK at h
  by_cases hna : nonAdj (es.getD i (0, 0)) (es.getD j (0, 0)) = true
  · rw [if_pos hna] at h
    refine ⟨hna, ?_⟩
    unfold evFrom at h
    cases hx : xing a b (es.getD i (0, 0)) (es.getD j (0, 0)) with
    | none => rw [hx] at h; simp at h
    | some xx =>
      rw [hx] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨xx, rfl, h.symm⟩
  · rw [if_neg hna] at h; simp at h

theorem mem_uu {a b : ℚ} {es : List Edge} {i j : ℕ} (hi : i < es.length) (hj : j < es.length)
    {x : Lex (ℕ × ℚ) × GEv CName} (h : entryK a b es i j = some x) : x ∈ Uu a b es := by
  unfold Uu
  rw [List.mem_flatMap]
  exact ⟨i, List.mem_range.2 hi, List.mem_filterMap.2 ⟨j, List.mem_range.2 hj, h⟩⟩

theorem uu_mem {a b : ℚ} {es : List Edge} {x : Lex (ℕ × ℚ) × GEv CName} (h : x ∈ Uu a b es) :
    ∃ i j, i < es.length ∧ j < es.length ∧ entryK a b es i j = some x := by
  unfold Uu at h
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.1 h
  obtain ⟨j, hj, hx⟩ := List.mem_filterMap.1 hm
  exact ⟨i, j, List.mem_range.1 hi, List.mem_range.1 hj, hx⟩

theorem crossOf_eq {ed : List (P2 × P2 × Int × Int)} {a : ℕ × ℕ} {c : Crossing}
    (h : crossOf ed a = some c) : pr ed a = PairRes.crossing c := by
  unfold crossOf at h
  cases hp : pr ed a with
  | none => rw [hp] at h; simp at h
  | bad => rw [hp] at h; simp at h
  | crossing c' => rw [hp] at h; simp at h; rw [h]

/-- **Every passage of the diagram is an event of `PolyGauss`.** -/
theorem vu_sub_uu (hz : 0 < D.z) (hnd : (vset w).Nodup) {cs : List Crossing} (h : diagram D w = some cs) :
    ∀ x ∈ Vu (edges ((vset w).map ptOf)) cs, x ∈ Uu (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf)) := by
  intro x hx
  unfold Vu at hx
  obtain ⟨⟨pt, ev⟩, hmem, rfl⟩ := List.mem_map.1 hx
  obtain ⟨k, hk, hcase⟩ := (mem_passages cs _).1 hmem
  obtain ⟨hcs, hnb⟩ := cs_facts hz h
  have hc0mem : cs[k] ∈ cs := List.getElem_mem hk
  have hm : cs[k] ∈ (nonAdjPairs (edgeData D w).length).filterMap (crossOf (edgeData D w)) := by
    rw [← hcs]; exact hc0mem
  obtain ⟨⟨i, j⟩, hp, hcr⟩ := List.mem_filterMap.1 hm
  rw [length_edgeData] at hp
  have hpr := crossOf_eq hcr
  obtain ⟨hij, hjn, hna1, hna2⟩ := pair_nonAdj hnd hp
  have hin : i < (vset w).length := by omega
  obtain ⟨xx, yy, tn, un, den, hden, hx1, hy1, hs, ht, hys, hyt, hyo, hcases2⟩ := pair_crossing hz hin hjn hpr
  have hlen : (edges ((vset w).map ptOf)).length = (vset w).length := length_edges_map _
  have htau : tauC (edges ((vset w).map ptOf)) cs k =
      ((edges ((vset w).map ptOf)).getD cs[k].over.e (0, 0), (edges ((vset w).map ptOf)).getD cs[k].under.e (0, 0)) := by
    simp [tauC, List.getElem?_eq_getElem hk]
  have e1 := entryK_of_xing (dA D.x D.z) (dA D.y D.z) _ i j hna1 xx hx1
  have e2 := entryK_of_xing (dA D.x D.z) (dA D.y D.z) _ j i hna2 yy hy1
  simp only [Prod.mk.injEq] at hcase
  rcases hcase with ⟨hpt, hev⟩ | ⟨hpt, hev⟩ <;> rcases hcases2 with ⟨hu, ho, hxo⟩ | ⟨hu, ho, hxo⟩
  · -- under, under on edge i
    refine mem_uu (i := i) (j := j) (by omega) (by omega) ?_
    rw [e1, hpt, hev, htau, hu, ho, hxo]
    simp [keyOf_mk, hs]
  · -- under, under on edge j
    refine mem_uu (i := j) (j := i) (by omega) (by omega) ?_
    rw [e2, hpt, hev, htau, hu, ho, hyo, hxo]
    simp [keyOf_mk, hys]
  · -- over, over on edge j
    refine mem_uu (i := j) (j := i) (by omega) (by omega) ?_
    rw [e2, hpt, hev, htau, hu, ho, hyo, hxo]
    simp [keyOf_mk, hys]
  · -- over, over on edge i
    refine mem_uu (i := i) (j := j) (by omega) (by omega) ?_
    rw [e1, hpt, hev, htau, hu, ho, hxo]
    simp [keyOf_mk, hs]

theorem mem_vu_of {es : List Edge} {cs : List Crossing} {k : ℕ} (hk : k < cs.length) {pt : EPt} {ev : GEv ℕ}
    (hmem : (pt, ev) ∈ passages cs) :
    (keyOf pt, (⟨tauC es cs ev.cid, ev.over, true⟩ : GEv CName)) ∈ Vu es cs := by
  unfold Vu
  exact List.mem_map.2 ⟨(pt, ev), hmem, rfl⟩

/-- **Every event of `PolyGauss` is a passage of the diagram.** -/
theorem uu_sub_vu (hz : 0 < D.z) (hnd : (vset w).Nodup) {cs : List Crossing} (h : diagram D w = some cs) :
    ∀ x ∈ Uu (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf)), x ∈ Vu (edges ((vset w).map ptOf)) cs := by
  intro x hx
  obtain ⟨i, j, hi, hj, hent⟩ := uu_mem hx
  have hlen : (edges ((vset w).map ptOf)).length = (vset w).length := length_edges_map _
  rw [hlen] at hi hj
  obtain ⟨hna, xx, hxx, hxeq⟩ := xing_of_entryK _ _ _ i j x hent
  obtain ⟨hcs, hnb⟩ := cs_facts hz h
  -- the crossing of the pair and its position in `cs`
  have key : ∀ i' j' : ℕ, (i', j') ∈ nonAdjPairs (vset w).length →
      (xing (dA D.x D.z) (dA D.y D.z) ((edges ((vset w).map ptOf)).getD i' (0, 0))
          ((edges ((vset w).map ptOf)).getD j' (0, 0)) ≠ none ∨
        xing (dA D.x D.z) (dA D.y D.z) ((edges ((vset w).map ptOf)).getD j' (0, 0))
          ((edges ((vset w).map ptOf)).getD i' (0, 0)) ≠ none) →
      ∃ c0 : Crossing, ∃ k, ∃ hk : k < cs.length, cs[k] = c0 ∧ pr (edgeData D w) (i', j') = PairRes.crossing c0 := by
    intro i' j' hp hne
    obtain ⟨hij, hjn, hn1, hn2⟩ := pair_nonAdj hnd hp
    have hin : i' < (vset w).length := by omega
    have hp' := hp
    rw [← length_edgeData D w] at hp'
    cases hpr : pr (edgeData D w) (i', j') with
    | none =>
      exfalso
      obtain ⟨h1, h2⟩ := pair_none hz hin hjn hpr
      rcases hne with hne | hne
      · exact hne h1
      · exact hne h2
    | bad => exact absurd hpr (hnb _ hp')
    | crossing c0 =>
      have hm : c0 ∈ cs := by
        rw [hcs]
        exact List.mem_filterMap.2 ⟨(i', j'), hp', by simp [crossOf, hpr]⟩
      obtain ⟨k, hk, hkc⟩ := List.mem_iff_getElem.1 hm
      exact ⟨c0, k, hk, hkc, rfl⟩
  have e0 : x = (keyI i xx.s, ⟨if xx.eOver then ((edges ((vset w).map ptOf)).getD i (0, 0),
      (edges ((vset w).map ptOf)).getD j (0, 0)) else ((edges ((vset w).map ptOf)).getD j (0, 0),
      (edges ((vset w).map ptOf)).getD i (0, 0)), xx.eOver, true⟩) := hxeq
  rcases nonAdj_pair hnd hi hj hna with ⟨hij, hp⟩ | ⟨hji, hp⟩
  · obtain ⟨c0, k, hk, hkc, hpr⟩ := key i j hp (Or.inl (by rw [hxx]; simp))
    have hjn := hj
    have hin := hi
    obtain ⟨x1, y1, tn, un, den, hden, hx1, hy1, hs, ht, hys, hyt, hyo, hcases⟩ := pair_crossing hz hin hjn hpr
    rw [hxx] at hx1
    have hxx1 : x1 = xx := (Option.some.inj hx1).symm
    subst hxx1
    have htau : tauC (edges ((vset w).map ptOf)) cs k =
        ((edges ((vset w).map ptOf)).getD c0.over.e (0, 0), (edges ((vset w).map ptOf)).getD c0.under.e (0, 0)) := by
      simp [tauC, List.getElem?_eq_getElem hk, hkc]
    rcases hcases with ⟨hu, ho, hxo⟩ | ⟨hu, ho, hxo⟩
    · -- the edge `i` is under: the passage is the under-passage of `c0`
      have hmem : (c0.under, (⟨k, false, true⟩ : GEv ℕ)) ∈ passages cs :=
        (mem_passages cs _).2 ⟨k, hk, Or.inl (by rw [hkc])⟩
      have := mem_vu_of (es := edges ((vset w).map ptOf)) hk hmem
      convert this using 2
      · rw [e0, hu, keyOf_mk, hs]
      · rw [e0, htau, ho, hu, hxo]; simp
    · have hmem : (c0.over, (⟨k, true, true⟩ : GEv ℕ)) ∈ passages cs :=
        (mem_passages cs _).2 ⟨k, hk, Or.inr (by rw [hkc])⟩
      have := mem_vu_of (es := edges ((vset w).map ptOf)) hk hmem
      convert this using 2
      · rw [e0, ho, keyOf_mk, hs]
      · rw [e0, htau, ho, hu, hxo]; simp
  · obtain ⟨c0, k, hk, hkc, hpr⟩ := key j i hp (Or.inr (by rw [hxx]; simp))
    have hin := hi
    have hjn := hj
    obtain ⟨x1, y1, tn, un, den, hden, hx1, hy1, hs, ht, hys, hyt, hyo, hcases⟩ :=
      pair_crossing hz hj hi hpr
    rw [hxx] at hy1
    have hyy1 : y1 = xx := (Option.some.inj hy1).symm
    subst hyy1
    have htau : tauC (edges ((vset w).map ptOf)) cs k =
        ((edges ((vset w).map ptOf)).getD c0.over.e (0, 0), (edges ((vset w).map ptOf)).getD c0.under.e (0, 0)) := by
      simp [tauC, List.getElem?_eq_getElem hk, hkc]
    rcases hcases with ⟨hu, ho, hxo⟩ | ⟨hu, ho, hxo⟩
    · -- the edge `j` (first of the pair) is under, so the edge `i` is over
      have hmem : (c0.over, (⟨k, true, true⟩ : GEv ℕ)) ∈ passages cs :=
        (mem_passages cs _).2 ⟨k, hk, Or.inr (by rw [hkc])⟩
      have := mem_vu_of (es := edges ((vset w).map ptOf)) hk hmem
      convert this using 2
      · rw [e0, ho, keyOf_mk, hys]
      · rw [e0, htau, ho, hu, hyo, hxo]; simp
    · have hmem : (c0.under, (⟨k, false, true⟩ : GEv ℕ)) ∈ passages cs :=
        (mem_passages cs _).2 ⟨k, hk, Or.inl (by rw [hkc])⟩
      have := mem_vu_of (es := edges ((vset w).map ptOf)) hk hmem
      convert this using 2
      · rw [e0, hu, keyOf_mk, hys]
      · rw [e0, htau, ho, hu, hyo, hxo]; simp

/-! ## Nodup and sortedness -/

theorem edges_getD_inj {vs : List V3} (hnd : vs.Nodup) {i j : ℕ} (hi : i < vs.length) (hj : j < vs.length)
    (h : (edges (vs.map ptOf)).getD i (0, 0) = (edges (vs.map ptOf)).getD j (0, 0)) : i = j := by
  rw [edges_getD vs i hi, edges_getD vs j hj] at h
  simp only [Prod.mk.injEq, ptOf_inj.eq_iff] at h
  exact (getD_inj_iff vs hnd hi hj).1 h.1

theorem nodup_filterMap_on {α β : Type} {l : List α} (hl : l.Nodup) (f : α → Option β)
    (h : ∀ a ∈ l, ∀ a' ∈ l, ∀ b, f a = some b → f a' = some b → a = a') : (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : x ∉ l := (List.nodup_cons.1 hl).1
    have hl' := (List.nodup_cons.1 hl).2
    rw [List.filterMap_cons]
    cases hfx : f x with
    | none => exact ih hl' (fun a ha a' ha' b => h a (List.mem_cons_of_mem _ ha) a' (List.mem_cons_of_mem _ ha') b)
    | some b0 =>
      simp only [List.nodup_cons]
      refine ⟨?_, ih hl' (fun a ha a' ha' b => h a (List.mem_cons_of_mem _ ha) a' (List.mem_cons_of_mem _ ha') b)⟩
      intro hmem
      obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.1 hmem
      have := h x (List.mem_cons_self) y (List.mem_cons_of_mem _ hy) b0 hfx hfy
      exact hx (this ▸ hy)

theorem uu_nodup (a b : ℚ) {vs : List V3} (hnd : vs.Nodup) :
    (Uu a b (edges (vs.map ptOf))).Nodup := by
  have hlen : (edges (vs.map ptOf)).length = vs.length := length_edges_map _
  unfold Uu
  rw [List.nodup_flatMap]
  constructor
  · intro i hi
    rw [hlen] at hi
    have hi' := List.mem_range.1 hi
    apply nodup_filterMap_on List.nodup_range
    intro j hj j' hj' x hx hx'
    have hj1 : j < vs.length := by rw [hlen] at hj; simpa using hj
    have hj1' : j' < vs.length := by rw [hlen] at hj'; simpa using hj'
    obtain ⟨_, xx, hxx, hxe⟩ := xing_of_entryK _ _ _ i j x hx
    obtain ⟨_, xx', hxx', hxe'⟩ := xing_of_entryK _ _ _ i j' x hx'
    have h2 := congrArg Prod.snd (hxe.symm.trans hxe')
    simp only [GEv.mk.injEq] at h2
    obtain ⟨hc, ho, _⟩ := h2
    apply edges_getD_inj hnd hj1 hj1' 
    by_cases hov : xx.eOver = true
    · have hov' : xx'.eOver = true := by rw [← ho]; exact hov
      rw [if_pos hov, if_pos hov'] at hc
      simpa using (Prod.mk.inj hc).2
    · have hov' : ¬ xx'.eOver = true := by rw [← ho]; exact hov
      rw [if_neg hov, if_neg hov'] at hc
      simpa using (Prod.mk.inj hc).1
  · -- different edges `i` give different keys
    have hrng : (List.range (edges (vs.map ptOf)).length).Pairwise (· ≠ ·) := List.nodup_range
    refine hrng.imp_of_mem ?_
    intro i i' _ _ hne x hx hx'
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.1 hx
    obtain ⟨j', _, hj'⟩ := List.mem_filterMap.1 hx'
    obtain ⟨_, xx, _, hxe⟩ := xing_of_entryK _ _ _ i j x hj
    obtain ⟨_, xx', _, hxe'⟩ := xing_of_entryK _ _ _ i' j' x hj'
    have := congrArg (fun y => (y.1)) (hxe.symm.trans hxe')
    simp only [keyI, toLex_inj, Prod.mk.injEq] at this
    exact hne this.1

theorem vv_keys_nodup (es : List Edge) {cs : List Crossing} (hD : DistinctPos cs) :
    ((Vv es cs).map Prod.fst).Nodup := by
  unfold Vv
  rw [List.map_map]
  have h1 : (((sortedP cs).map fun p => keyOf p.1)).Nodup :=
    ((sortedP_perm cs).map _).nodup_iff.2 hD
  exact h1

theorem vv_nodup (es : List Edge) {cs : List Crossing} (hD : DistinctPos cs) : (Vv es cs).Nodup :=
  List.Nodup.of_map Prod.fst (vv_keys_nodup es hD)

theorem uu_perm_vv (hz : 0 < D.z) (hnd : (vset w).Nodup) {cs : List Crossing} (h : diagram D w = some cs) :
    (Uu (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf))).Perm (Vv (edges ((vset w).map ptOf)) cs) := by
  classical
  have hD := distinctPos_of_diagram h
  apply List.perm_of_nodup_nodup_toFinset_eq (uu_nodup _ _ hnd) (vv_nodup _ hD)
  ext x
  simp only [List.mem_toFinset]
  constructor
  · intro hx
    exact (vv_perm _ _).symm.subset (uu_sub_vu hz hnd h x hx)
  · intro hx
    exact vu_sub_uu hz hnd h x ((vv_perm _ _).subset hx)

theorem usort_pairwise_le (a b : ℚ) (es : List Edge) :
    (Usort a b es).Pairwise (fun x y => x.1 ≤ y.1) := by
  unfold Usort
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    refine (sortPar_pairwise _).imp ?_
    intro x y hxy
    simp only [decide_eq_true_eq] at hxy
    simp only [keyI]
    exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, hxy⟩)
  · refine (List.pairwise_lt_range (n := es.length)).imp ?_
    intro i i' hii' x hx y hy
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hy
    simp only [keyI]
    exact (Prod.Lex.toLex_lt_toLex.2 (Or.inl hii')).le

theorem usort_eq_vv (hz : 0 < D.z) (hnd : (vset w).Nodup) {cs : List Crossing} (h : diagram D w = some cs) :
    Usort (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf)) = Vv (edges ((vset w).map ptOf)) cs := by
  have hD := distinctPos_of_diagram h
  have hperm : (Usort (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf))).Perm (Vv (edges ((vset w).map ptOf)) cs) :=
    (usort_perm _ _ _).trans (uu_perm_vv hz hnd h)
  have hkeys : ((Usort (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf))).map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.2 (vv_keys_nodup _ hD)
  have hle := usort_pairwise_le (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf))
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hkeys
  have hlt : (Usort (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf))).Pairwise (fun x y => x.1 < y.1) :=
    (hle.and hkeys).imp fun hh => lt_of_le_of_ne hh.1 hh.2
  have hvlt : (Vv (edges ((vset w).map ptOf)) cs).Pairwise (fun x y => x.1 < y.1) := by
    unfold Vv
    rw [List.pairwise_map]
    exact (sortedP_pairwise (posDen_of_diagram h) hD).imp fun hh => hh
  refine hperm.eq_of_pairwise (le := fun x y => x.1 < y.1) ?_ hlt hvlt
  intro x _ y _ hxy hyx
  exact absurd hxy (not_lt.2 hyx.le)

/-! ## The count of colourings -/

theorem ac_R7_pos (ε : Bool) (o x : R7) : ac ε o x = ac true o x := by
  have h1 := ac_R7 ε o x
  have h2 := ac_R7 true o x
  exact h1.trans h2.symm

theorem colG_noPos {ν : Type} [DecidableEq ν] (G : List (GEv ν)) :
    colG R7 (G.map GEv.noPos) = colG R7 G := by
  unfold colG
  have hn : names (G.map GEv.noPos) = names G := by
    unfold names
    congr 1
    simp [GEv.noPos, Function.comp_def]
  rw [hn]
  have hg : ∀ oc : ν → R7, gtr oc (G.map GEv.noPos) = gtr oc G := by
    intro oc
    unfold gtr
    congr 2
    simp only [List.map_map]
    apply List.map_congr_left
    intro e _
    unfold evMat
    cases e with
    | mk c o p =>
      simp only [Function.comp_apply, GEv.noPos]
      by_cases ho : o = true
      · simp [ho]
      · have : o = false := by simpa using ho
        subst this
        simp only [Bool.false_eq_true, if_false, Um]
        ext x y
        simp [ac_R7_pos p (oc c) x]
  simp only [hg]

theorem samePoint_self (c : Crossing) : samePoint c c = true := by
  simp [samePoint]

theorem crossing_pair (hz : 0 < D.z) (hnd : (vset w).Nodup) {cs : List Crossing} (h : diagram D w = some cs)
    {c : Crossing} (hc : c ∈ cs) :
    ∃ i j, i < j ∧ j < (vset w).length ∧ crossOf (edgeData D w) (i, j) = some c ∧
      ((c.under.e = i ∧ c.over.e = j) ∨ (c.under.e = j ∧ c.over.e = i)) := by
  obtain ⟨hcs, _⟩ := cs_facts hz h
  have hm : c ∈ (nonAdjPairs (edgeData D w).length).filterMap (crossOf (edgeData D w)) := by rw [← hcs]; exact hc
  obtain ⟨⟨i, j⟩, hp, hcr⟩ := List.mem_filterMap.1 hm
  rw [length_edgeData] at hp
  obtain ⟨hij, hjn, _, _⟩ := pair_nonAdj hnd hp
  have hpr := crossOf_eq hcr
  obtain ⟨_, _, tn, un, den, _, _, _, _, _, _, _, _, hcases⟩ := pair_crossing hz (by omega) hjn hpr
  refine ⟨i, j, hij, hjn, hcr, ?_⟩
  rcases hcases with ⟨hu, ho, _⟩ | ⟨hu, ho, _⟩
  · left; rw [hu, ho]; exact ⟨rfl, rfl⟩
  · right; rw [hu, ho]; exact ⟨rfl, rfl⟩

theorem tau_inj (hz : 0 < D.z) (hnd : (vset w).Nodup) {cs : List Crossing} (h : diagram D w = some cs)
    {k k' : ℕ} (hk : k < cs.length) (hk' : k' < cs.length)
    (heq : tauC (edges ((vset w).map ptOf)) cs k = tauC (edges ((vset w).map ptOf)) cs k') : k = k' := by
  have hlen : (edges ((vset w).map ptOf)).length = (vset w).length := length_edges_map _
  obtain ⟨i, j, hij, hjn, hcr, hc⟩ := crossing_pair hz hnd h (List.getElem_mem hk)
  obtain ⟨i', j', hij', hjn', hcr', hc'⟩ := crossing_pair hz hnd h (List.getElem_mem hk')
  simp only [tauC, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Prod.mk.injEq] at heq
  have hb1 : cs[k].over.e < (vset w).length := by rcases hc with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hb2 : cs[k].under.e < (vset w).length := by rcases hc with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> omega
  have hb1' : cs[k'].over.e < (vset w).length := by rcases hc' with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hb2' : cs[k'].under.e < (vset w).length := by rcases hc' with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> omega
  have e1 := edges_getD_inj hnd hb1 hb1' heq.1
  have e2 := edges_getD_inj hnd hb2 hb2' heq.2
  have hpair : (i, j) = (i', j') := by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
      simp only [Prod.mk.injEq] <;> omega
  have hcc : cs[k] = cs[k'] := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rw [hcr] at hcr'
    exact Option.some.inj hcr'
  by_contra hne
  obtain ⟨_, _, _, h4, _⟩ := scan_spec _ _ [] cs (scan_of_diagram h)
  have hpw := h4 (by simp)
  rw [List.pairwise_iff_getElem] at hpw
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hpw k k' hk hk' hlt (by rw [← hcc]; simpa using samePoint_self cs[k])
  · exact hpw k' k hk' hk hgt (by rw [hcc]; simpa using samePoint_self cs[k'])

theorem vv_snd (es : List Edge) (cs : List Crossing) :
    (Vv es cs).map Prod.snd = (codeOf cs).map (GEv.rename (tauC es cs)) := by
  unfold Vv codeOf
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro p hp
  obtain ⟨j, hj, hcase⟩ := (mem_passages cs p).1 ((sortedP_perm cs).subset hp)
  obtain ⟨e1, e2⟩ := p
  simp only [Function.comp_apply, GEv.rename]
  rcases hcase with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨_, rfl⟩ := h <;> rfl

/-- **The two Gauss codes have the same number of colourings by the dihedral quandle of order 7.** -/
theorem colG_gevs_eq (hz : 0 < D.z) (hnd : (vset w).Nodup) {cs : List Crossing} (h : diagram D w = some cs) :
    colG R7 (gevs (dA D.x D.z) (dA D.y D.z) (edges ((vset w).map ptOf))) = colG R7 (codeOf cs) := by
  rw [← colG_noPos, gevs_noPos, usort_eq_vv hz hnd h]
  have hcode : (Vv (edges ((vset w).map ptOf)) cs).map Prod.snd =
      (codeOf cs).map (GEv.rename (tauC (edges ((vset w).map ptOf)) cs)) := vv_snd _ _
  rw [hcode]
  refine colG_renameOn (Q := R7) (tauC (edges ((vset w).map ptOf)) cs) (codeOf cs) ?_
  intro x hx y hy hxy
  obtain ⟨e1, he1, rfl⟩ := (names_mem _ _).1 hx
  obtain ⟨e2, he2, rfl⟩ := (names_mem _ _).1 hy
  obtain ⟨j1, hj1, hc1⟩ := (mem_codeOf cs e1).1 he1
  obtain ⟨j2, hj2, hc2⟩ := (mem_codeOf cs e2).1 he2
  have c1 : e1.cid = j1 := by rcases hc1 with rfl | rfl <;> rfl
  have c2 : e2.cid = j2 := by rcases hc2 with rfl | rfl <;> rfl
  rw [c1, c2] at hxy ⊢
  exact tau_inj hz hnd h hj1 hj2 hxy

theorem ptOf_cvt (v : V3) : ptOf v = toPt (cvt v) := rfl

/-- the polygon of the vertices of a word is `wpoly` -/
theorem vset_ptOf (w : List ℕ) : (vset w).map ptOf = wpoly w := by
  rw [← vset_map, ← vset_cvt, List.map_map]
  rfl

/-- **A polygon word whose diagram is regular and whose count of colourings by the dihedral quandle of order 7
    is above 7 has a non-trivial Fox colouring.** -/
theorem hasNontrivialColoring_of_colP (hz : 0 < D.z) (hpoly : Len52.IsPolygon w) {cs : List Crossing}
    (h : diagram D w = some cs) (h7 : 7 < colP R7 (dA D.x D.z) (dA D.y D.z) (wpoly w)) :
    HasNontrivialColoring D w := by
  have hnd : (vset w).Nodup := hpoly.2.2.2
  unfold colP at h7
  rw [← vset_ptOf, colG_gevs_eq hz hnd h] at h7
  exact hasNontrivialColoring_of_colG h h7

end Lean42
