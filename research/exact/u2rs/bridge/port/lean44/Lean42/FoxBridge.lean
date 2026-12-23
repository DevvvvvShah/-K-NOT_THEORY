/-
  Lean42.FoxBridge -- from the crossings of `Len52.diagram` to a signed Gauss code, and from solutions of its
  arc equations to solutions of the Fox equations of `Len52.foxRows`.  Step M2b of TOPHYP_PLAN.md.

  The data of `Len52.Diagram`: a list `cs` of crossings; each crossing has an under-passage and an over-passage,
  given as a position on an edge (edge number, parameter `num/den`).  The Fox equations number the arcs by the
  sorted under-passages.  Here the passages are sorted along the walk (`sortedP`), and the Gauss code `codeOf`
  lists them as events with the index of the crossing as its name.
-/
import Lean42.ColSem
import Lean42.SortedPos
import Mathlib.Data.ZMod.Basic
import Lean42.Diagram
import Mathlib.Data.Prod.Lex
import Len52.Diagram

namespace Lean42
open Len52

/-- the position of a passage along the walk, as a pair (edge, parameter) ordered lexicographically -/
def keyOf (p : EPt) : Lex (ℕ × ℚ) := toLex (p.e, (p.num : ℚ) / p.den)

theorem EPt_lt_iff (p q : EPt) (hp : 0 < p.den) (hq : 0 < q.den) :
    EPt.lt p q = true ↔ keyOf p < keyOf q := by
  unfold EPt.lt keyOf
  rw [Prod.Lex.toLex_lt_toLex]
  have hp' : (0 : ℚ) < p.den := by exact_mod_cast hp
  have hq' : (0 : ℚ) < q.den := by exact_mod_cast hq
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      rw [div_lt_div_iff₀ hp' hq']
      exact_mod_cast h2
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      rw [div_lt_div_iff₀ hp' hq'] at h2
      exact_mod_cast h2

/-! ## The passages of a diagram, sorted along the walk -/

/-- all passages, with the number of their crossing; the under-passage of crossing `j` is the event
    `⟨j, false, true⟩`, the over-passage `⟨j, true, true⟩` (the sign does not matter for dihedral quandles) -/
def passages (cs : List Crossing) : List (EPt × GEv ℕ) :=
  cs.zipIdx.flatMap fun x => [(x.1.under, ⟨x.2, false, true⟩), (x.1.over, ⟨x.2, true, true⟩)]

/-- the passages sorted by `Len52`'s own comparison -/
def sortedP (cs : List Crossing) : List (EPt × GEv ℕ) :=
  (passages cs).mergeSort fun p q => !(EPt.lt q.1 p.1)

/-- the Gauss code of the diagram: the sorted passages as events -/
def codeOf (cs : List Crossing) : List (GEv ℕ) := (sortedP cs).map Prod.snd

/-- positions are positive-denominator fractions -/
def PosDen (cs : List Crossing) : Prop := ∀ cr ∈ cs, 0 < cr.under.den ∧ 0 < cr.over.den

/-- no two passages are at the same position of the walk -/
def DistinctPos (cs : List Crossing) : Prop := ((passages cs).map fun p => keyOf p.1).Nodup

theorem mem_passages (cs : List Crossing) (x : EPt × GEv ℕ) :
    x ∈ passages cs ↔ ∃ j, ∃ h : j < cs.length,
      x = (cs[j].under, ⟨j, false, true⟩) ∨ x = (cs[j].over, ⟨j, true, true⟩) := by
  unfold passages
  simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨cr, j⟩, hj, hx⟩
    have hj' : cs[j]? = some cr := hj
    have hlt : j < cs.length := by
      by_contra hn
      simp [List.getElem?_eq_none (by omega : cs.length ≤ j)] at hj'
    refine ⟨j, hlt, ?_⟩
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hj'
    subst hj'
    exact hx
  · rintro ⟨j, hj, hx⟩
    exact ⟨⟨cs[j], j⟩, by simp [List.getElem?_eq_getElem hj], hx⟩

theorem length_passages (cs : List Crossing) : (passages cs).length = 2 * cs.length := by
  unfold passages
  rw [List.length_flatMap]
  simp [List.sum_const_nat, List.length_zipIdx]
  omega

theorem flatMap_singleton_eq_map {α β : Type} (f : α → β) (l : List α) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem passages_under (cs : List Crossing) :
    ((passages cs).filter fun x => !x.2.over).map Prod.fst = cs.map (·.under) := by
  unfold passages
  rw [List.filter_flatMap]
  simp [List.map_flatMap]
  rw [flatMap_singleton_eq_map]
  have : cs.zipIdx.map (fun a => a.1.under) = (cs.zipIdx.map Prod.fst).map (·.under) := by
    rw [List.map_map]; rfl
  rw [this, List.zipIdx_map_fst]

theorem den_pos_of_mem {cs : List Crossing} (hP : PosDen cs) {x : EPt × GEv ℕ} (hx : x ∈ passages cs) :
    0 < x.1.den := by
  obtain ⟨j, hj, h⟩ := (mem_passages cs x).1 hx
  obtain ⟨h1, h2⟩ := hP cs[j] (List.getElem_mem hj)
  rcases h with rfl | rfl
  · exact h1
  · exact h2

theorem sortedP_pairwise {cs : List Crossing} (hP : PosDen cs) (hD : DistinctPos cs) :
    (sortedP cs).Pairwise (fun a b => keyOf a.1 < keyOf b.1) := by
  unfold sortedP
  refine mergeSort_pairwise_lt (fun p : EPt × GEv ℕ => keyOf p.1) (passages cs) hD _ ?_
  intro a ha b hb
  have hab : (!EPt.lt b.1 a.1) = decide (keyOf a.1 ≤ keyOf b.1) := by
    have := EPt_lt_iff b.1 a.1 (den_pos_of_mem hP hb) (den_pos_of_mem hP ha)
    by_cases h : EPt.lt b.1 a.1 = true
    · have h' := this.1 h
      simp [h, not_le.2 h']
    · have h' : ¬ keyOf b.1 < keyOf a.1 := fun hh => h (this.2 hh)
      simp only [Bool.not_eq_true] at h
      simp [h, not_lt.1 h']
  exact hab

theorem sortedP_perm (cs : List Crossing) : (sortedP cs).Perm (passages cs) := List.mergeSort_perm _ _

/-- the number of under-passages that come before the position `p` -/
def cntU (cs : List Crossing) (p : EPt) : ℕ :=
  ((cs.map (·.under)).filter fun u => EPt.lt u p).length

theorem nUnd_codeOf {cs : List Crossing} (hP : PosDen cs) (hD : DistinctPos cs) (i : ℕ)
    (hi : i < (sortedP cs).length) : nUnd (codeOf cs) i = cntU cs (sortedP cs)[i].1 := by
  have hpw := sortedP_pairwise hP hD
  have hperm := sortedP_perm cs
  have hmemP : ∀ x ∈ (sortedP cs), x ∈ passages cs := fun x hx => hperm.subset hx
  have htake : (sortedP cs).take i = (sortedP cs).filter (fun q => decide (keyOf q.1 < keyOf (sortedP cs)[i].1)) :=
    take_eq_filter_lt (fun a b : EPt × GEv ℕ => keyOf a.1 < keyOf b.1) (fun a => lt_irrefl _)
      (fun a b h => not_lt.2 h.le) (sortedP cs) hpw i hi
  unfold nUnd codeOf
  rw [← List.map_take, List.filter_map, List.length_map, htake, List.filter_filter]
  have hpt : 0 < ((sortedP cs)[i]).1.den := den_pos_of_mem hP (hmemP _ (List.getElem_mem hi))
  -- count over the permutation `passages cs`
  rw [← List.filter_filter]
  simp only [Function.comp_def] at *
  rw [((hperm.filter _).filter _).length_eq]
  rw [List.filter_comm]
  have h2 : (((passages cs).filter fun a => !a.2.over).filter fun a => decide (keyOf a.1 < keyOf (sortedP cs)[i].1)).length =
      ((((passages cs).filter fun a => !a.2.over).map Prod.fst).filter
        fun u => decide (keyOf u < keyOf (sortedP cs)[i].1)).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [h2, passages_under]
  unfold cntU
  congr 1
  apply List.filter_congr
  intro u hu
  obtain ⟨cr, hcr, rfl⟩ := List.mem_map.1 hu
  have := EPt_lt_iff cr.under (sortedP cs)[i].1 (hP cr hcr).1 hpt
  by_cases h : EPt.lt cr.under (sortedP cs)[i].1 = true
  · simp [h, this.1 h]
  · have h' : ¬ keyOf cr.under < keyOf (sortedP cs)[i].1 := fun hh => h (this.2 hh)
    simp only [Bool.not_eq_true] at h
    simp [h, h']

theorem mem_codeOf (cs : List Crossing) (e : GEv ℕ) :
    e ∈ codeOf cs ↔ ∃ j, ∃ h : j < cs.length, e = ⟨j, false, true⟩ ∨ e = ⟨j, true, true⟩ := by
  unfold codeOf
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, hj, h⟩ := (mem_passages cs x).1 ((sortedP_perm cs).subset hx)
    exact ⟨j, hj, by rcases h with rfl | rfl <;> simp⟩
  · rintro ⟨j, hj, h⟩
    rcases h with rfl | rfl
    · exact ⟨(cs[j].under, ⟨j, false, true⟩),
        (sortedP_perm cs).symm.subset ((mem_passages cs _).2 ⟨j, hj, Or.inl rfl⟩), rfl⟩
    · exact ⟨(cs[j].over, ⟨j, true, true⟩),
        (sortedP_perm cs).symm.subset ((mem_passages cs _).2 ⟨j, hj, Or.inr rfl⟩), rfl⟩

theorem length_codeOf (cs : List Crossing) : (codeOf cs).length = 2 * cs.length := by
  unfold codeOf
  rw [List.length_map, (sortedP_perm cs).length_eq, length_passages]

theorem hasOver_codeOf (cs : List Crossing) : HasOver (codeOf cs) := by
  intro e he
  obtain ⟨j, hj, h⟩ := (mem_codeOf cs e).1 he
  have hmem : (⟨j, true, true⟩ : GEv ℕ) ∈ codeOf cs := (mem_codeOf cs _).2 ⟨j, hj, Or.inr rfl⟩
  obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.1 hmem
  refine ⟨p, hp, ?_, ?_⟩
  · rw [hpe]
  · rw [hpe]; rcases h with rfl | rfl <;> rfl

theorem nUnd_total {cs : List Crossing} :
    nUnd (codeOf cs) (codeOf cs).length = cs.length := by
  unfold nUnd codeOf
  rw [List.take_of_length_le (by simp)]
  rw [List.filter_map, List.length_map]
  have h1 := ((sortedP_perm cs).filter (fun a : EPt × GEv ℕ => !a.2.over)).length_eq
  simp only [Function.comp_def] at *
  rw [h1]
  have := congrArg List.length (passages_under cs)
  simpa using this

/-! ## The sorted under-passages of `Len52` -/

theorem usorted_perm (cs : List Crossing) : (underSorted cs).Perm (cs.map (·.under)) := by
  unfold underSorted
  exact List.mergeSort_perm _ _

theorem usorted_length (cs : List Crossing) : (underSorted cs).length = cs.length := by
  rw [(usorted_perm cs).length_eq]; simp

theorem keys_under_nodup {cs : List Crossing} (hD : DistinctPos cs) :
    ((cs.map (·.under)).map keyOf).Nodup := by
  have h1 : (((passages cs).filter fun x => !x.2.over).map fun p => keyOf p.1).Nodup := by
    have hsub : (((passages cs).filter fun x => !x.2.over).map fun p => keyOf p.1).Sublist
        ((passages cs).map fun p => keyOf p.1) :=
      (List.filter_sublist).map _
    exact hsub.nodup hD
  have h2 : (((passages cs).filter fun x => !x.2.over).map fun p => keyOf p.1) =
      (cs.map (·.under)).map keyOf := by
    rw [← passages_under cs, List.map_map]; rfl
  rwa [h2] at h1

theorem usorted_pairwise {cs : List Crossing} (hP : PosDen cs) (hD : DistinctPos cs) :
    (underSorted cs).Pairwise (fun a b => keyOf a < keyOf b) := by
  unfold underSorted
  refine mergeSort_pairwise_lt keyOf (cs.map (·.under)) (keys_under_nodup hD) _ ?_
  intro a ha b hb
  obtain ⟨c1, hc1, rfl⟩ := List.mem_map.1 ha
  obtain ⟨c2, hc2, rfl⟩ := List.mem_map.1 hb
  have := EPt_lt_iff c2.under c1.under (hP c2 hc2).1 (hP c1 hc1).1
  by_cases h : EPt.lt c2.under c1.under = true
  · have h' := this.1 h
    simp [h, not_le.2 h']
  · have h' : ¬ keyOf c2.under < keyOf c1.under := fun hh => h (this.2 hh)
    simp only [Bool.not_eq_true] at h
    simp [h, not_lt.1 h']

/-- **F2.** the arc of an over-passage -/
theorem arc_of_over {cs : List Crossing} (p : EPt) :
    Len52.arcAt (underSorted cs) p = (cntU cs p + cs.length - 1) % cs.length := by
  unfold Len52.arcAt cntU
  rw [usorted_length]
  have := ((usorted_perm cs).filter (fun u => EPt.lt u p)).length_eq
  rw [this]

/-- **F1.** the index of an under-passage among the sorted under-passages -/
theorem idxOf_under {cs : List Crossing} (hP : PosDen cs) (hD : DistinctPos cs) (cr : Crossing) (hcr : cr ∈ cs) :
    Len52.idxOf (underSorted cs) cr.under = cntU cs cr.under := by
  have hpw := usorted_pairwise hP hD
  have hmem : cr.under ∈ underSorted cs := (usorted_perm cs).symm.subset (List.mem_map.2 ⟨cr, hcr, rfl⟩)
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hmem
  have hnd : (underSorted cs).Nodup := hpw.imp (fun h => ne_of_apply_ne keyOf (ne_of_lt h))
  have hidx : Len52.idxOf (underSorted cs) cr.under = i := by
    have h1 : Len52.idxOf (underSorted cs) cr.under = List.idxOf cr.under (underSorted cs) := rfl
    rw [h1, ← hie]
    exact hnd.idxOf_getElem i hi
  rw [hidx]
  have htake := take_eq_filter_lt (fun a b : EPt => keyOf a < keyOf b) (fun a => lt_irrefl _)
    (fun a b h => not_lt.2 h.le) (underSorted cs) hpw i hi
  have hlen : ((underSorted cs).take i).length = i := by
    simp [List.length_take, usorted_length]
    have := usorted_length cs
    omega
  rw [← hlen, htake, hie]
  unfold cntU
  rw [← ((usorted_perm cs).filter (fun u => EPt.lt u cr.under)).length_eq]
  congr 1
  apply List.filter_congr
  intro u hu
  have hu' := (usorted_perm cs).subset hu
  obtain ⟨c1, hc1, rfl⟩ := List.mem_map.1 hu'
  have := EPt_lt_iff c1.under cr.under (hP c1 hc1).1 (hP cr hcr).1
  by_cases h : EPt.lt c1.under cr.under = true
  · simp [h, this.1 h]
  · have h' : ¬ keyOf c1.under < keyOf cr.under := fun hh => h (this.2 hh)
    simp only [Bool.not_eq_true] at h
    simp [h, h']

/-! ## The rows of the Fox equations -/

theorem EPt_lt_irrefl (p : EPt) : EPt.lt p p = false := by
  simp [EPt.lt]

theorem cntU_lt {cs : List Crossing} (cr : Crossing) (hcr : cr ∈ cs) : cntU cs cr.under < cs.length := by
  unfold cntU
  have : ((cs.map (·.under)).filter fun u => EPt.lt u cr.under).length < (cs.map (·.under)).length := by
    rw [List.length_filter_lt_length_iff_exists]
    exact ⟨cr.under, List.mem_map.2 ⟨cr, hcr, rfl⟩, by simp [EPt_lt_irrefl]⟩
  simpa using this

theorem arcAt_codeOf (cs : List Crossing) (i : ℕ) :
    arcAt (codeOf cs) i = (nUnd (codeOf cs) i + cs.length - 1) % cs.length := by
  unfold arcAt
  rw [nUnd_total]

theorem passage_at {cs : List Crossing} (hP : PosDen cs) (hD : DistinctPos cs) (i : ℕ)
    (hi : i < (codeOf cs).length) :
    ∃ hi' : i < (sortedP cs).length, (codeOf cs)[i] = (sortedP cs)[i].2 ∧
      nUnd (codeOf cs) i = cntU cs (sortedP cs)[i].1 := by
  have hi' : i < (sortedP cs).length := by simpa [codeOf] using hi
  refine ⟨hi', by simp [codeOf], nUnd_codeOf hP hD i hi'⟩

/-- the data of the row of crossing `j`: the position of its under event, its arcs, and the arc of its over event -/
theorem row_data {cs : List Crossing} (hP : PosDen cs) (hD : DistinctPos cs) (j : ℕ) (hj : j < cs.length) :
    ∃ iu, ∃ hiu : iu < (codeOf cs).length, (codeOf cs)[iu] = ⟨j, false, true⟩ ∧
      arcAt (codeOf cs) iu = (cntU cs cs[j].under + cs.length - 1) % cs.length ∧
      arcAt (codeOf cs) (iu + 1) = cntU cs cs[j].under ∧
      arcAt (codeOf cs) (ovIdx (codeOf cs) j) = (cntU cs cs[j].over + cs.length - 1) % cs.length := by
  have hmemU : (⟨j, false, true⟩ : GEv ℕ) ∈ codeOf cs := (mem_codeOf cs _).2 ⟨j, hj, Or.inl rfl⟩
  have hunder : ∃ iu, ∃ h : iu < (sortedP cs).length, (sortedP cs)[iu] = (cs[j].under, ⟨j, false, true⟩) := by
    have : (cs[j].under, (⟨j, false, true⟩ : GEv ℕ)) ∈ sortedP cs :=
      (sortedP_perm cs).symm.subset ((mem_passages cs _).2 ⟨j, hj, Or.inl rfl⟩)
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 this
    exact ⟨i, hi, hie⟩
  obtain ⟨iu, hiu, hpu⟩ := hunder
  have hiuG : iu < (codeOf cs).length := by simpa [codeOf] using hiu
  obtain ⟨_, hG, hn⟩ := passage_at hP hD iu hiuG
  rw [hpu] at hG hn
  simp only at hG hn
  have hcnt := cntU_lt cs[j] (List.getElem_mem hj)
  refine ⟨iu, hiuG, hG, ?_, ?_, ?_⟩
  · rw [arcAt_codeOf, hn]
  · rw [arcAt_codeOf, nUnd_succ _ _ hiuG, hn]
    have : (codeOf cs)[iu].over = false := by rw [hG]
    simp only [this]
    simp
    exact Nat.mod_eq_of_lt hcnt
  · have hmemO : (⟨j, true, true⟩ : GEv ℕ) ∈ codeOf cs := (mem_codeOf cs _).2 ⟨j, hj, Or.inr rfl⟩
    have hex : ∃ p, ∃ h : p < (codeOf cs).length, (codeOf cs)[p].over = true ∧ (codeOf cs)[p].cid = j := by
      obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.1 hmemO
      exact ⟨p, hp, by rw [hpe], by rw [hpe]⟩
    obtain ⟨hp, hpo, hpc⟩ := ovIdx_spec (codeOf cs) j hex
    obtain ⟨hpP, hG2, hn2⟩ := passage_at hP hD (ovIdx (codeOf cs) j) hp
    have hmem : (sortedP cs)[ovIdx (codeOf cs) j] ∈ passages cs :=
      (sortedP_perm cs).subset (List.getElem_mem hpP)
    obtain ⟨j', hj', h'⟩ := (mem_passages cs _).1 hmem
    rw [arcAt_codeOf, hn2]
    rcases h' with h' | h'
    · exfalso
      rw [hG2, h'] at hpo
      simp at hpo
    · rw [hG2, h'] at hpc
      simp only at hpc
      subst hpc
      rw [h']

/-! ## The dot product of `Len52.dotI` and the rows -/

/-- the dot product of `Len52.dotI` as a sum over the positions -/
def dotS (c : ℕ) (r : List ℤ) (x : List ℕ) : ℤ :=
  ∑ k ∈ Finset.range c, r.getD k 0 * (x.getD k 0 : ℤ)

theorem dotI_eq (c : ℕ) (r : List ℤ) (x : List ℕ) (hr : r.length = c) (hx : x.length = c) :
    dotI r x = dotS c r x := by
  unfold dotI dotS
  have hz : List.zipWith (fun (a : ℤ) (b : ℕ) => a * (b : ℤ)) r x =
      (List.range c).map (fun k => r.getD k 0 * (x.getD k 0 : ℤ)) := by
    apply List.ext_getElem
    · simp [hr, hx]
    · intro n h1 h2
      have hn : n < c := by simpa [hr, hx] using h1
      simp [List.getElem_zipWith, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hr ▸ hn : n < r.length),
        List.getElem?_eq_getElem (hx ▸ hn : n < x.length)]
  rw [hz, ← List.sum_eq_foldl, Finset.sum_eq_multiset_sum]
  rfl

theorem length_bump (c a : ℕ) (v : ℤ) (row : List ℤ) : (bump c a v row).length = c := by
  simp [bump]

theorem getD_bump (c a : ℕ) (v : ℤ) (row : List ℤ) {k : ℕ} (hk : k < c) :
    (bump c a v row).getD k 0 = row.getD k 0 + (if k = a then v else 0) := by
  simp [bump, List.getD_eq_getElem?_getD, hk]

theorem dotS_bump (c a : ℕ) (v : ℤ) (row : List ℤ) (x : List ℕ) (ha : a < c) :
    dotS c (bump c a v row) x = dotS c row x + v * (x.getD a 0 : ℤ) := by
  unfold dotS
  have : ∀ k ∈ Finset.range c, (bump c a v row).getD k 0 * (x.getD k 0 : ℤ) =
      row.getD k 0 * (x.getD k 0 : ℤ) + (if k = a then v * (x.getD k 0 : ℤ) else 0) := by
    intro k hk
    rw [getD_bump c a v row (Finset.mem_range.1 hk)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range c) a]
  simp [ha]

theorem dotS_zero (c : ℕ) (x : List ℕ) : dotS c (List.replicate c 0) x = 0 := by
  unfold dotS
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := Finset.mem_range.1 hk
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hk']

/-- the Fox equation of one crossing -/
theorem dotI_row {c : ℕ} (e o : ℕ) (x : List ℕ) (hx : x.length = c) (he : e < c) (ho : o < c) (he' : (e + c - 1) % c < c) :
    dotI (bump c o 2 (bump c ((e + c - 1) % c) (-1) (bump c e (-1) (List.replicate c 0)))) x =
      2 * (x.getD o 0 : ℤ) - (x.getD ((e + c - 1) % c) 0 : ℤ) - (x.getD e 0 : ℤ) := by
  rw [dotI_eq c _ x (length_bump _ _ _ _) hx, dotS_bump c o 2 _ x ho, dotS_bump c _ (-1) _ x he',
    dotS_bump c e (-1) _ x he, dotS_zero]
  ring

/-! ## The dihedral quandle of order 7 -/

/-- the dihedral quandle `Z/7`, `x ◃ y = 2 x - y` -/
abbrev R7 : Type := AlexQ 7 (-1) (-1) (by decide)

theorem ac_R7 (ε : Bool) (o x : R7) :
    (show ZMod 7 from (ac ε o x : R7)) = 2 * (show ZMod 7 from o) - (show ZMod 7 from x) := by
  cases ε
  · show (1 - (-1 : ZMod 7)) * (show ZMod 7 from o) + (-1) * (show ZMod 7 from x) = _
    ring
  · show (1 - (-1 : ZMod 7)) * (show ZMod 7 from o) + (-1) * (show ZMod 7 from x) = _
    ring

theorem card_R7 : Fintype.card R7 = 7 := ZMod.card 7

theorem colG_nil : colG R7 ([] : List (GEv ℕ)) = 7 := by
  unfold colG names gtr
  simp [sumOver, card_R7]

/-! ## From the count to a non-constant solution of the Fox equations -/

/-- the Fox equations of `cs` have a solution mod 7 that takes two different values -/
def FoxNonconst (cs : List Crossing) : Prop :=
  ∃ x : List ℕ, x.length = cs.length ∧ (∀ a ∈ x, a < 7) ∧ (∀ r ∈ foxRows cs, dotI r x % 7 = 0) ∧
    ∃ i j, ∃ (hi : i < x.length) (hj : j < x.length), x[i] ≠ x[j]

theorem exists_nonconst_arcSol {cs : List Crossing} (hc : 0 < nUnd (codeOf cs) (codeOf cs).length)
    (h7 : 7 < colG R7 (codeOf cs)) :
    ∃ x : Fin (nUnd (codeOf cs) (codeOf cs).length) → R7, ArcSol (codeOf cs) hc x ∧ ∃ a b, x a ≠ x b := by
  classical
  have hle := colG_le_card (Q := R7) (codeOf cs) (hasOver_codeOf cs) hc
  by_contra hno
  push_neg at hno
  have hsub : Finset.univ.filter (ArcSol (Q := R7) (codeOf cs) hc) ⊆
      Finset.univ.image (fun v : R7 => (fun _ : Fin (nUnd (codeOf cs) (codeOf cs).length) => v)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_image]
    refine ⟨x ⟨0, hc⟩, Finset.mem_univ _, ?_⟩
    funext a
    exact hno x hx.2 ⟨0, hc⟩ a
  have := (Finset.card_le_card hsub).trans (Finset.card_image_le (s := Finset.univ))
  rw [Finset.card_univ, card_R7] at this
  omega

theorem foxNonconst_of_colG {cs : List Crossing} (hP : PosDen cs) (hD : DistinctPos cs)
    (h7 : 7 < colG R7 (codeOf cs)) : FoxNonconst cs := by
  classical
  have hcs : 0 < cs.length := by
    rcases Nat.eq_zero_or_pos cs.length with h | h
    · exfalso
      have : cs = [] := List.length_eq_zero_iff.1 h
      subst this
      have hnil : codeOf ([] : List Crossing) = [] := by simp [codeOf, sortedP, passages]
      rw [hnil, colG_nil] at h7
      omega
    · exact h
  have hnu : nUnd (codeOf cs) (codeOf cs).length = cs.length := nUnd_total
  have hc : 0 < nUnd (codeOf cs) (codeOf cs).length := by rw [hnu]; exact hcs
  obtain ⟨x, hx, a0, b0, hab⟩ := exists_nonconst_arcSol hc h7
  let xz : ℕ → ZMod 7 := fun k => (show ZMod 7 from (xa (codeOf cs) hc x k : R7))
  have hxl : ∀ k, k < cs.length → ((List.range cs.length).map (fun k => (xz k).val)).getD k 0 = (xz k).val := by
    intro k hk
    simp [List.getD_eq_getElem?_getD, hk]
  refine ⟨(List.range cs.length).map (fun k => (xz k).val), by simp, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 ha
    exact ZMod.val_lt _
  · intro r hr
    unfold foxRows at hr
    simp only [List.mem_map] at hr
    obtain ⟨cr, hcr, hrr⟩ := hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hcr
    obtain ⟨iu, hiu, hGiu, h1, h2, h3⟩ := row_data hP hD j hj
    have hF1 := idxOf_under hP hD cs[j] hcr
    have hF2 := arc_of_over (cs := cs) cs[j].over
    subst hrr
    simp only [hF1, hF2]
    have he : cntU cs cs[j].under < cs.length := cntU_lt _ hcr
    have ho : (cntU cs cs[j].over + cs.length - 1) % cs.length < cs.length := Nat.mod_lt _ hcs
    have he' : (cntU cs cs[j].under + cs.length - 1) % cs.length < cs.length := Nat.mod_lt _ hcs
    rw [dotI_row (cntU cs cs[j].under) _ _ (by simp) he ho he']
    have hover : (codeOf cs)[iu].over = false := by rw [hGiu]
    have heq := hx iu hiu hover
    simp only [hGiu] at heq
    rw [h2, h3, h1] at heq
    have hxz := ac_R7 true (xa (codeOf cs) hc x ((cntU cs cs[j].over + cs.length - 1) % cs.length))
      (xa (codeOf cs) hc x ((cntU cs cs[j].under + cs.length - 1) % cs.length))
    have heq' : (show ZMod 7 from (xa (codeOf cs) hc x (cntU cs cs[j].under) : R7)) =
        2 * (show ZMod 7 from (xa (codeOf cs) hc x ((cntU cs cs[j].over + cs.length - 1) % cs.length) : R7)) -
          (show ZMod 7 from (xa (codeOf cs) hc x ((cntU cs cs[j].under + cs.length - 1) % cs.length) : R7)) := by
      rw [← hxz, ← heq]
    rw [hxl _ he, hxl _ ho, hxl _ he']
    have hdvd : ((7 : ℕ) : ℤ) ∣ 2 * ((xz ((cntU cs cs[j].over + cs.length - 1) % cs.length)).val : ℤ) -
        ((xz ((cntU cs cs[j].under + cs.length - 1) % cs.length)).val : ℤ) -
        ((xz (cntU cs cs[j].under)).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      have : xz (cntU cs cs[j].under) = 2 * xz ((cntU cs cs[j].over + cs.length - 1) % cs.length) -
          xz ((cntU cs cs[j].under + cs.length - 1) % cs.length) := heq'
      rw [this]; ring
    exact Int.emod_eq_zero_of_dvd (by exact_mod_cast hdvd)
  · have ha : a0.val < cs.length := by have := a0.2; omega
    have hb : b0.val < cs.length := by have := b0.2; omega
    refine ⟨a0.val, b0.val, by simpa using ha, by simpa using hb, ?_⟩
    simp only [List.getElem_map, List.getElem_range]
    intro h
    have h' := ZMod.val_injective 7 h
    have key : ∀ a : Fin (nUnd (codeOf cs) (codeOf cs).length), xz a.val = (show ZMod 7 from (x a : R7)) := by
      intro a
      have : (⟨a.val % nUnd (codeOf cs) (codeOf cs).length, Nat.mod_lt _ hc⟩ :
          Fin (nUnd (codeOf cs) (codeOf cs).length)) = a := Fin.ext (Nat.mod_eq_of_lt a.2)
      simp only [xz, xa, this]
      all_goals rfl
    apply hab
    have := (key a0).symm.trans (h'.trans (key b0))
    exact this

end Lean42
