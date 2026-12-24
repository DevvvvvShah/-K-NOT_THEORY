/-
  L42.SP.GW.Gap — GW3 accepts every node of a `Survive` word w: the gap of w is a relaxed walk.

  At w's node with H head and T tail letters (R = N - H - T letters missing) the gap of w is the walk
  v_H, v_{H+1}, ..., v_{N-T} with letters w_H, ..., w_{N-T-1}. It steps on free allowed cells (`Good`),
  makes no U-turn and no U of width one (`noU1`, `noU2`, read through the origin), its last cell v_{N-T-1}
  is an entry cell, and it meets every chosen obligation (each one is a pending obligation of the node,
  filtered by `gGood`, and has a site in the gap that passes the filter). So `RW` holds for it, the
  lower bound at the root is at most R (`h_adm`), and the memo search finds a walk (`gwDfs_sound`).
-/
import L42.SP.GW.Build

namespace L42.SP
open Lean42.Spec L42

theorem ne_rev_symm {a b : Nat} (h : a ≠ rev b) : b ≠ rev a := by
  intro h'; apply h; rw [h', rev_rev]

/-- elements of the kept list come from the list -/
theorem keep_mem : ∀ (L : List (List Nat)) (ks : List (List Nat)) (o : List Nat),
    o ∈ L.foldl keepStep ks → o ∈ ks ∨ o ∈ L
  | [], ks, o, h => Or.inl h
  | x :: xs, ks, o, h => by
    rw [List.foldl_cons] at h
    rcases keep_mem xs _ o h with h | h
    · unfold keepStep at h
      split at h
      · exact Or.inl h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem chosen_mem {occ : Array Bool} {s : St} {R i : Nat} (hi : i < gK occ s R) :
    gS occ s R i ∈ gCand occ s R := by
  have h1 : gS occ s R i ∈ gChosen occ s R := by
    unfold gS; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  unfold gChosen at h1
  rcases keep_mem _ [] _ (List.mem_of_mem_take h1) with h | h
  · exact absurd h List.not_mem_nil
  · exact List.mem_mergeSort.1 h

section
variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
  {occ : Array Bool} {s : St} (hG : Good w occ s)
include hS hN hG

theorem box_Pv {p : Nat} (hp : p < w.length) : Box (Pv w p) := by
  by_cases h0 : p = 0
  · subst h0; unfold Pv; rw [vtx_zero, ← ORG_eq]; exact box_ORG
  · exact allowed_box (allowed_vtx hS hN (by omega) hp)

theorem src_gap {p : Nat} (h1 : s.H ≤ p) (h2 : p < w.length - s.T) : Src occ s.hdE (Pv w p) := by
  by_cases he : p = s.H
  · left; rw [he, hdE_eq hG]
  · right
    exact ⟨occ_free hS hN hG.occ (by omega) h2, allowed_vtx hS hN (by omega) (by omega)⟩

/-- the occupancy seen by `avail` at the root of GW3 (a is placed already) -/
theorem occIs_root : OccIs w s.H s.T (occ' occ s.hdE) := by
  intro q
  unfold occ'
  rw [Bool.or_eq_true, beq_iff_eq, hG.occ q, hdE_eq hG]
  constructor
  · rintro (h | h)
    · exact ⟨s.H, by omega, by have := hG.gap; omega, h⟩
    · exact h
  · intro h; exact Or.inr h

theorem avail_gap {p : Nat} (h1 : s.H < p) (h2 : p < w.length - s.T) :
    2 ≤ avail occ s.hdE s.hdE s.tlE (Pv w p) := by
  have h6 := hS.1.2.1
  have hO := occIs_root hS hN hG
  have hne : rev (dir w (p - 1)) ≠ dir w p := by
    intro h
    have := noU1 hS hN (j := p - 1) (by omega)
    rw [show p - 1 + 1 = p by omega, mod_lt' (by omega)] at this
    exact this h.symm
  apply avail_two (rev_lt (dir_lt h6 _)) (dir_lt h6 _) hne
  · rw [mvrev_Pv hS hN (by omega) (by omega)]
    apply usable_one
    by_cases h : p - 1 = s.H
    · left; rw [h, hdE_eq hG]
    · right; right
      exact ⟨occ_free hS hN hO (by omega) (by omega), allowed_vtx hS hN (by omega) (by omega)⟩
  · rw [mv_Pv hS hN (by omega)]
    apply usable_one
    by_cases h : p + 1 = w.length - s.T
    · right; left; rw [h, tlE_eq hG]
    · right; right
      exact ⟨occ_free hS hN hO (by omega) (by omega), allowed_vtx hS hN (by omega) (by omega)⟩

/-- the last cell of the gap is an entry cell -/
theorem ent_last (R : Nat) :
    (⟨ux (Pv w (w.length - s.T - 1)), uy (Pv w (w.length - s.T - 1)), uz (Pv w (w.length - s.T - 1))⟩ : C3)
      ∈ gEnt occ s := by
  have h4 := len4 hS hN
  have hgap := hG.gap
  have h6 := hS.1.2.1
  apply gEnt_complete (box_Pv hS hN hG (by omega)) (dir_lt h6 _)
  · rw [tlE_eq hG, mv_Pv hS hN (by omega), show w.length - s.T - 1 + 1 = w.length - s.T by omega]
  · rw [fwdL_eq hG, headD_eq, gm]
    by_cases h : 0 < s.H + s.T
    · rw [if_pos h, Option.getD_some, rv_eq]
      have := noU1 hS hN (j := w.length - s.T - 1) (by omega)
      rw [show w.length - s.T - 1 + 1 = w.length - s.T + 0 by omega] at this
      exact ne_rev_symm this
    · rw [if_neg h]; have := dir_lt h6 (w.length - s.T - 1); have : rv 7 = 6 := rfl
      simp only [Option.getD_none]; omega
  · rw [fwdL_eq hG, getD_eq, gm]
    by_cases h : 1 < s.H + s.T
    · rw [if_pos h, Option.getD_some, rv_eq]
      have := noU2 hS hN (i := w.length - s.T - 1) (by omega)
      rw [show w.length - s.T - 1 + 2 = w.length - s.T + 1 by omega] at this
      exact ne_rev_symm this
    · rw [if_neg h]; have := dir_lt h6 (w.length - s.T - 1); have : rv 7 = 6 := rfl
      simp only [Option.getD_none]; omega
  · exact src_gap hS hN hG (by omega) (by omega)

theorem d3_self {p : Nat} (hp : p < 4096 * 29) : d3 (ux p) (uy p) (uz p) (ux p) (uy p) (uz p) = 0 :=
  UInt32.toNat_inj.1 (by rw [d3_toNat hp hp, mdist_self]; rfl)

/-- the cell two letters before the end of the gap is a cell of `gE2` -/
theorem ent2_last (hH : s.H + 2 < w.length - s.T) :
    (⟨ux (Pv w (w.length - s.T - 2)), uy (Pv w (w.length - s.T - 2)), uz (Pv w (w.length - s.T - 2))⟩ : C3)
      ∈ (gE2 occ s).toList := by
  have h4 := len4 hS hN
  have hgap := hG.gap
  have h6 := hS.1.2.1
  apply gE2_complete (c := Pv w (w.length - s.T - 1)) (k := dir w (w.length - s.T - 1))
    (k2 := dir w (w.length - s.T - 2)) (box_Pv hS hN hG (by omega)) (box_Pv hS hN hG (by omega))
    (dir_lt h6 _) (dir_lt h6 _)
  · rw [tlE_eq hG, mv_Pv hS hN (by omega), show w.length - s.T - 1 + 1 = w.length - s.T by omega]
  · rw [fwdL_eq hG, headD_eq, gm]
    by_cases h : 0 < s.H + s.T
    · rw [if_pos h, Option.getD_some, rv_eq]
      have := noU1 hS hN (j := w.length - s.T - 1) (by omega)
      rw [show w.length - s.T - 1 + 1 = w.length - s.T + 0 by omega] at this
      exact ne_rev_symm this
    · rw [if_neg h]; have := dir_lt h6 (w.length - s.T - 1); have : rv 7 = 6 := rfl
      simp only [Option.getD_none]; omega
  · rw [fwdL_eq hG, getD_eq, gm]
    by_cases h : 1 < s.H + s.T
    · rw [if_pos h, Option.getD_some, rv_eq]
      have := noU2 hS hN (i := w.length - s.T - 1) (by omega)
      rw [show w.length - s.T - 1 + 2 = w.length - s.T + 1 by omega] at this
      exact ne_rev_symm this
    · rw [if_neg h]; have := dir_lt h6 (w.length - s.T - 1); have : rv 7 = 6 := rfl
      simp only [Option.getD_none]; omega
  · exact src_gap hS hN hG (by omega) (by omega)
  · rw [mv_Pv hS hN (by omega), show w.length - s.T - 2 + 1 = w.length - s.T - 1 by omega]
  · rw [rv_eq]
    have := noU1 hS hN (j := w.length - s.T - 2) (by omega)
    rw [Nat.mod_eq_of_lt (by omega), show w.length - s.T - 2 + 1 = w.length - s.T - 1 by omega] at this
    exact this
  · rw [fwdL_eq hG, headD_eq, gm]
    by_cases h : 0 < s.H + s.T
    · rw [if_pos h, Option.getD_some, rv_eq]
      have := noU2 hS hN (i := w.length - s.T - 2) (by omega)
      rw [show w.length - s.T - 2 + 2 = w.length - s.T + 0 by omega] at this
      exact ne_rev_symm this
    · rw [if_neg h]; have := dir_lt h6 (w.length - s.T - 2); have : rv 7 = 6 := rfl
      simp only [Option.getD_none]; omega
  · exact src_gap hS hN hG (by omega) (by omega)

/-- a gap vertex passes the site filter of GW3 -/
theorem good_gap {p : Nat} (h1 : s.H < p) (h2 : p < w.length - s.T) :
    gGood occ s (w.length - s.H - s.T) (Pv w p) = true := by
  have hgap := hG.gap
  have he := ent_last hS hN hG (w.length - s.H - s.T)
  have hte : (gToEnd occ s (Pv w p)).toNat ≤ w.length - s.T - p := by
    unfold gToEnd endD
    split
    · have : (1 : UInt32).toNat = 1 := rfl
      rw [this]; omega
    · rename_i hany
      have hp2 : p + 2 ≤ w.length - s.T := by
        refine Classical.byContradiction fun hc => hany ?_
        have hpe : p = w.length - s.T - 1 := by omega
        rw [Array.any_eq_true']
        refine ⟨_, Array.mem_toList_iff.1 (by rw [List.toList_toArray]; exact he), ?_⟩
        simp only
        rw [hpe, d3_self hS hN hG (box_lt (box_Pv hS hN hG (by omega)))]
        rfl
      have he2 := ent2_last hS hN hG (by omega : s.H + 2 < w.length - s.T)
      rw [← Array.foldl_toList]
      refine Nat.le_trans (foldl_min_u32 (fun (e : C3) =>
        d3 (ux (Pv w p)) (uy (Pv w p)) (uz (Pv w p)) e.x e.y e.z + 2) _ 1000 he2) ?_
      simp only
      rw [UInt32.toNat_add, d3_toNat (box_lt (box_Pv hS hN hG (by omega)))
        (box_lt (box_Pv hS hN hG (by omega)))]
      have hd := (mdist_Pv hS hN (i := p) (j := w.length - s.T - 2) (by omega) (by omega)).1
      have : (2 : UInt32).toNat = 2 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
      omega
  have hma := (mdist_Pv hS hN (i := s.H) (j := p) (by omega) (by omega)).1
  unfold gGood
  rw [hdE_eq hG] at *
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  have := avail_gap hS hN hG h1 h2
  rw [hdE_eq hG] at this; exact this

/-- every chosen obligation has a site in the gap -/
theorem chosen_gap {i : Nat} (hi : i < gK occ s (w.length - s.H - s.T)) :
    ∃ p, s.H < p ∧ p < w.length - s.T ∧ Pv w p ∈ gS occ s (w.length - s.H - s.T) i := by
  have hc := chosen_mem hi
  unfold gCand at hc
  obtain ⟨ob, hob, he⟩ := List.mem_map.1 hc
  obtain ⟨x, hx, p, hp1, hp2, rfl⟩ := hG.pend ob hob
  refine ⟨p, hp1, hp2, ?_⟩
  rw [← he, List.mem_filter]
  exact ⟨hx, good_gap hS hN hG hp1 hp2⟩

theorem cand_ne : ∀ o ∈ gCand occ s (w.length - s.H - s.T), o ≠ [] := by
  intro o ho
  unfold gCand at ho
  obtain ⟨ob, hob, he⟩ := List.mem_map.1 ho
  obtain ⟨x, hx, p, hp1, hp2, rfl⟩ := hG.pend ob hob
  intro h0
  have : Pv w p ∈ o := by rw [← he, List.mem_filter]; exact ⟨hx, good_gap hS hN hG hp1 hp2⟩
  rw [h0] at this; exact absurd this List.not_mem_nil

end

/-- the obligations met by the gap walk after u steps -/
def maskU (g : GW) (w : List Nat) (H : Nat) : Nat → Nat
  | 0 => 0
  | u + 1 => g.hits (Pv w (H + u + 1)) (maskU g w H u)

/-- the letter before the gap walk's step u, and the one before it -/
def L1 (w : List Nat) (s : St) (u : Nat) : Nat := if u = 0 then s.backL.headD 7 else dir w (s.H + u - 1)
def L2 (w : List Nat) (s : St) (u : Nat) : Nat := if u = 0 then s.backL.getD 1 7 else L1 w s (u - 1)

section
variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
  {occ : Array Bool} {s : St} (hG : Good w occ s)
include hS hN hG

theorem testBit_maskU (j : Nat) : ∀ u, (maskU (gG occ s (w.length - s.H - s.T)) w s.H u).testBit j = true ↔
    j < gK occ s (w.length - s.H - s.T) ∧
      ∃ x, 1 ≤ x ∧ x ≤ u ∧ Pv w (s.H + x) ∈ gS occ s (w.length - s.H - s.T) j
  | 0 => by
    simp only [maskU, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨_, x, h1, h2, _⟩; omega
  | u + 1 => by
    simp only [maskU]
    rw [testBit_hits gInv, Bool.or_eq_true, testBit_maskU j u]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨hj, x, h1, h2, h3⟩ | ⟨hj, h⟩)
      · exact ⟨hj, x, h1, by omega, h3⟩
      · exact ⟨hj, u + 1, by omega, Nat.le_refl _, by rw [← Nat.add_assoc]; exact h⟩
    · rintro ⟨hj, x, h1, h2, h3⟩
      by_cases hx : x = u + 1
      · right; subst hx; exact ⟨hj, by rw [Nat.add_assoc]; exact h3⟩
      · left; exact ⟨hj, x, h1, by omega, h3⟩

theorem maskOf_maskU (u : Nat) :
    MaskOf (gK occ s (w.length - s.H - s.T)) (maskU (gG occ s (w.length - s.H - s.T)) w s.H u) :=
  fun j hj => ((testBit_maskU hS hN hG j u).1 hj).1

theorem maskU_full :
    maskU (gG occ s (w.length - s.H - s.T)) w s.H (w.length - s.H - s.T - 1) =
      (gG occ s (w.length - s.H - s.T)).full := by
  have hgap := hG.gap
  have h := (mask_eq_full (maskOf_maskU hS hN hG (w.length - s.H - s.T - 1))).2 (by
    intro j hj
    obtain ⟨p, hp1, hp2, hp3⟩ := chosen_gap hS hN hG hj
    exact (testBit_maskU hS hN hG j _).2 ⟨hj, p - s.H, by omega, by omega,
      by rw [show s.H + (p - s.H) = p by omega]; exact hp3⟩)
  rw [beq_iff_eq] at h
  rw [h]; exact gFull_eq.symm

/-- the gap walk has no U-turn at step u -/
theorem L1_ok {u : Nat} (hu : u < w.length - s.H - s.T) : dir w (s.H + u) ≠ rv (L1 w s u) := by
  have h6 := hS.1.2.1
  have h4 := len4 hS hN
  have hgap := hG.gap
  unfold L1
  by_cases h0 : u = 0
  · subst h0
    rw [if_pos rfl, backL_eq hG, headD_eq, gm, Nat.add_zero]
    by_cases h : 0 < s.H + s.T
    · rw [if_pos h, Option.getD_some, rv_eq]
      have := noU1 hS hN (j := (s.H + w.length - 1 - 0) % w.length) (Nat.mod_lt _ (by omega))
      rw [Nat.mod_add_mod, show s.H + w.length - 1 - 0 + 1 = s.H + w.length by omega,
        mod_add' (by omega)] at this
      exact this
    · rw [if_neg h]; have := dir_lt h6 s.H; have : rv 7 = 6 := rfl; simp only [Option.getD_none]; omega
  · rw [if_neg h0, rv_eq]
    have := noU1 hS hN (j := s.H + u - 1) (by omega)
    rw [show s.H + u - 1 + 1 = s.H + u by omega, mod_lt' (by omega)] at this
    exact this

/-- the gap walk has no U of width one at step u -/
theorem L2_ok {u : Nat} (hu : u < w.length - s.H - s.T) : dir w (s.H + u) ≠ rv (L2 w s u) := by
  have h6 := hS.1.2.1
  have h4 := len4 hS hN
  have hgap := hG.gap
  unfold L2
  by_cases h0 : u = 0
  · subst h0
    rw [if_pos rfl, backL_eq hG, getD_eq, gm, Nat.add_zero]
    by_cases h : 1 < s.H + s.T
    · rw [if_pos h, Option.getD_some, rv_eq]
      have := noU2 hS hN (i := (s.H + w.length - 1 - 1) % w.length) (Nat.mod_lt _ (by omega))
      rw [Nat.mod_add_mod, show s.H + w.length - 1 - 1 + 2 = s.H + w.length by omega,
        mod_add' (by omega)] at this
      exact this
    · rw [if_neg h]; have := dir_lt h6 s.H; have : rv 7 = 6 := rfl; simp only [Option.getD_none]; omega
  · rw [if_neg h0]
    unfold L1
    by_cases h1 : u - 1 = 0
    · rw [if_pos h1, backL_eq hG, headD_eq, gm]
      by_cases h : 0 < s.H + s.T
      · rw [if_pos h, Option.getD_some, rv_eq]
        have := noU2 hS hN (i := (s.H + w.length - 1 - 0) % w.length) (Nat.mod_lt _ (by omega))
        rw [Nat.mod_add_mod, show s.H + w.length - 1 - 0 + 2 = (s.H + u) + w.length by omega,
          mod_add' (by omega)] at this
        exact this
      · rw [if_neg h]; have := dir_lt h6 (s.H + u); have : rv 7 = 6 := rfl
        simp only [Option.getD_none]; omega
    · rw [if_neg h1, rv_eq]
      have := noU2 hS hN (i := s.H + (u - 1) - 1) (by omega)
      rw [show s.H + (u - 1) - 1 + 2 = s.H + u by omega, mod_lt' (by omega)] at this
      exact this

/-- the gap of w, from step u on, is a relaxed walk of GW3 -/
theorem rw_gap : ∀ v, v < w.length - s.H - s.T →
    RW occ (gG occ s (w.length - s.H - s.T))
      (Pv w (s.H + (w.length - s.H - s.T - 1 - v)))
      (maskU (gG occ s (w.length - s.H - s.T)) w s.H (w.length - s.H - s.T - 1 - v))
      (L1 w s (w.length - s.H - s.T - 1 - v)) (L2 w s (w.length - s.H - s.T - 1 - v)) (v + 1)
  | 0, hv => by
    have h6 := hS.1.2.1
    have h4 := len4 hS hN
    have hgap := hG.gap
    have e : s.H + (w.length - s.H - s.T - 1 - 0) = w.length - s.T - 1 := by omega
    have hu : w.length - s.H - s.T - 1 - 0 < w.length - s.H - s.T := by omega
    have l1 := L1_ok hS hN hG hu
    have l2 := L2_ok hS hN hG hu
    rw [e] at l1 l2 ⊢
    apply RW.close (dd := dir w (w.length - s.T - 1)) (dir_lt h6 _) l1 l2
    · show mv (Pv w (w.length - s.T - 1)) (dir w (w.length - s.T - 1)) = s.tlE
      rw [tlE_eq hG, mv_Pv hS hN (by omega), show w.length - s.T - 1 + 1 = w.length - s.T by omega]
    · exact maskU_full hS hN hG
    · show dir w (w.length - s.T - 1) ≠ rv (s.fwdL.headD 7)
      rw [fwdL_eq hG, headD_eq, gm]
      by_cases h : 0 < s.H + s.T
      · rw [if_pos h, Option.getD_some, rv_eq]
        have := noU1 hS hN (j := w.length - s.T - 1) (by omega)
        rw [show w.length - s.T - 1 + 1 = w.length - s.T + 0 by omega] at this
        exact ne_rev_symm this
      · rw [if_neg h]; have := dir_lt h6 (w.length - s.T - 1); have : rv 7 = 6 := rfl
        simp only [Option.getD_none]; omega
    · show L1 w s (w.length - s.H - s.T - 1 - 0) ≠ rv (s.fwdL.headD 7)
      rw [fwdL_eq hG, headD_eq, gm]
      by_cases h : 0 < s.H + s.T
      · rw [if_pos h, Option.getD_some, rv_eq]
        unfold L1
        by_cases hR1 : w.length - s.H - s.T - 1 - 0 = 0
        · rw [if_pos hR1, backL_eq hG, headD_eq, gm, if_pos h, Option.getD_some]
          have := noU2 hS hN (i := (s.H + w.length - 1 - 0) % w.length) (Nat.mod_lt _ (by omega))
          rw [Nat.mod_add_mod, show s.H + w.length - 1 - 0 + 2 = (w.length - s.T + 0) + w.length by omega,
            Nat.add_mod_right] at this
          exact ne_rev_symm this
        · rw [if_neg hR1]
          have := noU2 hS hN (i := s.H + (w.length - s.H - s.T - 1 - 0) - 1) (by omega)
          rw [show s.H + (w.length - s.H - s.T - 1 - 0) - 1 + 2 = w.length - s.T + 0 by omega] at this
          exact ne_rev_symm this
      · rw [if_neg h]
        have : L1 w s (w.length - s.H - s.T - 1 - 0) < 6 ∨ L1 w s (w.length - s.H - s.T - 1 - 0) = 7 := by
          unfold L1
          split
          · rw [backL_eq hG, headD_eq, gm, if_neg h]; right; rfl
          · left; have := dir_lt h6 (s.H + (w.length - s.H - s.T - 1 - 0) - 1); omega
        have : rv 7 = 6 := rfl
        simp only [Option.getD_none]
        omega
    · show dir w (w.length - s.T - 1) ≠ rv (s.fwdL.getD 1 7)
      rw [fwdL_eq hG, getD_eq, gm]
      by_cases h : 1 < s.H + s.T
      · rw [if_pos h, Option.getD_some, rv_eq]
        have := noU2 hS hN (i := w.length - s.T - 1) (by omega)
        rw [show w.length - s.T - 1 + 2 = w.length - s.T + 1 by omega] at this
        exact ne_rev_symm this
      · rw [if_neg h]; have := dir_lt h6 (w.length - s.T - 1); have : rv 7 = 6 := rfl
        simp only [Option.getD_none]; omega
  | v + 1, hv => by
    have h6 := hS.1.2.1
    have hgap := hG.gap
    obtain ⟨u, hu⟩ : ∃ u, u = w.length - s.H - s.T - 1 - (v + 1) := ⟨_, rfl⟩
    have e1 : w.length - s.H - s.T - 1 - v = u + 1 := by omega
    have ih := rw_gap v (by omega)
    rw [e1] at ih
    rw [← hu]
    have hlt : u < w.length - s.H - s.T := by omega
    have hmv : mv (Pv w (s.H + u)) (dir w (s.H + u)) = Pv w (s.H + u + 1) := mv_Pv hS hN (by omega)
    apply RW.step (dd := dir w (s.H + u)) (dir_lt h6 _) (L1_ok hS hN hG hlt) (L2_ok hS hN hG hlt)
    · rw [hmv]
      show Pv w (s.H + u + 1) ≠ s.tlE
      rw [tlE_eq hG]
      intro he
      rcases Pv_inj hS hN (by omega) (by omega) he with h | h | h <;> omega
    · rw [hmv]; exact occ_free hS hN hG.occ (by omega) (by omega)
    · rw [hmv]; exact allowed_vtx hS hN (by omega) (by omega)
    · rw [hmv]
      have eL1 : L1 w s (u + 1) = dir w (s.H + u) := by
        unfold L1; rw [if_neg (by omega)]; congr 1
      have eL2 : L2 w s (u + 1) = L1 w s u := by unfold L2; rw [if_neg (by omega)]; rfl
      rw [← eL1, ← eL2]
      show RW occ _ (Pv w (s.H + u + 1)) (maskU _ w s.H (u + 1)) _ _ _
      rw [show s.H + u + 1 = s.H + (u + 1) by omega]
      exact ih

/-- **GW3 accepts every node of w.** -/
theorem gwOk_true (lim : Nat) : (gwOk occ s (w.length - s.H - s.T) lim).1 = true := by
  have h6 := hS.1.2.1
  have h4 := len4 hS hN
  have hgap := hG.gap
  have hI := gInv (occ := occ) (s := s) (R := w.length - s.H - s.T)
  have hw := rw_gap hS hN hG (w.length - s.H - s.T - 1) (by omega)
  rw [show w.length - s.H - s.T - 1 - (w.length - s.H - s.T - 1) = 0 by omega,
    show w.length - s.H - s.T - 1 + 1 = w.length - s.H - s.T by omega, Nat.add_zero] at hw
  simp only [maskU, L1, L2, if_pos] at hw
  rw [← hdE_eq hG] at hw
  have hm0 : MaskOf (gK occ s (w.length - s.H - s.T)) 0 := fun j hj => by simp at hj
  have hh : (gG occ s (w.length - s.H - s.T)).prune 0 s.hdE 0 = false := by
    cases hp : (gG occ s (w.length - s.H - s.T)).prune 0 s.hdE 0
    · rfl
    · have := prune_adm hI hw (by rw [hdE_eq hG]; exact box_Pv hS hN hG (by omega)) (Or.inl rfl) hm0 hp
      have e : (gG occ s (w.length - s.H - s.T)).R = w.length - s.H - s.T := rfl
      omega
  have hent : (gEnt occ s).isEmpty = false := by
    have := ent_last hS hN hG (w.length - s.H - s.T)
    cases h : gEnt occ s with
    | nil => rw [h] at this; exact absurd this List.not_mem_nil
    | cons _ _ => rfl
  have hcand : (gCand occ s (w.length - s.H - s.T)).any List.isEmpty = false := by
    rw [List.any_eq_false]
    intro o ho
    have := cand_ne hS hN hG o ho
    cases o with
    | nil => exact absurd rfl this
    | cons _ _ => simp
  have hl8 : ∀ m, s.backL.getD m 7 < 8 := by
    intro m
    rw [backL_eq hG, getD_eq, gm]
    split
    · simp only [Option.getD_some]; have := dir_lt h6 ((s.H + w.length - 1 - m) % w.length); omega
    · simp
  have hl1 : s.backL.headD 7 < 8 := by rw [headD_eq, ← getD_eq]; exact hl8 0
  rw [gwOk_eq, hent, hcand, Bool.or_false, if_neg (by simp), hh, if_neg (by simp)]
  dsimp only
  have hM0 : MemoOK occ (gG occ s (w.length - s.H - s.T)) (gK occ s (w.length - s.H - s.T)) {} := by
    intro q mask l1 l2 k0 _ _ _ _ h
    rw [Std.HashMap.getElem?_empty] at h; exact absurd h (by simp)
  obtain ⟨_, r2⟩ := gwDfs_sound hI lim (w.length - s.H - s.T) s.hdE 0 (s.backL.headD 7) (s.backL.getD 1 7) 0
    {} 0 hM0 (by show 0 + _ = w.length - s.H - s.T; omega) hm0 hl1 (hl8 1)
  cases hr : (gwDfs occ (gG occ s (w.length - s.H - s.T)) lim (w.length - s.H - s.T) s.hdE 0
      (s.backL.headD 7) (s.backL.getD 1 7) 0 {} 0).1
  · have := r2 hr _ hw; omega
  · rfl

end

/-- the premise of `search_complete` holds for every `Survive` word of at most `maxN` letters -/
theorem gwSound {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%) (lim : Nat) : GwSound lim w :=
  fun _ _ hG => gwOk_true hS hN hG lim

end L42.SP
