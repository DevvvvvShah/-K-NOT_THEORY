import L42.SP.Step

namespace L42.SP
open Lean42.Spec L42

theorem headStep_some {occ : Array Bool} {N : Nat} {s s' : St} {d R : Nat} {pln ap fc : Bool}
    (h : headStep occ N s d R pln ap fc = some s') : occAt occ (mv s.hdE d) = false ∧ s'.hdE = mv s.hdE d := by
  unfold headStep at h
  by_cases hc : headCheap occ N s d R = true
  · have hf : occAt occ (mv s.hdE d) = false := by
      unfold headCheap at hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact hc.1.1.1.2
    refine ⟨hf, ?_⟩
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hfc : (fc && faceFail (mv s.hdE d) s.hp) = true
    · rw [if_pos hfc] at h; exact absurd h (by simp)
    rw [if_neg hfc] at h
    split at h
    · exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · split at h
          · simp only [Option.some.injEq] at h; subst h; rfl
          · exact absurd h (by simp)
  · simp [hc] at h

theorem tailStep_some {occ : Array Bool} {N : Nat} {s s' : St} {e R : Nat} {pln ap fc : Bool}
    (h : tailStep occ N s e R pln ap fc = some s') : occAt occ (back s.tlE e) = false ∧ s'.tlE = back s.tlE e := by
  unfold tailStep at h
  by_cases hc : tailCheap occ N s e R = true
  · have hf : occAt occ (back s.tlE e) = false := by
      unfold tailCheap at hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact hc.1.1.1.2
    refine ⟨hf, ?_⟩
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hfc : (fc && faceFail (back s.tlE e) s.tp) = true
    · rw [if_pos hfc] at h; exact absurd h (by simp)
    rw [if_neg hfc] at h
    split at h
    · exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · split at h
          · simp only [Option.some.injEq] at h; subst h; rfl
          · exact absurd h (by simp)
  · simp [hc] at h

/-! ## Outputs only grow, and the occupancy array is restored -/

/-- every word in the output of a is in the output of b -/
def OutSub (a b : Acc) : Prop := ∀ x ∈ a.out, x ∈ b.out

theorem OutSub.refl (a : Acc) : OutSub a a := fun _ h => h
theorem OutSub.trans {a b c : Acc} (h1 : OutSub a b) (h2 : OutSub b c) : OutSub a c :=
  fun x h => h2 x (h1 x h)

theorem closeLeaf_mono (occ : Array Bool) (s : St) (acc : Acc) : OutSub acc (closeLeaf occ s acc) := by
  unfold closeLeaf
  dsimp only
  split
  · exact OutSub.refl _
  · split
    · intro x hx; exact List.mem_cons_of_mem _ hx
    · exact OutSub.refl _

theorem foldl_keep (F : Array Bool × Acc → Nat → Array Bool × Acc) (occ : Array Bool)
    (hF : ∀ sa d, sa.1 = occ → (F sa d).1 = occ ∧ OutSub sa.2 (F sa d).2) :
    ∀ (L : List Nat) (sa : Array Bool × Acc), sa.1 = occ →
      (L.foldl F sa).1 = occ ∧ OutSub sa.2 (L.foldl F sa).2
  | [], sa, h => ⟨h, OutSub.refl _⟩
  | d :: ds, sa, h => by
    obtain ⟨h1, h2⟩ := hF sa d h
    obtain ⟨h3, h4⟩ := foldl_keep F occ hF ds (F sa d) h1
    exact ⟨h3, h2.trans h4⟩

theorem foldl_hit (F : Array Bool × Acc → Nat → Array Bool × Acc) (occ : Array Bool)
    (hF : ∀ sa d, sa.1 = occ → (F sa d).1 = occ ∧ OutSub sa.2 (F sa d).2) (w : List Nat) (d0 : Nat)
    (hd0 : ∀ sa, sa.1 = occ → w ∈ (F sa d0).2.out) :
    ∀ (L : List Nat) (sa : Array Bool × Acc), d0 ∈ L → sa.1 = occ → w ∈ (L.foldl F sa).2.out
  | [], _, h, _ => absurd h List.not_mem_nil
  | d :: ds, sa, h, hs => by
    rw [List.foldl_cons]
    by_cases hd : d = d0
    · subst hd
      exact (foldl_keep F occ hF ds (F sa d) (hF sa d hs).1).2 w (hd0 sa hs)
    · have : d0 ∈ ds := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hd
        · exact h
      exact foldl_hit F occ hF w d0 hd0 ds (F sa d) this (hF sa d hs).1

theorem dfs_keep (cfg : Cfg) : ∀ (fuel : Nat) (occ : Array Bool) (s : St) (acc : Acc),
    (dfs cfg fuel occ s acc).1 = occ ∧ OutSub acc (dfs cfg fuel occ s acc).2
  | 0, occ, s, acc => by rw [dfs]; exact ⟨rfl, OutSub.refl _⟩
  | fuel + 1, occ, s, acc => by
    rw [dfs]
    by_cases h0 : fuel = 0
    · subst h0; exact ⟨rfl, closeLeaf_mono _ _ _⟩
    rw [if_neg (by simpa using h0)]
    dsimp only
    split
    · exact ⟨rfl, OutSub.refl _⟩
    apply foldl_keep _ occ _ _ _ rfl
    intro sa d hsa
    try dsimp only
    split
    · exact ⟨hsa, OutSub.refl _⟩
    rename_i s' hstep
    -- the new vertex was free
    have hfree : occAt sa.1 (if (chooseSide occ cfg.N s (fuel + 1) == 0) = true then s'.hdE else s'.tlE)
        = false := by
      split at hstep
      · rw [if_pos (by assumption)]
        obtain ⟨h1, h2⟩ := headStep_some hstep; rw [h2]; exact h1
      · rw [if_neg (by assumption)]
        obtain ⟨h1, h2⟩ := tailStep_some hstep; rw [h2]; exact h1
    generalize (if (chooseSide occ cfg.N s (fuel + 1) == 0) = true then s'.hdE else s'.tlE) = nx at hfree ⊢
    repeat' split
    all_goals first
      | exact ⟨hsa, fun x hx => hx⟩
      | exact ⟨by dsimp only; rw [set_restore hfree, hsa], fun x hx => hx⟩
      | (obtain ⟨k1, k2⟩ := dfs_keep cfg fuel (sa.1.set! nx true) s' _
         exact ⟨by dsimp only; rw [k1, set_restore hfree, hsa], fun x hx => k2 x hx⟩)

/-! ## Small lemmas -/

theorem find?_unique {p : Nat → Bool} {a : Nat} : ∀ (L : List Nat), (∀ x ∈ L, p x = true ↔ x = a) →
    a ∈ L → L.find? p = some a
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, hp, h => by
    rw [List.find?_cons]
    by_cases hx : p x = true
    · rw [hx]; simp only; rw [(hp x List.mem_cons_self).1 hx]
    · have hx' : p x = false := by simpa using hx
      rw [hx']; simp only
      apply find?_unique xs (fun y hy => hp y (List.mem_cons_of_mem _ hy))
      rcases List.mem_cons.1 h with h | h
      · exact absurd ((hp x List.mem_cons_self).2 h.symm) hx
      · exact h

theorem unit_inj {v : V3} {c d : Nat} (hc : c < 6) (hd : d < 6) (h : v + unit c = v + unit d) : c = d := by
  have hx := congrArg V3.x h
  have hy := congrArg V3.y h
  have hz := congrArg V3.z h
  simp only [V3.add_x, V3.add_y, V3.add_z] at hx hy hz
  rcases six_cases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases six_cases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | (simp [unit] at hx hy hz <;> omega)

theorem getElem?_word (w : List Nat) (m : Nat) : w[m]? = if m < w.length then some (dir w m) else none := by
  by_cases h : m < w.length
  · rw [if_pos h, List.getElem?_eq_getElem h]
    unfold dir; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  · rw [if_neg h, List.getElem?_eq_none (by omega)]

/-- the part key of w's node with H head and T tail letters -/
def keyW (w : List Nat) (H T : Nat) : Nat := key ⟨H, T, [], hdW w H, [], tdW w T, ⟨0, 0, 0⟩, [], 0⟩

theorem key_good {w : List Nat} {occ : Array Bool} {s : St} (hG : Good w occ s) : key s = keyW w s.H s.T := by
  unfold keyW key; rw [hG.hd, hG.td]

/-- two nodes of w with the same H and T have the same occupancy array -/
theorem occ_eq {w : List Nat} {o1 o2 : Array Bool} {s1 s2 : St} (h1 : Good w o1 s1) (h2 : Good w o2 s2)
    (hH : s1.H = s2.H) (hT : s1.T = s2.T) : o1 = o2 := by
  apply Array.ext (by rw [h1.size, h2.size])
  intro i hi1 hi2
  have e : occAt o1 i = occAt o2 i := by
    apply Bool.eq_iff_iff.2
    rw [h1.occ i, h2.occ i, hH, hT]
  unfold occAt at e
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi1,
    Array.getElem?_eq_getElem hi2] at e
  simpa using e

/-- the side chosen at a node of w depends only on H and T (it does not read the pending obligations) -/
theorem side_eq {w : List Nat} {o1 o2 : Array Bool} {s1 s2 : St} (h1 : Good w o1 s1) (h2 : Good w o2 s2)
    (hH : s1.H = s2.H) (hT : s1.T = s2.T) (N R : Nat) : chooseSide o1 N s1 R = chooseSide o2 N s2 R := by
  rw [occ_eq h1 h2 hH hT]
  have hs : s1 = { s2 with pend := s1.pend, tau := s1.tau } := by
    have a1 := h1.hp; have a2 := h1.hd; have a3 := h1.tp; have a4 := h1.td; have a5 := h1.c
    have b1 := h2.hp; have b2 := h2.hd; have b3 := h2.tp; have b4 := h2.td; have b5 := h2.c
    cases s1; cases s2
    simp only at *
    subst a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 hH hT
    rfl
  rw [hs]; rfl

/-- the GW3 test accepts every node of w (proved in `GW`) -/
def GwSound (lim : Nat) (w : List Nat) : Prop :=
  ∀ occ s, Good w occ s → (gwOk occ s (w.length - s.H - s.T) lim).1 = true

section
variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
include hS hN

/-! ## The leaf -/

theorem closeLeaf_hit {occ : Array Bool} {s : St} (hG : Good w occ s) (hL : s.H + s.T + 1 = w.length)
    (acc : Acc) : w ∈ (closeLeaf occ s acc).out := by
  have h6 := hS.1.2.1
  have h4 := len4 hS hN
  have hcl : vtx w w.length = 0 := hS.1.2.2.1
  have hb : s.tlE = Pv w (s.H + 1) := by rw [tlE_eq hG, show w.length - s.T = s.H + 1 by omega]
  have hfind : [0, 1, 2, 3, 4, 5].find? (fun c => mv s.hdE c == s.tlE) = some (dir w s.H) := by
    rw [hdE_eq hG, hb]
    apply find?_unique
    · intro c hc
      have hc6 : c < 6 := by simp at hc; omega
      rw [beq_iff_eq]
      constructor
      · intro h
        rw [← mv_Pv hS hN (by omega)] at h
        unfold Pv at h
        have hv := vtx_inB hS hN (m := s.H) (by omega)
        rw [mv_pk hv hc6, mv_pk hv (dir_lt h6 _)] at h
        have hvb := vtx_VB hS hN (m := s.H) (by omega)
        exact unit_inj hc6 (dir_lt h6 _) (pk_inj (hvb.inB_add c) (hvb.inB_add _) h)
      · rintro rfl; exact mv_Pv hS hN (by omega)
    · have := dir_lt h6 s.H; simp; omega
  have hw : s.hd.reverse ++ dir w s.H :: s.td = w := by
    apply List.ext_getElem?; intro m
    rw [hG.hd, hG.td, gapp, List.length_reverse, length_hdW, grev, length_hdW, g_hdW, getElem?_word w m]
    by_cases h1 : m < s.H
    · rw [if_pos h1, if_pos h1, if_pos (by omega), if_pos (by omega)]
      congr 2; omega
    · rw [if_neg h1]
      by_cases h2 : m = s.H
      · subst h2; rw [Nat.sub_self, List.getElem?_cons_zero, if_pos (by omega)]
      · rw [show m - s.H = (m - s.H - 1) + 1 by omega, List.getElem?_cons_succ, g_tdW]
        by_cases h3 : m < w.length
        · rw [if_pos (by omega), if_pos h3]; congr 2; omega
        · rw [if_neg (by omega), if_neg h3]
  have hpos : ∀ i, i < w.length → (s.hp.reverse ++ s.tp.dropLast).toArray.getD i 0 = pk (vtx w i) := by
    intro i hi
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, hG.hp, hG.tp, gapp, List.length_reverse,
      length_hpW, grev, length_hpW, g_hpW, List.getElem?_dropLast, length_tpW, g_tpW]
    by_cases h1 : i < s.H + 1
    · rw [if_pos h1, if_pos (by omega), if_pos (by omega), Option.getD_some]
      unfold Pv; congr 2; omega
    · rw [if_neg h1, if_pos (by omega), if_pos (by omega), Option.getD_some]
      unfold Pv; congr 2; omega
  have hocc : ∀ v, InB v → (occAt occ (pk v) = true ↔ v ∈ vset w) := by
    intro v hv
    rw [hG.occ (pk v), mem_vset]
    constructor
    · rintro ⟨i, _, hi, he⟩
      have := pk_inj hv (vtx_inB hS hN hi) he
      by_cases hiN : i = w.length
      · exact ⟨0, by omega, by rw [vtx_zero, this, hiN, hcl]⟩
      · exact ⟨i, by omega, this.symm⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨m, by omega, by omega, rfl⟩
  unfold closeLeaf
  dsimp only
  rw [hfind]
  dsimp only
  rw [hw, if_pos (leafOk_true hS hN occ hocc _ hpos)]
  exact List.mem_cons_self

/-! ## The side -/

theorem chooseSide_ok {occ : Array Bool} {s : St} (hG : Good w occ s) (hR : s.H + s.T + 2 ≤ w.length) :
    chooseSide occ w.length s (w.length - s.H - s.T) = 0 ∨
      chooseSide occ w.length s (w.length - s.H - s.T) = 1 := by
  have h6 := hS.1.2.1
  have hmem : ∀ d, d < 6 → d ∈ [0, 1, 2, 3, 4, 5] := by intro d hd; simp; omega
  have c0 : 0 < [0, 1, 2, 3, 4, 5].countP (fun d => headCheap occ w.length s d (w.length - s.H - s.T)) :=
    List.countP_pos_iff.2 ⟨_, hmem _ (dir_lt h6 s.H), headCheap_ok hS hN hG hR⟩
  have c1 : 0 < [0, 1, 2, 3, 4, 5].countP (fun d => tailCheap occ w.length s d (w.length - s.H - s.T)) :=
    List.countP_pos_iff.2 ⟨_, hmem _ (dir_lt h6 _), tailCheap_ok hS hN hG hR⟩
  unfold chooseSide
  dsimp only
  by_cases ht : s.H + s.T < 4
  · rw [if_pos ht]; omega
  · rw [if_neg ht]
    have : (([0, 1, 2, 3, 4, 5].countP (fun d => headCheap occ w.length s d (w.length - s.H - s.T)) == 0) ||
        ([0, 1, 2, 3, 4, 5].countP (fun d => tailCheap occ w.length s d (w.length - s.H - s.T)) == 0)) =
        false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega
    rw [this]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> simp


/-! ## One level of the search -/

/-- at a node of w with at least two letters missing the search takes w's letter at the chosen end;
    if the child is not cut off by the part test and the search below the child outputs w, so does the
    search below the node -/
theorem dfs_step (hτ : TauOK w) (cfg : Cfg) (hNc : cfg.N = w.length) (hgw : GwSound cfg.gwLim w) (hpo : cfg.plane = true → PlaneOK w) (hnf : cfg.face = true → NoFace w)
    {f : Nat} {occ : Array Bool} {s : St} (hG : Good w occ s) (hf : f + 1 = w.length - s.H - s.T)
    (hf1 : 1 ≤ f)
    (hchild : ∀ occ' s', Good w occ' s' →
      s'.H = (if chooseSide occ cfg.N s (f + 1) = 0 then s.H + 1 else s.H) →
      s'.T = (if chooseSide occ cfg.N s (f + 1) = 0 then s.T else s.T + 1) →
      (s'.H + s'.T == cfg.split && key s' % cfg.M != cfg.r) = false ∧
      ∀ acc, w ∈ (dfs cfg f occ' s' acc).2.out) (acc : Acc) :
    w ∈ (dfs cfg (f + 1) occ s acc).2.out := by
  have hR : s.H + s.T + 2 ≤ w.length := by omega
  have hside := chooseSide_ok hS hN hG hR
  rw [← hf, ← hNc] at hside
  rw [dfs, if_neg (by simpa using (show f ≠ 0 by omega))]
  dsimp only
  generalize chooseSide occ cfg.N s (f + 1) = side at hside hchild ⊢
  rw [if_neg (by rcases hside with h | h <;> subst h <;> decide)]
  refine foldl_hit _ occ ?_ w (if side = 0 then dir w s.H else dir w (w.length - s.T - 1)) ?_ _ _ ?_ rfl
  · -- every letter restores the occupancy array and keeps the output
    intro sa d hsa
    try dsimp only
    split
    · exact ⟨hsa, OutSub.refl _⟩
    rename_i s' hstep
    have hfree : occAt sa.1 (if (side == 0) = true then s'.hdE else s'.tlE) = false := by
      split at hstep
      · rw [if_pos (by assumption)]
        obtain ⟨h1, h2⟩ := headStep_some hstep; rw [h2]; exact h1
      · rw [if_neg (by assumption)]
        obtain ⟨h1, h2⟩ := tailStep_some hstep; rw [h2]; exact h1
    generalize (if (side == 0) = true then s'.hdE else s'.tlE) = nx at hfree ⊢
    repeat' split
    all_goals first
      | exact ⟨hsa, fun x hx => hx⟩
      | exact ⟨by dsimp only; rw [set_restore hfree, hsa], fun x hx => hx⟩
      | (obtain ⟨k1, k2⟩ := dfs_keep cfg f (sa.1.set! nx true) s' _
         exact ⟨by dsimp only; rw [k1, set_restore hfree, hsa], fun x hx => k2 x hx⟩)
  · -- w's letter
    intro sa hsa
    rcases hside with rfl | rfl
    · obtain ⟨s', hst, hH, hT, hE, hG'⟩ := headStep_okA hS hN hG hR hτ cfg.plane cfg.aotp cfg.face hpo hnf
      rw [← hf, ← hNc] at hst
      obtain ⟨hskip, hdfs⟩ := hchild _ s' hG' (by simp [hH]) (by simp [hT])
      have hg : (gwOk (occ.set! (Pv w (s.H + 1)) true) s' f cfg.gwLim).1 = true := by
        have := hgw _ _ hG'; rwa [show w.length - s'.H - s'.T = f by omega] at this
      simp only [hsa, beq_self_eq_true, ↓reduceIte, hst, hE, hskip, Bool.false_eq_true, hg,
        Bool.not_true]
      split <;> exact hdfs _
    · obtain ⟨s', hst0, hH, hT, hE, hG'⟩ := tailStep_okA hS hN hG hR hτ cfg.plane cfg.aotp cfg.face hpo hnf
      have hst : tailStep occ cfg.N s (dir w (w.length - s.T - 1)) (f + 1) cfg.plane cfg.aotp cfg.face = some s' := by
        rw [hNc, hf]; exact hst0
      obtain ⟨hskip, hdfs⟩ := hchild _ s' hG' (by simp [hH]) (by simp [hT])
      have hg : (gwOk (occ.set! (Pv w (w.length - s.T - 1)) true) s' f cfg.gwLim).1 = true := by
        have := hgw _ _ hG'; rwa [show w.length - s'.H - s'.T = f by omega] at this
      have h10 : ((1 : Nat) == 0) = false := rfl
      simp only [hsa, Nat.one_ne_zero, h10, Bool.false_eq_true, ↓reduceIte, hst, hE, hskip, Bool.false_eq_true, hg,
        Bool.not_true]
      split <;> exact hdfs _
  · have h6 := hS.1.2.1
    have hmem : ∀ d, d < 6 → d ∈ [0, 1, 2, 3, 4, 5] := by intro d hd; simp; omega
    split
    · exact hmem _ (dir_lt h6 _)
    · exact hmem _ (dir_lt h6 _)


/-! ## Completeness along w's path -/

/-- below the depth of the part test every part outputs w -/
theorem dfs_deep (hτ : TauOK w) (cfg : Cfg) (hNc : cfg.N = w.length) (hgw : GwSound cfg.gwLim w) (hpo : cfg.plane = true → PlaneOK w) (hnf : cfg.face = true → NoFace w) :
    ∀ (f : Nat) (occ : Array Bool) (s : St), Good w occ s → f = w.length - s.H - s.T → 1 ≤ f →
      cfg.split ≤ s.H + s.T → ∀ acc, w ∈ (dfs cfg f occ s acc).2.out
  | 0, _, _, _, _, h1, _, _ => absurd h1 (by omega)
  | f + 1, occ, s, hG, hf, _, hsp, acc => by
    by_cases hf0 : f = 0
    · subst hf0
      rw [dfs]; simp only [beq_self_eq_true, ↓reduceIte]
      exact closeLeaf_hit hS hN hG (by have := hG.gap; omega) acc
    · apply dfs_step hS hN hτ cfg hNc hgw hpo hnf hG hf (by omega)
      intro occ' s' hG' hH hT
      have hsum : s'.H + s'.T = s.H + s.T + 1 := by
        by_cases hc : chooseSide occ cfg.N s (f + 1) = 0 <;> simp only [hc, ↓reduceIte] at hH hT <;> omega
      refine ⟨?_, fun acc => dfs_deep hτ cfg hNc hgw hpo hnf f occ' s' hG' (by omega) (by omega) (by omega) acc⟩
      have : (s'.H + s'.T == cfg.split) = false := by simp only [beq_eq_false_iff_ne]; omega
      rw [this, Bool.false_and]

/-- above the depth of the part test some part r0 < M outputs w; it depends only on H and T -/
theorem dfs_shallow (hτ : TauOK w) (cfg : Cfg) (hM : 0 < cfg.M) (hNc : cfg.N = w.length) (hgw : GwSound cfg.gwLim w) (hpo : cfg.plane = true → PlaneOK w) (hnf : cfg.face = true → NoFace w) :
    ∀ (f H T : Nat), f = w.length - H - T → 1 ≤ f → H + T < cfg.split →
      ∃ r0, r0 < cfg.M ∧ ∀ occ s, Good w occ s → s.H = H → s.T = T →
        ∀ acc, w ∈ (dfs { cfg with r := r0 } f occ s acc).2.out
  | 0, _, _, _, h1, _ => absurd h1 (by omega)
  | f + 1, H, T, hf, _, hsp => by
    by_cases hex : ¬ ∃ occ0 s0, Good w occ0 s0 ∧ s0.H = H ∧ s0.T = T
    · exact ⟨0, hM, fun occ s hG hH hT => absurd ⟨occ, s, hG, hH, hT⟩ hex⟩
    obtain ⟨occ0, s0, hG0, hH0, hT0⟩ := Classical.byContradiction hex
    by_cases hf0 : f = 0
    · subst hf0
      refine ⟨0, hM, fun occ s hG hH hT acc => ?_⟩
      rw [dfs]; simp only [beq_self_eq_true, ↓reduceIte]
      exact closeLeaf_hit hS hN hG (by have := hG.gap; omega) acc
    obtain ⟨cH, cT, hcH, hcT⟩ : ∃ cH cT,
        cH = (if chooseSide occ0 cfg.N s0 (f + 1) = 0 then H + 1 else H) ∧
        cT = (if chooseSide occ0 cfg.N s0 (f + 1) = 0 then T else T + 1) := ⟨_, _, rfl, rfl⟩
    have hsum : cH + cT = H + T + 1 := by
      by_cases hc : chooseSide occ0 cfg.N s0 (f + 1) = 0 <;> simp only [hc, ↓reduceIte] at hcH hcT <;> omega
    have hside : ∀ occ s, Good w occ s → s.H = H → s.T = T →
        chooseSide occ cfg.N s (f + 1) = chooseSide occ0 cfg.N s0 (f + 1) :=
      fun occ s hG hH hT => side_eq hG hG0 (by omega) (by omega) _ _
    -- the child of any node of w at (H, T) is at (cH, cT)
    have hc : ∀ (r0 : Nat) occ s, Good w occ s → s.H = H → s.T = T → ∀ (s' : St),
        s'.H = (if chooseSide occ ({ cfg with r := r0 } : Cfg).N s (f + 1) = 0 then s.H + 1 else s.H) →
        s'.T = (if chooseSide occ ({ cfg with r := r0 } : Cfg).N s (f + 1) = 0 then s.T else s.T + 1) →
        s'.H = cH ∧ s'.T = cT := by
      intro r0 occ s hG hH hT s' h1 h2
      change s'.H = (if chooseSide occ cfg.N s (f + 1) = 0 then s.H + 1 else s.H) at h1
      change s'.T = (if chooseSide occ cfg.N s (f + 1) = 0 then s.T else s.T + 1) at h2
      rw [hside occ s hG hH hT, hH, ← hcH] at h1
      rw [hside occ s hG hH hT, hT, ← hcT] at h2
      exact ⟨h1, h2⟩
    by_cases hd : H + T + 1 = cfg.split
    · refine ⟨keyW w cH cT % cfg.M, Nat.mod_lt _ hM, fun occ s hG hH hT acc => ?_⟩
      apply dfs_step hS hN hτ { cfg with r := keyW w cH cT % cfg.M } hNc hgw hpo hnf hG (by omega) (by omega)
      intro occ' s' hG' h1 h2
      obtain ⟨e1, e2⟩ := hc _ occ s hG hH hT s' h1 h2
      refine ⟨?_, fun acc => dfs_deep hS hN hτ { cfg with r := keyW w cH cT % cfg.M } hNc hgw hpo hnf f occ' s' hG'
        (by omega) (by omega)
        (by show cfg.split ≤ _; omega) acc⟩
      show (s'.H + s'.T == cfg.split && key s' % cfg.M != keyW w cH cT % cfg.M) = false
      rw [key_good hG', e1, e2]; simp
    · obtain ⟨r0, hr0, hall⟩ := dfs_shallow hτ cfg hM hNc hgw hpo hnf f cH cT (by omega) (by omega) (by omega)
      refine ⟨r0, hr0, fun occ s hG hH hT acc => ?_⟩
      apply dfs_step hS hN hτ { cfg with r := r0 } hNc hgw hpo hnf hG (by omega) (by omega)
      intro occ' s' hG' h1 h2
      obtain ⟨e1, e2⟩ := hc _ occ s hG hH hT s' h1 h2
      refine ⟨?_, hall occ' s' hG' e1 e2⟩
      have : (s'.H + s'.T == cfg.split) = false := by simp only [beq_eq_false_iff_ne]; omega
      show (s'.H + s'.T == cfg.split && _) = false
      rw [this, Bool.false_and]

/-- the root of the search is w's node with no letters -/
theorem good_root : Good w ((Array.replicate NS false).set! ORG true) ⟨0, 0, [ORG], [], [ORG], [], ⟨0, 0, 0⟩, [], 0⟩ := by
  have hcl : vtx w w.length = 0 := hS.1.2.2.1
  have h4 := len4 hS hN
  have hP0 : Pv w 0 = ORG := by unfold Pv; rw [vtx_zero, ORG_eq]
  have hPN : Pv w w.length = ORG := by unfold Pv; rw [hcl, ORG_eq]
  have hsz : ORG < (Array.replicate NS false).size := by rw [Array.size_replicate]; decide
  exact {
    gap := by show 0 + 0 < w.length; omega
    hp := by show [ORG] = hpW w 0; unfold hpW; simp [hP0]
    hd := by show [] = hdW w 0; simp [hdW]
    tp := by show [ORG] = tpW w 0; unfold tpW; simp [hPN]
    td := by show [] = tdW w 0; simp [tdW]
    c := by show (⟨0, 0, 0⟩ : Cnt) = cntOf (placed w 0 0); unfold placed cntOf; simp [countAxis]
    pend := by intro ob hob; exact absurd hob List.not_mem_nil
    size := by rw [size_set, Array.size_replicate]
    occ := by
      intro q
      show occAt _ q = true ↔ ∃ i, (i ≤ 0 ∨ w.length - 0 ≤ i) ∧ i ≤ w.length ∧ q = Pv w i
      rw [occAt_set hsz, occAt_replicate]
      constructor
      · intro h
        by_cases hq : q = ORG
        · exact ⟨0, by omega, by omega, by rw [hq, hP0]⟩
        · rw [if_neg hq] at h; exact absurd h (by simp)
      · rintro ⟨i, hi, hiN, he⟩
        have : q = ORG := by
          rcases hi with hi | hi
          · rw [he, show i = 0 by omega, hP0]
          · rw [he, show i = w.length by omega, hPN]
        rw [if_pos this] }

/-- **Completeness of the search.** If w has `Survive`, at most `maxN` letters and length N, and GW3 accepts
    every node of w, then w is in the output of one of the M parts of the search for length N. -/
theorem search_complete (hτ : TauOK w) (cfg : Cfg) (hM : 0 < cfg.M) (hNc : cfg.N = w.length) (hgw : GwSound cfg.gwLim w) (hpo : cfg.plane = true → PlaneOK w) (hnf : cfg.face = true → NoFace w) :
    ∃ r0, r0 < cfg.M ∧ w ∈ (searchPart { cfg with r := r0 }).out := by
  have h4 := len4 hS hN
  unfold searchPart
  by_cases hsp : cfg.split = 0
  · refine ⟨0, hM, ?_⟩
    exact dfs_deep hS hN hτ { cfg with r := 0 } hNc hgw hpo hnf _ _ _ (good_root hS hN)
      (by show cfg.N = w.length - 0 - 0; omega) (by show 1 ≤ cfg.N; omega) (by show cfg.split ≤ 0 + 0; omega) _
  · obtain ⟨r0, hr0, hall⟩ := dfs_shallow hS hN hτ cfg hM hNc hgw hpo hnf cfg.N 0 0 (by omega) (by omega) (by omega)
    exact ⟨r0, hr0, hall _ _ (good_root hS hN) rfl rfl _⟩

end

end L42.SP
