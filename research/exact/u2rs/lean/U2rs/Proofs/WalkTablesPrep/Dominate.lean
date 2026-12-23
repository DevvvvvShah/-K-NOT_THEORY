import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkTablesPrep.Common
import U2rs.Proofs.WalkTablesPrep.Collect

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkTablesPrep

/-! ## 3. Goal 2: `gw_dominated`, `keep_shift`, `gw_insert_keep`
(`gw_dominate` itself: `Select.gw_dominate_total`) -/

theorem gw_dominated_spec (s : Srch) (j k : Std.Usize) (hj : j.val < k.val) (hk : k.val ≤ 224)
    {dom : Bool} (hok : u2rs.gw3.Search.gw_dominated s j k = ok dom) :
    dom = true ↔ ∃ i < k.val, i ≠ j.val ∧
      (s.gw.msk.val[i]! &&& ~~~ s.gw.msk.val[j]!) = 0#u64 ∧
      (s.gw.msk.val[i]! ≠ s.gw.msk.val[j]! ∨ i < j.val) := by
  have hjj : s.gw.msk.val[j]! = s.gw.msk.val[j.val]! := by simp only [getElem!_def]; rfl
  simp only [hjj]
  unfold u2rs.gw3.Search.gw_dominated at hok
  obtain ⟨b, hb, hloop⟩ := bind_eq_ok hok
  have hb_eq : b = s.gw.msk.val[j.val]! := by
    have hs : Array.index_usize s.gw.msk j ⦃ r => r = s.gw.msk.val[j.val]'(by simp; omega) ⦄ := by step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
    rw [ok_of_spec hs hb, ← gb _ _ (by simp; omega)]
  subst hb_eq
  unfold u2rs.gw3.Search.gw_dominated_loop at hloop
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_dominated_loop.body s.gw.msk j k s.gw.msk.val[j.val]! p.1 p.2)
    (fun p => k.val - p.2.val)
    (fun p => p.2.val ≤ k.val ∧ (p.1 = true ↔ ∃ i < p.2.val, i ≠ j.val ∧
      (s.gw.msk.val[i]! &&& ~~~ s.gw.msk.val[j.val]!) = 0#u64 ∧
      (s.gw.msk.val[i]! ≠ s.gw.msk.val[j.val]! ∨ i < j.val)))
    (fun r => r = true ↔ ∃ i < k.val, i ≠ j.val ∧
      (s.gw.msk.val[i]! &&& ~~~ s.gw.msk.val[j.val]!) = 0#u64 ∧
      (s.gw.msk.val[i]! ≠ s.gw.msk.val[j.val]! ∨ i < j.val))
    ?_ (false, 0#usize) dom ⟨by simp, by simp⟩ hloop
  rintro ⟨d1, i⟩ cf ⟨hle, hinv⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.gw_dominated_loop.body at hbody
  by_cases hilt : i < k
  · simp only [hilt, ite_true] at hbody
    have hilt' : i.val < k.val := by scalar_tac
    cases d1 with
    | true =>
      simp only [ite_true, ok.injEq] at hbody; subst hbody
      constructor
      · intro _; obtain ⟨idx, h1, h2, h3, h4⟩ := hinv.mp rfl; exact ⟨idx, by omega, h2, h3, h4⟩
      · intro _; rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hbody
      obtain ⟨d2, hd2, hbody⟩ := bind_eq_ok hbody
      obtain ⟨i2, hi2, hbody⟩ := bind_eq_ok hbody
      first | (simp only [ok.injEq] at hbody; subst hbody) | (have h' := ok.injEq.mp hbody; subst h')
      have hi2v : i2.val = i.val + 1 := by
        have hs : i + 1#usize ⦃ r => r.val = i.val + 1 ⦄ := by step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
        exact (ok_of_spec hs hi2 :)
      have hno_prev : ∀ idx < i.val, ¬ (idx ≠ j.val ∧
          (s.gw.msk.val[idx]! &&& ~~~ s.gw.msk.val[j.val]!) = 0#u64 ∧
          (s.gw.msk.val[idx]! ≠ s.gw.msk.val[j.val]! ∨ idx < j.val)) := by
        intro idx hidx hcond
        have := hinv.mpr ⟨idx, hidx, hcond⟩
        cases this
      have hd2_iff : d2 = true ↔ (i.val ≠ j.val ∧
          (s.gw.msk.val[i.val]! &&& ~~~ s.gw.msk.val[j.val]!) = 0#u64 ∧
          (s.gw.msk.val[i.val]! ≠ s.gw.msk.val[j.val]! ∨ i.val < j.val)) := by
        by_cases hne : i != j
        · simp only [hne, ite_true] at hd2
          have hne' : i.val ≠ j.val := by
            have := bne_iff_ne.mp hne; intro hv; exact this (UScalar.eq_of_val_eq hv)
          obtain ⟨a1, ha1, hd2⟩ := bind_eq_ok hd2
          simp only [lift, bind_ok] at hd2
          have ha1_eq : a1 = s.gw.msk.val[i.val]! := by
            have hs : Array.index_usize s.gw.msk i ⦃ r => r = s.gw.msk.val[i.val]'(by simp; omega) ⦄ := by step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
            rw [ok_of_spec hs ha1, ← gb _ _ (by simp; omega)]
          subst ha1_eq
          by_cases hsub : (s.gw.msk.val[i.val]! &&& ~~~ s.gw.msk.val[j.val]!) = 0#u64
          · simp only [hsub, ite_true] at hd2
            by_cases hneq : s.gw.msk.val[i.val]! != s.gw.msk.val[j.val]!
            · simp only [hneq, ite_true, ok.injEq] at hd2; subst hd2
              exact ⟨fun _ => ⟨hne', hsub, Or.inl (bne_iff_ne.mp hneq)⟩, fun _ => rfl⟩
            · simp only [hneq, Bool.false_eq_true, ite_false] at hd2
              have heq_m : s.gw.msk.val[i.val]! = s.gw.msk.val[j.val]! := by
                by_contra hc; exact hneq (bne_iff_ne.mpr hc)
              by_cases hij : i < j
              · simp only [hij, ite_true, Bool.false_eq_true, ite_false, ok.injEq] at hd2; subst hd2
                have hij' : i.val < j.val := by scalar_tac
                exact ⟨fun _ => ⟨hne', hsub, Or.inr hij'⟩, fun _ => rfl⟩
              · simp only [hij, ite_true, Bool.false_eq_true, ite_false, ok.injEq] at hd2; subst hd2
                have hij' : ¬ (i.val < j.val) := by scalar_tac
                exact ⟨fun h => (by cases h), fun ⟨_, _, h⟩ => by rcases h with h | h; exact absurd heq_m h; exact absurd h hij'⟩
          · simp only [hsub, Bool.false_eq_true, ite_false, ok.injEq] at hd2; subst hd2
            exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => absurd h hsub⟩
        · simp only [hne, Bool.false_eq_true, ite_false, ok.injEq] at hd2; subst hd2
          have heq' : i.val = j.val := by
            have : i = j := by by_contra hc; exact hne (bne_iff_ne.mpr hc)
            rw [this]
          exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => absurd heq' h⟩
      try dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hd2_iff]
      constructor
      · intro h; exact ⟨i.val, by omega, h⟩
      · rintro ⟨idx, hidx, hcond⟩
        by_cases hidx_eq : idx = i.val
        · subst hidx_eq; exact hcond
        · exact absurd hcond (hno_prev idx (by omega))
  · simp only [hilt, Bool.false_eq_true, ite_false, ok.injEq] at hbody; subst hbody
    have hieq : i.val = k.val := by scalar_tac
    rw [← hieq]; exact hinv

/-- `keep_shift` preserves membership in any predicate `P` over `keep[0..hi)`. -/
theorem keep_shift_spec (P : Std.U64 → Prop) (hi : Nat) (hhi : hi ≤ 224) :
    ∀ n (s : Srch) (b : Std.I32) (x : Std.U64) (y : Std.I32) {s' : Srch},
      (b.val + 1).toNat ≤ n → -1 ≤ b.val → b.val + 1 < hi → P x →
      (∀ t < hi, t ≠ (b.val + 1).toNat → P (s.gw.keep.val[t]!)) →
      u2rs.gw3.Search.keep_shift s b x y = ok s' →
      GwPrepFrame s s' ∧
      s'.gw = { s.gw with keep := s'.gw.keep, ksz := s'.gw.ksz } ∧
      (∀ t < hi, P (s'.gw.keep.val[t]!)) ∧
      (∀ t, hi ≤ t → s'.gw.keep.val[t]! = s.gw.keep.val[t]!) := by
  intro n
  induction n with
  | zero =>
    intro s b x y s' hn hlo hlt hx hinv hok
    have hbm1 : b.val = -1 := by omega
    rw [u2rs.gw3.Search.keep_shift] at hok
    have hneg : ¬ (b >= 0#i32) := by scalar_tac
    simp only [hneg, ite_false] at hok
    obtain ⟨i, hi_eq, hok⟩ := bind_eq_ok hok
    simp only [lift, bind_ok] at hok
    obtain ⟨a, ha, hok⟩ := bind_eq_ok hok
    obtain ⟨a1, ha1, hok⟩ := bind_eq_ok hok
    first | (simp only [ok.injEq] at hok; subst hok) | (have h' := ok.injEq.mp hok; subst h')
    have hiv : i.val = 0 := by
      have hs : b + 1#i32 ⦃ r => r.val = b.val + 1 ⦄ := by step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
      have := ok_of_spec hs hi_eq; omega
    have hi1v : (IScalar.hcast UScalarTy.Usize i).val = 0 := by
      rw [i32_hcast_usize_val i (by omega), hiv]; rfl
    have ha_eq : a = s.gw.keep.set (IScalar.hcast UScalarTy.Usize i) x := by
      have hs : Array.update s.gw.keep (IScalar.hcast UScalarTy.Usize i) x
          ⦃ r => r = s.gw.keep.set (IScalar.hcast UScalarTy.Usize i) x ⦄ := by
        step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
      exact (ok_of_spec hs ha :)
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
    · intro t ht
      dsimp only; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hi1v]; simp; try omega), hi1v]
      by_cases ht0 : t = 0
      · rw [if_pos ht0]; exact hx
      · rw [if_neg ht0]; exact hinv t ht (by omega)
    · intro t ht
      dsimp only; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hi1v]; simp; try omega), hi1v, if_neg (by omega)]
  | succ n ih =>
    intro s b x y s' hn hlo hlt hx hinv hok
    rw [u2rs.gw3.Search.keep_shift] at hok
    by_cases hge : b >= 0#i32
    · simp only [hge, ite_true, lift, bind_ok] at hok
      have hb0 : 0 ≤ b.val := by scalar_tac
      have hbv : (IScalar.hcast UScalarTy.Usize b).val = b.val.toNat := i32_hcast_usize_val b hb0
      obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
      by_cases hgt : i1 > y
      · simp only [hgt, ite_true, lift, bind_ok] at hok
        obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
        obtain ⟨i5, hi5, hok⟩ := bind_eq_ok hok
        obtain ⟨a, ha, hok⟩ := bind_eq_ok hok
        obtain ⟨i7, hi7, hok⟩ := bind_eq_ok hok
        obtain ⟨i9, hi9, hok⟩ := bind_eq_ok hok
        obtain ⟨a1, ha1, hok⟩ := bind_eq_ok hok
        obtain ⟨i10, hi10, hok⟩ := bind_eq_ok hok
        have hbn : (IScalar.hcast UScalarTy.Usize b).val < 224 := by rw [hbv]; omega
        have hi3_eq : i3 = s.gw.keep.val[b.val.toNat]! := by
          have hs : Array.index_usize s.gw.keep (IScalar.hcast UScalarTy.Usize b)
              ⦃ r => r = s.gw.keep.val[(IScalar.hcast UScalarTy.Usize b).val]'(by rw [Std.Array.length_eq]; exact hbn) ⦄ := by
            step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
          rw [ok_of_spec hs hi3, ← gb _ _ (by rw [hbv]; simp; omega), hbv]
        have hi5v : i5.val = b.val.toNat + 1 := by
          have hs : (IScalar.hcast UScalarTy.Usize b) + 1#usize
              ⦃ r => r.val = (IScalar.hcast UScalarTy.Usize b).val + 1 ⦄ := by
            step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
          rw [ok_of_spec hs hi5, hbv]
        have hi10v : i10.val = b.val - 1 := by
          have hs : b - 1#i32 ⦃ r => r.val = b.val - 1 ⦄ := by step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
          exact (ok_of_spec hs hi10 :)
        have ha_eq : a = s.gw.keep.set i5 i3 := by
          have hs : Array.update s.gw.keep i5 i3 ⦃ r => r = s.gw.keep.set i5 i3 ⦄ := by
            step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
          exact (ok_of_spec hs ha :)
        have ha_get : ∀ t, a.val[t]! = if t = b.val.toNat + 1 then s.gw.keep.val[b.val.toNat]! else s.gw.keep.val[t]! := by
          intro t; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), hi5v, hi3_eq]
        have hinv_next : ∀ t < hi, t ≠ (i10.val + 1).toNat → P (a.val[t]!) := by
          intro t ht hne
          rw [ha_get]
          by_cases htb : t = b.val.toNat + 1
          · rw [if_pos htb]; exact hinv b.val.toNat (by omega) (by omega)
          · rw [if_neg htb]; exact hinv t ht (by omega)
        obtain ⟨hF1, hgw1, hP1, hhi1⟩ := ih { s with gw := { s.gw with keep := a, ksz := a1 } }
          i10 x y (by omega) (by omega) (by omega) hx hinv_next hok
        have hF0 : GwPrepFrame s { s with gw := { s.gw with keep := a, ksz := a1 } } :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨hF0.trans hF1, by rw [hgw1], hP1, fun t ht => ?_⟩
        rw [hhi1 t ht]; dsimp only; rw [ha_get, if_neg (by omega)]
      · simp only [hgt, ite_false] at hok
        obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok
        try simp only [lift, bind_ok] at hok
        obtain ⟨a, ha, hok⟩ := bind_eq_ok hok
        obtain ⟨a1, ha1, hok⟩ := bind_eq_ok hok
        first | (simp only [ok.injEq] at hok; subst hok) | (have h' := ok.injEq.mp hok; subst h')
        have hi2v : i2.val = b.val + 1 := by
          have hs : b + 1#i32 ⦃ r => r.val = b.val + 1 ⦄ := by step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
          exact (ok_of_spec hs hi2 :)
        have hi3v : (IScalar.hcast UScalarTy.Usize i2).val = (b.val + 1).toNat := by
          rw [i32_hcast_usize_val i2 (by omega), hi2v]
        have ha_eq : a = s.gw.keep.set (IScalar.hcast UScalarTy.Usize i2) x := by
          have hs : Array.update s.gw.keep (IScalar.hcast UScalarTy.Usize i2) x
              ⦃ r => r = s.gw.keep.set (IScalar.hcast UScalarTy.Usize i2) x ⦄ := by
            step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
          exact (ok_of_spec hs ha :)
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
        · intro t ht
          dsimp only; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hi3v]; simp; try omega), hi3v]
          by_cases hte : t = (b.val + 1).toNat
          · rw [if_pos hte]; exact hx
          · rw [if_neg hte]; exact hinv t ht hte
        · intro t ht
          dsimp only; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hi3v]; simp; try omega), hi3v,
            if_neg (by omega)]
    · simp only [hge, ite_false] at hok
      have hbm1 : b.val = -1 := by scalar_tac
      obtain ⟨i, hi_eq, hok⟩ := bind_eq_ok hok
      simp only [lift, bind_ok] at hok
      obtain ⟨a, ha, hok⟩ := bind_eq_ok hok
      obtain ⟨a1, ha1, hok⟩ := bind_eq_ok hok
      first | (simp only [ok.injEq] at hok; subst hok) | (have h' := ok.injEq.mp hok; subst h')
      have hiv : i.val = 0 := by
        have hs : b + 1#i32 ⦃ r => r.val = b.val + 1 ⦄ := by step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
        have := ok_of_spec hs hi_eq; omega
      have hi1v : (IScalar.hcast UScalarTy.Usize i).val = 0 := by
        rw [i32_hcast_usize_val i (by omega), hiv]; rfl
      have ha_eq : a = s.gw.keep.set (IScalar.hcast UScalarTy.Usize i) x := by
        have hs : Array.update s.gw.keep (IScalar.hcast UScalarTy.Usize i) x
            ⦃ r => r = s.gw.keep.set (IScalar.hcast UScalarTy.Usize i) x ⦄ := by
          step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
        exact (ok_of_spec hs ha :)
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
      · intro t ht
        dsimp only; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hi1v]; simp; try omega), hi1v]
        by_cases ht0 : t = 0
        · rw [if_pos ht0]; exact hx
        · rw [if_neg ht0]; exact hinv t ht (by omega)
      · intro t ht
        dsimp only; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hi1v]; simp; try omega), hi1v, if_neg (by omega)]

theorem gw_insert_keep_spec (P : Std.U64 → Prop) (s : Srch) (a kk : Std.Usize)
    (ha : a.val < kk.val) (hkk : kk.val ≤ 224)
    (hinv : ∀ t < kk.val, P (s.gw.keep.val[t]!))
    {s' : Srch} (hok : u2rs.gw3.Search.gw_insert_keep s a = ok s') :
    GwPrepFrame s s' ∧
    s'.gw = { s.gw with keep := s'.gw.keep, ksz := s'.gw.ksz } ∧
    (∀ t < kk.val, P (s'.gw.keep.val[t]!)) := by
  unfold u2rs.gw3.Search.gw_insert_keep at hok
  obtain ⟨x, hx, hok⟩ := bind_eq_ok hok
  obtain ⟨y, hy, hok⟩ := bind_eq_ok hok
  simp only [lift, bind_ok] at hok
  obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
  have hx_eq : x = s.gw.keep.val[a.val]! := by
    have hs : Array.index_usize s.gw.keep a ⦃ r => r = s.gw.keep.val[a.val]'(by simp; omega) ⦄ := by step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
    rw [ok_of_spec hs hx, ← gb _ _ (by simp; omega)]
  have hiv : (UScalar.hcast IScalarTy.I32 a).val = (a.val : Int) := usize_hcast_i32_val a (by omega)
  have hi1v : i1.val = (a.val : Int) - 1 := by
    have hs : (UScalar.hcast IScalarTy.I32 a) - 1#i32
        ⦃ r => r.val = (UScalar.hcast IScalarTy.I32 a).val - 1 ⦄ := by
      step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
    rw [ok_of_spec hs hi1, hiv]
  obtain ⟨hF, hgw, hP, _⟩ := keep_shift_spec P kk.val hkk (i1.val + 1).toNat s i1 x y
    (le_refl _) (by omega) (by omega) (by rw [hx_eq]; exact hinv a.val ha)
    (fun t ht _ => hinv t ht) hok
  exact ⟨hF, hgw, hP⟩

end U2rs.WalkTablesPrep
