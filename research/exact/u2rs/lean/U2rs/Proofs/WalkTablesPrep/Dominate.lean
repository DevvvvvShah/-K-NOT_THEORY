import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkTablesPrep.Common
import U2rs.Proofs.WalkTablesPrep.Collect

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkTablesPrep

/-! ## 3. Goal 2: `gw_dominated`, `keep_shift`, `gw_insert_keep`, `gw_dominate` -/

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

/-- Goal 2 (`gw_dominate_spec`): `gw_dominate` keeps at most `GWKU = 6` masks (`kk ≤ min k 6`),
every kept mask `keep[t]` (`t < kk`) equals some input mask `msk[j]` (`j < k`), and preserves
`GwPrepFrame` (and hence `CinfClean`). -/
theorem gw_dominate_spec (s : Srch) (k : Std.Usize) (hk : k.val ≤ 224)
    (hgwk : s.c.gwk = u2rs.cfg.GWKU) (hsel : s.c.gwsel = 0#i32)   -- the default walk selection
    {kk : Std.Usize} {s' : Srch}
    (hok : u2rs.gw3.Search.gw_dominate s k = ok (kk, s')) :
    kk.val ≤ k.val ∧ kk.val ≤ 6 ∧
    GwPrepFrame s s' ∧
    s'.gw = { s.gw with keep := s'.gw.keep, ksz := s'.gw.ksz } ∧
    (∀ t < kk.val, ∃ j < k.val, s'.gw.keep.val[t]! = s.gw.msk.val[j]!) := by
  let P : Std.U64 → Prop := fun m => ∃ j < k.val, m = s.gw.msk.val[j]!
  unfold u2rs.gw3.Search.gw_dominate at hok
  obtain ⟨⟨s1, kk0⟩, hloop0, hok⟩ := bind_eq_ok hok
  have h0 : kk0.val ≤ k.val ∧ GwPrepFrame s s1 ∧
      s1.gw = { s.gw with keep := s1.gw.keep, ksz := s1.gw.ksz } ∧
      (∀ t < kk0.val, P (s1.gw.keep.val[t]!)) := by
    unfold u2rs.gw3.Search.gw_dominate_loop0 at hloop0
    refine loop_ok_decr_nat
      (fun p => u2rs.gw3.Search.gw_dominate_loop0.body k p.1 p.2.1 p.2.2)
      (fun p => k.val - p.2.2.val)
      (fun p => p.2.2.val ≤ k.val ∧ p.2.1.val ≤ p.2.2.val ∧
        GwPrepFrame s p.1 ∧ p.1.gw = { s.gw with keep := p.1.gw.keep, ksz := p.1.gw.ksz } ∧
        (∀ t < p.2.1.val, P (p.1.gw.keep.val[t]!)))
      (fun r => r.2.val ≤ k.val ∧ GwPrepFrame s r.1 ∧
        r.1.gw = { s.gw with keep := r.1.gw.keep, ksz := r.1.gw.ksz } ∧
        (∀ t < r.2.val, P (r.1.gw.keep.val[t]!)))
      ?_ (s, 0#usize, 0#usize) (s1, kk0) ⟨by simp, by simp, GwPrepFrame.refl s, rfl, fun _ h => by simp at h⟩ hloop0
    rintro ⟨sc, kkc, j⟩ cf ⟨hjle, hkkle, hF, hgw, hinv⟩ hbody
    try dsimp only at *
    unfold u2rs.gw3.Search.gw_dominate_loop0.body at hbody
    by_cases hjlt : j < k
    · simp only [hjlt, ite_true] at hbody
      have hjlt' : j.val < k.val := hjlt
      obtain ⟨b, hb, hbody⟩ := bind_eq_ok hbody
      obtain ⟨b1, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨⟨a, a1, kk1⟩, hbr, hbody⟩ := bind_eq_ok hbody
      obtain ⟨j1, hj1, hbody⟩ := bind_eq_ok hbody
      first | (simp only [ok.injEq] at hbody; subst hbody) | (have h' := ok.injEq.mp hbody; subst h')
      have hb_eq : b = s.gw.msk.val[j.val]! := by
        have hs : Array.index_usize sc.gw.msk j ⦃ r => r = sc.gw.msk.val[j.val]'(by simp; omega) ⦄ := by step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
        rw [ok_of_spec hs hb, ← gb _ _ (by simp; omega), hgw]
      have hj1v : j1.val = j.val + 1 := by
        have hs : j + 1#usize ⦃ r => r.val = j.val + 1 ⦄ := by step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
        exact (ok_of_spec hs hj1 :)
      have hF' : GwPrepFrame s { sc with gw := { sc.gw with keep := a, ksz := a1 } } :=
        hF.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hgw' : ({ sc with gw := { sc.gw with keep := a, ksz := a1 } } : Srch).gw =
          { s.gw with keep := a, ksz := a1 } := by dsimp only; rw [hgw]
      cases b1 with
      | true =>
        simp only [ite_true, ok.injEq] at hbr
        simp only [Prod.mk.injEq] at hbr
        obtain ⟨h1b, h2b, h3b⟩ := hbr
        subst a a1 kk1
        try dsimp only
        exact ⟨⟨by omega, by omega, hF', hgw', hinv⟩, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hbr
        obtain ⟨a2, ha2, hbr⟩ := bind_eq_ok hbr
        obtain ⟨_, _, hbr⟩ := bind_eq_ok hbr
        simp only [lift, bind_ok] at hbr
        obtain ⟨a3, _, hbr⟩ := bind_eq_ok hbr
        obtain ⟨kk2, hkk2, hbr⟩ := bind_eq_ok hbr
        simp only [ok.injEq] at hbr
        simp only [Prod.mk.injEq] at hbr
        obtain ⟨h1b, h2b, h3b⟩ := hbr
        subst a a1 kk1
        have hkk2v : kk2.val = kkc.val + 1 := by
          have hs : kkc + 1#usize ⦃ r => r.val = kkc.val + 1 ⦄ := by step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
          exact (ok_of_spec hs hkk2 :)
        have ha2_eq : a2 = sc.gw.keep.set kkc b := by
          have hs : Array.update sc.gw.keep kkc b ⦃ r => r = sc.gw.keep.set kkc b ⦄ := by step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
          exact (ok_of_spec hs ha2 :)
        try dsimp only
        refine ⟨⟨by omega, by omega, hF', hgw', ?_⟩, by omega⟩
        intro t ht
        (try dsimp only); rw [ha2_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
        by_cases htk : t = kkc.val
        · rw [if_pos htk]; exact ⟨j.val, hjlt', hb_eq⟩
        · rw [if_neg htk]; exact hinv t (by omega)
    · simp only [hjlt, Bool.false_eq_true, ite_false, ok.injEq] at hbody; subst hbody
      try dsimp only
      exact ⟨by omega, hF, hgw, hinv⟩
  obtain ⟨hkk0_le, hF1, hgw1, hP1⟩ := h0
  have hc1 : s1.c = s.c := hF1.c
  change (if kk0 > s1.c.gwk then
    (if s1.c.gwsel = 0#i32 then do
      let self2 ← u2rs.gw3.Search.gw_dominate_loop1 s1 kk0 1#usize
      ok (self2.c.gwk, self2)
    else do
      let self2 ← u2rs.gw3.Search.gw_select s1 kk0
      ok (self2.c.gwk, self2))
    else ok (kk0, s1)) = ok (kk, s') at hok
  rw [show s1.c.gwk = u2rs.cfg.GWKU by rw [hc1]; exact hgwk,
    show s1.c.gwsel = 0#i32 by rw [hc1]; exact hsel] at hok
  simp only [↓reduceIte] at hok
  by_cases hgt : kk0 > u2rs.cfg.GWKU
  · simp only [hgt, ite_true] at hok
    have hgt' : 6 < kk0.val := by
      have : u2rs.cfg.GWKU.val < kk0.val := by clear hgw1; scalar_tac
      rw [cfg_GWKU_val] at this; exact this
    obtain ⟨s2, hloop1, hok⟩ := bind_eq_ok hok
    simp only [ok.injEq] at hok
    simp only [Prod.mk.injEq] at hok
    obtain ⟨hk1', hk2'⟩ := hok
    have h1 : GwPrepFrame s1 s2 ∧ s2.gw = { s1.gw with keep := s2.gw.keep, ksz := s2.gw.ksz } ∧
        (∀ t < kk0.val, P (s2.gw.keep.val[t]!)) := by
      unfold u2rs.gw3.Search.gw_dominate_loop1 at hloop1
      refine loop_ok_decr_nat
        (fun p => u2rs.gw3.Search.gw_dominate_loop1.body kk0 p.1 p.2)
        (fun p => kk0.val - p.2.val)
        (fun p => p.2.val ≤ kk0.val ∧ GwPrepFrame s1 p.1 ∧
          p.1.gw = { s1.gw with keep := p.1.gw.keep, ksz := p.1.gw.ksz } ∧
          (∀ t < kk0.val, P (p.1.gw.keep.val[t]!)))
        (fun r => GwPrepFrame s1 r ∧ r.gw = { s1.gw with keep := r.gw.keep, ksz := r.gw.ksz } ∧
          (∀ t < kk0.val, P (r.gw.keep.val[t]!)))
        ?_ (s1, 1#usize) s2 ⟨by dsimp only; simp; omega, GwPrepFrame.refl s1, rfl, hP1⟩ hloop1
      rintro ⟨sc, a⟩ cf ⟨hale, hFc, hgwc, hPc⟩ hbody
      try dsimp only at *
      unfold u2rs.gw3.Search.gw_dominate_loop1.body at hbody
      by_cases halt : a < kk0
      · simp only [halt, ite_true] at hbody
        have halt' : a.val < kk0.val := halt
        obtain ⟨sc1, hins, hbody⟩ := bind_eq_ok hbody
        obtain ⟨a1, ha1, hbody⟩ := bind_eq_ok hbody
        first | (simp only [ok.injEq] at hbody; subst hbody) | (have h' := ok.injEq.mp hbody; subst h')
        have ha1v : a1.val = a.val + 1 := by
          have hs : a + 1#usize ⦃ r => r.val = a.val + 1 ⦄ := by step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
          exact (ok_of_spec hs ha1 :)
        obtain ⟨hFi, hgwi, hPi⟩ := gw_insert_keep_spec P sc a kk0 halt' (by omega) hPc hins
        try dsimp only
        exact ⟨⟨by omega, hFc.trans hFi, by rw [hgwi, hgwc], hPi⟩, by omega⟩
      · simp only [halt, Bool.false_eq_true, ite_false, ok.injEq] at hbody; subst hbody
        exact ⟨hFc, hgwc, hPc⟩
    obtain ⟨hF2, hgw2, hP2⟩ := h1
    have hgwk2 : s2.c.gwk = u2rs.cfg.GWKU := by rw [hF2.c, hc1]; exact hgwk
    rw [hgwk2] at hk1'
    subst kk s'
    refine ⟨by rw [cfg_GWKU_val]; omega, by rw [cfg_GWKU_val], hF1.trans hF2, by rw [hgw2, hgw1],
      fun t ht => hP2 t (by rw [cfg_GWKU_val] at ht; omega)⟩
  · simp only [hgt, Bool.false_eq_true, ite_false, ok.injEq] at hok
    simp only [Prod.mk.injEq] at hok
    obtain ⟨hk1', hk2'⟩ := hok
    subst kk s'
    have hle6 : kk0.val ≤ 6 := by
      have : kk0.val ≤ u2rs.cfg.GWKU.val := by clear hgw1; scalar_tac
      rw [cfg_GWKU_val] at this; exact this
    exact ⟨hkk0_le, hle6, hF1, hgw1, hP1⟩

end U2rs.WalkTablesPrep
