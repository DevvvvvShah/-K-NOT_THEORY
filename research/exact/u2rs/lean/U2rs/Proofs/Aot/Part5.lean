import U2rs.Proofs.Rel
import U2rs.Proofs.Masks
import U2rs.Proofs.Aot.Part4

/-! Part 5 of 6 of `U2rs.Proofs.Aot` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs
namespace Aot

private local instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Array.repeat 3#usize 0#i32, Array.repeat 3#usize 0#u64, Array.repeat 56#usize 0#i32⟩⟩


theorem need3_multi_any_loop_spec (s : Srch) (li np : Std.Usize)
    (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val)
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length) :
    u2rs.search.Search.need3_multi_any_loop s li np false 0#usize ⦃ r =>
      r = true ↔ ∃ k < np.val,
        (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val ≠ 1 ⦄ := by
  unfold u2rs.search.Search.need3_multi_any_loop
  apply loop.spec_decr_nat (fun p => np.val - p.2.val)
    (fun p => p.2.val ≤ np.val ∧ (p.1 = true ↔ ∃ k < p.2.val,
      (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val ≠ 1))
  · rintro ⟨multi, a⟩ ⟨hle, hinv⟩
    simp only at hle hinv ⊢
    unfold u2rs.search.Search.need3_multi_any_loop.body
    by_cases ha : a < np
    · simp only [ha, ite_true]
      have ha' : a.val < np.val := by scalar_tac
      cases multi with
      | true =>
        simp only [ite_true, WP.spec_ok]
        constructor
        · intro _
          obtain ⟨k, hk, hcnt⟩ := hinv.mp rfl
          exact ⟨k, by omega, hcnt⟩
        · intro _; trivial
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have h0 := hoi0 a.val ha'
        have h1 := hoi1 a.val ha'
        step as ⟨a1, ha1⟩
        step as ⟨oi, hoi⟩
        have hoiv : oi.val = ((s.pend.val[li.val]!).val[a.val]!).val := by
          have hrl : (s.pend.val[li.val]!).val.length = 224 := by
            have := (s.pend.val[li.val]!).property
            simpa using this
          rw [hoi, ha1, ← U2rs.gb s.pend.val li.val hli,
            ← U2rs.gb (s.pend.val[li.val]!).val a.val (by omega)]
        have hoi0' : 0 ≤ oi.val := by omega
        step as ⟨i, hi⟩
        have hk : i.val = ((s.pend.val[li.val]!).val[a.val]!).val.toNat := by omega
        have hi_lt : i.val < s.obs.length := by
          simp only [alloc.vec.Vec.length]; omega
        step as ⟨o, ho⟩
        have ho_eq : o = s.obs.val[((s.pend.val[li.val]!).val[a.val]!).val.toNat]! := by
          rw [ho, ← U2rs.gb s.obs.val i.val (by omega), hk]
        step as ⟨a2, ha2⟩
        try simp only [WP.spec_ok]
        have hbne : (o.cnt != 1#usize) = true ↔ o.cnt.val ≠ 1 := by
          rw [bne_iff_ne]
          constructor
          · intro h hval
            exact h (UScalar.eq_of_val_eq hval)
          · intro h he
            exact h (by rw [he]; rfl)
        refine ⟨by omega, ?_, by omega⟩
        rw [hbne]
        constructor
        · intro hne
          exact ⟨a.val, by omega, by rw [← ho_eq]; exact hne⟩
        · rintro ⟨k, hk', hcnt⟩
          by_cases hka : k = a.val
          · subst hka; rw [ho_eq]; exact hcnt
          · exfalso
            have hfalse : false = true := hinv.mpr ⟨k, by omega, hcnt⟩
            cases hfalse
    · have hnp' : a.val = np.val := by scalar_tac
      simp only [ha, ite_false, WP.spec_ok]
      rw [← hnp']
      exact hinv
  · simp only
    exact ⟨by simp, by simp⟩

theorem need3_multi_any_spec (s : Srch) (li np : Std.Usize)
    (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val)
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length) :
    u2rs.search.Search.need3_multi_any s li np ⦃ r =>
      r = true ↔ ∃ k < np.val,
        (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val ≠ 1 ⦄ :=
  need3_multi_any_loop_spec s li np hli hnp hoi0 hoi1

theorem need3_loop_spec (c0 lo hi l h : Array Std.I32 3#usize) :
    u2rs.search.Search.need3_loop c0 lo hi l h 0#usize ⦃ r => ∀ j < 3,
      (r.1.val[j]!).val = min (lo.val[j]!).val (c0.val[j]!).val ∧
      (r.2.val[j]!).val = max (hi.val[j]!).val (c0.val[j]!).val ⦄ := by
  unfold u2rs.search.Search.need3_loop
  apply loop.spec_decr_nat (fun p => 3 - p.2.2.val)
    (fun p => p.2.2.val ≤ 3 ∧ ∀ j < p.2.2.val,
      (p.1.val[j]!).val = min (lo.val[j]!).val (c0.val[j]!).val ∧
      (p.2.1.val[j]!).val = max (hi.val[j]!).val (c0.val[j]!).val)
  · rintro ⟨l1, h1, q1⟩ ⟨hq3, hinv⟩
    simp only at hq3 hinv ⊢
    unfold u2rs.search.Search.need3_loop.body
    by_cases hlt : q1 < 3#usize
    · simp only [hlt, ite_true]
      have hq1 : q1.val < 3 := by scalar_tac
      have ll_c0 : c0.val.length = 3 := c0.property
      have ll_lo : lo.val.length = 3 := lo.property
      have ll_hi : hi.val.length = 3 := hi.property
      have ll_l1 : l1.val.length = 3 := l1.property
      have ll_h1 : h1.val.length = 3 := h1.property
      step as ⟨i, hi_eq⟩
      step as ⟨i1, hi1_eq⟩
      step with imin_spec i i1 as ⟨i2, hi2_eq⟩
      step as ⟨a, ha⟩
      step as ⟨i3, hi3_eq⟩
      step with imax_spec i3 i1 as ⟨i4, hi4_eq⟩
      step as ⟨a1, ha1⟩
      step as ⟨q2, hq2⟩
      try simp only [WP.spec_ok]
      have hiv : i.val = (lo.val[q1.val]!).val := by rw [hi_eq, U2rs.gb _ _ (by omega)]
      have hi1v : i1.val = (c0.val[q1.val]!).val := by rw [hi1_eq, U2rs.gb _ _ (by omega)]
      have hi3v : i3.val = (hi.val[q1.val]!).val := by rw [hi3_eq, U2rs.gb _ _ (by omega)]
      refine ⟨by omega, ?_, by omega⟩
      intro j hj
      have hl_j : (a.val[j]!).val = if j = q1.val then i2.val else (l1.val[j]!).val := by
        rw [ha, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
        split <;> rfl
      have hh_j : (a1.val[j]!).val = if j = q1.val then i4.val else (h1.val[j]!).val := by
        rw [ha1, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
        split <;> rfl
      rw [hl_j, hh_j]
      by_cases hjq : j = q1.val
      · subst hjq
        simp only [ite_true]
        exact ⟨by rw [hi2_eq, hiv, hi1v], by rw [hi4_eq, hi3v, hi1v]⟩
      · simp only [hjq, ite_false]
        exact hinv j (by omega)
    · have hq_eq : q1.val = 3 := by scalar_tac
      simp only [hlt, ite_false, WP.spec_ok]
      intro j hj
      exact hinv j (by omega)
  · exact ⟨by simp, fun j hj => absurd (by simpa using hj) (Nat.not_lt_zero j)⟩

theorem need3_trav_spec (c0 ct l h : Array Std.I32 3#usize)
    (hc0 : ∀ j < 3, -100 ≤ (c0.val[j]!).val ∧ (c0.val[j]!).val ≤ 100)
    (hct : ∀ j < 3, -100 ≤ (ct.val[j]!).val ∧ (ct.val[j]!).val ≤ 100)
    (hl : ∀ j < 3, -100 ≤ (l.val[j]!).val ∧ (l.val[j]!).val ≤ 100)
    (hh : ∀ j < 3, -100 ≤ (h.val[j]!).val ∧ (h.val[j]!).val ≤ 100) :
    u2rs.search.Search.need3_trav c0 ct l h ⦃ r => ∀ j < 3,
      (r.val[j]!).val = L42.trav (c0.val[j]!).val (ct.val[j]!).val (l.val[j]!).val (h.val[j]!).val ⦄ := by
  unfold u2rs.search.Search.need3_trav
  have lc0 : c0.val.length = 3 := c0.property
  have lct : ct.val.length = 3 := ct.property
  have ll : l.val.length = 3 := l.property
  have lh : h.val.length = 3 := h.property
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hv0 : i.val = (c0.val[0]!).val := by rw [hi, U2rs.gb _ _ (by scalar_tac)]
  have hv1 : i1.val = (ct.val[0]!).val := by rw [hi1, U2rs.gb _ _ (by scalar_tac)]
  have hv2 : i2.val = (l.val[0]!).val := by rw [hi2, U2rs.gb _ _ (by scalar_tac)]
  have hv3 : i3.val = (h.val[0]!).val := by rw [hi3, U2rs.gb _ _ (by scalar_tac)]
  step with trav_spec i i1 i2 i3 (by rw [hv0]; exact hc0 0 (by omega))
    (by rw [hv1]; exact hct 0 (by omega)) (by rw [hv2]; exact hl 0 (by omega))
    (by rw [hv3]; exact hh 0 (by omega)) as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  have hv5 : i5.val = (c0.val[1]!).val := by rw [hi5, U2rs.gb _ _ (by scalar_tac)]
  have hv6 : i6.val = (ct.val[1]!).val := by rw [hi6, U2rs.gb _ _ (by scalar_tac)]
  have hv7 : i7.val = (l.val[1]!).val := by rw [hi7, U2rs.gb _ _ (by omega)]
  have hv8 : i8.val = (h.val[1]!).val := by rw [hi8, U2rs.gb _ _ (by scalar_tac)]
  step with trav_spec i5 i6 i7 i8 (by rw [hv5]; exact hc0 1 (by omega))
    (by rw [hv6]; exact hct 1 (by omega)) (by rw [hv7]; exact hl 1 (by omega))
    (by rw [hv8]; exact hh 1 (by omega)) as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  have hv10 : i10.val = (c0.val[2]!).val := by rw [hi10, U2rs.gb _ _ (by scalar_tac)]
  have hv11 : i11.val = (ct.val[2]!).val := by rw [hi11, U2rs.gb _ _ (by scalar_tac)]
  have hv12 : i12.val = (l.val[2]!).val := by rw [hi12, U2rs.gb _ _ (by scalar_tac)]
  have hv13 : i13.val = (h.val[2]!).val := by rw [hi13, U2rs.gb _ _ (by scalar_tac)]
  step with trav_spec i10 i11 i12 i13 (by rw [hv10]; exact hc0 2 (by omega))
    (by rw [hv11]; exact hct 2 (by omega)) (by rw [hv12]; exact hl 2 (by omega))
    (by rw [hv13]; exact hh 2 (by omega)) as ⟨i14, hi14⟩
  try simp only [WP.spec_ok]
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · simp [Array.make, hi4, hv0, hv1, hv2, hv3]
  · simp [Array.make, hi9, hv5, hv6, hv7, hv8]
  · simp [Array.make, hi14, hv10, hv11, hv12, hv13]

/-! ## 13. `need3_multi`: connecting `multi_need_le` and `axis_bound` -/

theorem need3_multi_loop0_loop0_spec
    (c0 ct l h t0 tq : Array Std.I32 3#usize) (cm : Array Std.U64 3#usize)
    (B : Nat → Int)
    (htq : ∀ j < 3, (t0.val[j]!).val ≤ (tq.val[j]!).val ∧ (tq.val[j]!).val ≤ B j)
    (hmn : ∀ j < 3, u2rs.search.Search.multi_need (cm.val[j]!) (c0.val[j]!) (ct.val[j]!)
      (l.val[j]!) (h.val[j]!) (t0.val[j]!) ⦃ best => best.val ≤ B j ⦄) :
    u2rs.search.Search.need3_multi_loop0_loop0 c0 ct l h t0 tq cm 0#usize ⦃ r =>
      ∀ j < 3, (t0.val[j]!).val ≤ (r.val[j]!).val ∧ (r.val[j]!).val ≤ B j ⦄ := by
  unfold u2rs.search.Search.need3_multi_loop0_loop0
  apply loop.spec_decr_nat (fun p => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ ∀ j < 3, (t0.val[j]!).val ≤ (p.1.val[j]!).val ∧ (p.1.val[j]!).val ≤ B j)
  · rintro ⟨tq1, q1⟩ ⟨hq3, hinv⟩
    simp only at hq3 hinv ⊢
    unfold u2rs.search.Search.need3_multi_loop0_loop0.body
    by_cases hlt : q1 < 3#usize
    · simp only [hlt, ite_true]
      have hq1 : q1.val < 3 := by scalar_tac
      have lcm : cm.val.length = 3 := cm.property
      have lc0 : c0.val.length = 3 := c0.property
      have lct : ct.val.length = 3 := ct.property
      have ll : l.val.length = 3 := l.property
      have lh : h.val.length = 3 := h.property
      have lt0 : t0.val.length = 3 := t0.property
      have ltq1 : tq1.val.length = 3 := tq1.property
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have hi' : i = cm.val[q1.val]! := by rw [hi, U2rs.gb _ _ (by omega)]
      have hi1' : i1 = c0.val[q1.val]! := by rw [hi1, U2rs.gb _ _ (by omega)]
      have hi2' : i2 = ct.val[q1.val]! := by rw [hi2, U2rs.gb _ _ (by omega)]
      have hi3' : i3 = l.val[q1.val]! := by rw [hi3, U2rs.gb _ _ (by omega)]
      have hi4' : i4 = h.val[q1.val]! := by rw [hi4, U2rs.gb _ _ (by omega)]
      have hi5' : i5 = t0.val[q1.val]! := by rw [hi5, U2rs.gb _ _ (by omega)]
      have hmn_q : u2rs.search.Search.multi_need i i1 i2 i3 i4 i5 ⦃ best => best.val ≤ B q1.val ⦄ := by
        rw [hi', hi1', hi2', hi3', hi4', hi5']
        exact hmn q1.val hq1
      step with hmn_q as ⟨best, hbest⟩
      step as ⟨i6, hi6⟩
      have hi6v : i6.val = (tq1.val[q1.val]!).val := by rw [hi6, U2rs.gb _ _ (by omega)]
      split
      · rename_i hgt
        have hgt' : i6.val < best.val := by scalar_tac
        step as ⟨a, ha⟩
        step as ⟨q2, hq2⟩
        try simp only [WP.spec_ok]
        refine ⟨by omega, ?_, by omega⟩
        intro j hj
        have hav : (a.val[j]!).val = if j = q1.val then best.val else (tq1.val[j]!).val := by
          rw [ha, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
          split <;> rfl
        rw [hav]
        by_cases hjq : j = q1.val
        · subst hjq
          simp only [ite_true]
          have hq := hinv q1.val hq1
          omega
        · simp only [hjq, ite_false]
          exact hinv j hj
      · step as ⟨q2, hq2⟩
        try simp only [WP.spec_ok]
        exact ⟨by omega, hinv, by omega⟩
    · simp only [hlt, ite_false, WP.spec_ok]
      exact hinv
  · exact ⟨by simp, htq⟩

/-- Per-obligation upper bound: `multi_need` on any obligation of row `li` is bounded by both
`1000` (preventing overflow) and L42's `axNeed` on that axis. -/
theorem multi_ob_bound (s : Srch) (li np : Std.Usize) (pl : List L42.Ob)
    (from_p tl_p : Nat) (hfrom : from_p < 131072) (htl : tl_p < 131072)
    (hpr : PendRel s li np pl)
    (c0 ct l h t0 : Array Std.I32 3#usize)
    (hc0 : ∀ j < 3, (c0.val[j]!).val = axCoord j from_p)
    (hct : ∀ j < 3, (ct.val[j]!).val = axCoord j tl_p)
    (hl : ∀ j < 3, (l.val[j]!).val =
      rLo (axCoord j from_p) (axCoord j tl_p) (sglList (sgOf s li.val j) np.val))
    (hh : ∀ j < 3, (h.val[j]!).val =
      rHi (axCoord j from_p) (axCoord j tl_p) (sglList (sgOf s li.val j) np.val))
    (ht0 : ∀ j < 3, (t0.val[j]!).val =
      L42.trav (c0.val[j]!).val (ct.val[j]!).val (l.val[j]!).val (h.val[j]!).val)
    (k : Nat) (hk : k < np.val) (j : Nat) (hj : j < 3) :
    let ob := s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!
    u2rs.search.Search.multi_need (ob.cm.val[j]!) (c0.val[j]!) (ct.val[j]!)
      (l.val[j]!) (h.val[j]!) (t0.val[j]!) ⦃ best =>
        best.val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl) ⦄ := by
  intro ob
  have hca_b := axCoord_bounds j from_p hfrom
  have hcb_b := axCoord_bounds j tl_p htl
  have hrs_b := sglList_bounds hpr j hj
  have hl_ge : -32 ≤ (l.val[j]!).val := by
    rw [hl j hj]; unfold rLo
    exact rLo_ge (-32) _ _ (by omega) (fun v hv => (hrs_b v hv).1)
  have hh_le : (h.val[j]!).val ≤ 31 := by
    rw [hh j hj]; unfold rHi
    exact rHi_le 31 _ _ (by omega) (fun v hv => (hrs_b v hv).2)
  have hl_le_ca : (l.val[j]!).val ≤ axCoord j from_p := by
    rw [hl j hj]; exact rLo_le_left _ _ _
  have hca_le_h : axCoord j from_p ≤ (h.val[j]!).val := by
    rw [hh j hj]; exact left_le_rHi _ _ _
  have hlh : (l.val[j]!).val ≤ (h.val[j]!).val := by omega
  obtain ⟨C, hC_mem, hC_sub⟩ := hpr.ob_sub k hk
  obtain ⟨hC_ne, _⟩ := hpr.nodup C hC_mem
  have hC_bit : ∀ p ∈ C, -32 ≤ axCoord j p ∧ axCoord j p ≤ 31 ∧
      (ob.cm.val[j]!).bv.getLsbD (axCoord j p + 32).toNat = true := by
    intro p hp
    obtain ⟨u, hu, hup⟩ := hC_sub p hp
    have hsu := hpr.ob_site_ok k hk u hu
    have hp_lt : p < 131072 := by omega
    have hpb := axCoord_bounds j p hp_lt
    obtain ⟨hm0, hm1, hm2⟩ := (hpr.ob_mask_ok k hk).1 u hu
    unfold cbit at hm0 hm1 hm2
    refine ⟨hpb.1, hpb.2, ?_⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [← hup]; exact hm0
    · rw [← hup]; exact hm1
    · rw [← hup]; exact hm2
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 ∈ C := by
    cases C with
    | nil => exact absurd rfl hC_ne
    | cons a _ => exact ⟨a, by simp⟩
  obtain ⟨hp0_lo, hp0_hi, hp0_bit⟩ := hC_bit p0 hp0
  have hc0_b : -100 ≤ (c0.val[j]!).val ∧ (c0.val[j]!).val ≤ 100 := by
    rw [hc0 j hj]; omega
  have hct_b : -100 ≤ (ct.val[j]!).val ∧ (ct.val[j]!).val ≤ 100 := by
    rw [hct j hj]; omega
  refine WP.spec_mono (multi_need_le_all (ob.cm.val[j]!) (c0.val[j]!) (ct.val[j]!)
    (l.val[j]!) (h.val[j]!) (t0.val[j]!) hc0_b hct_b hl_ge hlh hh_le (ht0 j hj)
    (axCoord j p0) hp0_lo hp0_hi hp0_bit) ?_
  intro best hbest
  have hle1000 : best.val ≤ 1000 := by
    have h1 := hbest (axCoord j p0) hp0_lo hp0_hi hp0_bit
    rw [hc0 j hj, hct j hj] at h1
    have h2 : L42.trav (axCoord j from_p) (axCoord j tl_p)
        (min (l.val[j]!).val (axCoord j p0)) (max (h.val[j]!).val (axCoord j p0)) ≤ 1000 :=
      trav_le_1000 _ _ _ _ hca_b hcb_b (by omega) (by omega)
    omega
  have hle_ax : best.val ≤ L42.axNeed (axCoord j) from_p tl_p pl := by
    rw [axNeed_eq]
    have hab := axis_bound (axCoord j) (axCoord j from_p) (axCoord j tl_p) pl
      (sglList (sgOf s li.val j) np.val) [(best.val, C.map (axCoord j))]
      (sglList_hrs hpr j hj)
      (by
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        exact ⟨C, hC_mem, hC_ne, fun p hp => List.mem_map.mpr ⟨p, hp, rfl⟩⟩)
      (by
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        omega)
      (by
        intro q hq v hv
        simp only [List.mem_singleton] at hq
        subst hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
        obtain ⟨hp_lo, hp_hi, hp_bit⟩ := hC_bit p hp
        have h1 := hbest (axCoord j p) hp_lo hp_hi hp_bit
        rw [hc0 j hj, hct j hj, hl j hj, hh j hj] at h1
        exact h1)
    exact hab.2 (best.val, C.map (axCoord j)) (by simp)
  exact le_min hle1000 hle_ax

end Aot
end U2rs
