import U2rs.Proofs.Rel
import U2rs.Proofs.Masks
import U2rs.Proofs.Aot.Part5

/-! Part 6 of 6 of `U2rs.Proofs.Aot` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs
namespace Aot

private local instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Array.repeat 3#usize 0#i32, Array.repeat 3#usize 0#u64, Array.repeat 56#usize 0#i32⟩⟩


theorem need3_multi_loop0_spec (s : Srch) (li np : Std.Usize) (pl : List L42.Ob)
    (from_p tl_p : Nat) (hfrom : from_p < 131072) (htl : tl_p < 131072)
    (hpr : PendRel s li np pl)
    (c0 ct l h t0 tq : Array Std.I32 3#usize)
    (hc0 : ∀ j < 3, (c0.val[j]!).val = axCoord j from_p)
    (hct : ∀ j < 3, (ct.val[j]!).val = axCoord j tl_p)
    (hl : ∀ j < 3, (l.val[j]!).val =
      rLo (axCoord j from_p) (axCoord j tl_p) (sglList (sgOf s li.val j) np.val))
    (hh : ∀ j < 3, (h.val[j]!).val =
      rHi (axCoord j from_p) (axCoord j tl_p) (sglList (sgOf s li.val j) np.val))
    (ht0 : ∀ j < 3, (t0.val[j]!).val =
      L42.trav (c0.val[j]!).val (ct.val[j]!).val (l.val[j]!).val (h.val[j]!).val)
    (htq : ∀ j < 3, (t0.val[j]!).val ≤ (tq.val[j]!).val ∧
      (tq.val[j]!).val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl)) :
    u2rs.search.Search.need3_multi_loop0 s c0 ct l h li np t0 tq 0#usize ⦃ r =>
      ∀ j < 3, (t0.val[j]!).val ≤ (r.val[j]!).val ∧
        (r.val[j]!).val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl) ⦄ := by
  unfold u2rs.search.Search.need3_multi_loop0
  apply loop.spec_decr_nat (fun p => np.val - p.2.val)
    (fun p => p.2.val ≤ np.val ∧ ∀ j < 3, (t0.val[j]!).val ≤ (p.1.val[j]!).val ∧
      (p.1.val[j]!).val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl))
  · rintro ⟨tq1, a⟩ ⟨hle, hinv⟩
    simp only at hle hinv ⊢
    unfold u2rs.search.Search.need3_multi_loop0.body
    by_cases ha : a < np
    · simp only [ha, ite_true]
      have ha' : a.val < np.val := by scalar_tac
      have h0 := hpr.hoi0 a.val ha'
      have h1 := hpr.hoi1 a.val ha'
      have hli := hpr.hli
      have hnp := hpr.hnp
      step as ⟨a1, ha1⟩
      step as ⟨i, hi⟩
      have hiv : i.val = ((s.pend.val[li.val]!).val[a.val]!).val := by
        have hrl : (s.pend.val[li.val]!).val.length = 224 := by
          have := (s.pend.val[li.val]!).property
          simpa using this
        rw [hi, ha1, ← U2rs.gb s.pend.val li.val hli,
          ← U2rs.gb (s.pend.val[li.val]!).val a.val (by omega)]
      have hi0 : 0 ≤ i.val := by omega
      step as ⟨oi, hoi⟩
      have hk : oi.val = ((s.pend.val[li.val]!).val[a.val]!).val.toNat := by omega
      have hoi_lt : oi.val < s.obs.length := by
        simp only [alloc.vec.Vec.length]; omega
      step as ⟨o, ho⟩
      have ho_eq : o = s.obs.val[((s.pend.val[li.val]!).val[a.val]!).val.toNat]! := by
        rw [ho, ← U2rs.gb s.obs.val oi.val (by omega), hk]
      split
      · have hmn : ∀ j < 3, u2rs.search.Search.multi_need (o.cm.val[j]!) (c0.val[j]!) (ct.val[j]!)
            (l.val[j]!) (h.val[j]!) (t0.val[j]!) ⦃ best =>
              best.val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl) ⦄ := by
          intro j hj
          rw [ho_eq]
          exact multi_ob_bound s li np pl from_p tl_p hfrom htl hpr c0 ct l h t0
            hc0 hct hl hh ht0 a.val ha' j hj
        step with need3_multi_loop0_loop0_spec c0 ct l h t0 tq1 o.cm
          (fun j => min 1000 (L42.axNeed (axCoord j) from_p tl_p pl)) hinv hmn as ⟨tq2, htq2⟩
        step as ⟨a2, ha2⟩
        try simp only [WP.spec_ok]
        exact ⟨by omega, htq2, by omega⟩
      · step as ⟨a2, ha2⟩
        try simp only [WP.spec_ok]
        exact ⟨by omega, hinv, by omega⟩
    · simp only [ha, ite_false, WP.spec_ok]
      exact hinv
  · exact ⟨by simp, htq⟩

theorem need3_multi_spec (s : Srch) (li np : Std.Usize) (pl : List L42.Ob)
    (from_p tl_p : Nat) (hfrom : from_p < 131072) (htl : tl_p < 131072)
    (hpr : PendRel s li np pl)
    (c0 ct l h tq : Array Std.I32 3#usize)
    (hc0 : ∀ j < 3, (c0.val[j]!).val = axCoord j from_p)
    (hct : ∀ j < 3, (ct.val[j]!).val = axCoord j tl_p)
    (hl : ∀ j < 3, (l.val[j]!).val =
      rLo (axCoord j from_p) (axCoord j tl_p) (sglList (sgOf s li.val j) np.val))
    (hh : ∀ j < 3, (h.val[j]!).val =
      rHi (axCoord j from_p) (axCoord j tl_p) (sglList (sgOf s li.val j) np.val))
    (ht0 : ∀ j < 3, (tq.val[j]!).val =
      L42.trav (c0.val[j]!).val (ct.val[j]!).val (l.val[j]!).val (h.val[j]!).val)
    (htq : ∀ j < 3, (tq.val[j]!).val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl)) :
    u2rs.search.Search.need3_multi s c0 ct l h tq li np ⦃ r =>
      ∀ j < 3, (tq.val[j]!).val ≤ (r.val[j]!).val ∧
        (r.val[j]!).val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl) ⦄ :=
  need3_multi_loop0_spec s li np pl from_p tl_p hfrom htl hpr c0 ct l h tq tq
    hc0 hct hl hh ht0 (fun j hj => ⟨le_refl _, htq j hj⟩)

/-! ## 14. `need3`: per-axis Rust travel need `≤` L42 `axNeed` -/

theorem need3_spec (s : Srch) (from_p : Std.I32) (li np : Std.Usize) (pl : List L42.Ob)
    (hax1d : s.c.ax1d = false)
    (hfrom0 : 0 ≤ from_p.val) (hfrom1 : from_p.val < 131072)
    (htl0 : 0 ≤ s.tl.val) (htl1 : s.tl.val < 131072)
    (hpr : PendRel s li np pl) :
    u2rs.search.Search.need3 s from_p li np ⦃ r =>
      r.2 = s ∧ ∀ j < 3,
        0 ≤ (r.1.1.val[j]!).val ∧
        (r.1.1.val[j]!).val ≤ 1000 ∧
        (r.1.1.val[j]!).val ≤ L42.axNeed (axCoord j) from_p.val.toNat s.tl.val.toNat pl ⦄ := by
  unfold u2rs.search.Search.need3
  let* ⟨i, hi⟩ ← Geometry.cx_spec from_p hfrom0
  let* ⟨i1, hi1⟩ ← Geometry.cy_spec from_p hfrom0
  let* ⟨i2, hi2⟩ ← Geometry.cz_spec from_p hfrom0 hfrom1
  let* ⟨i3, hi3⟩ ← Geometry.cx_spec s.tl htl0
  let* ⟨i4, hi4⟩ ← Geometry.cy_spec s.tl htl0
  let* ⟨i5, hi5⟩ ← Geometry.cz_spec s.tl htl0 htl1
  step with need3_lo_spec s li np htl0 htl1 hpr.hli hpr.hnp hpr.hoi0 hpr.hoi1 hpr.no_ray as ⟨lo, hlo⟩
  step with need3_hi_spec s li np htl0 htl1 hpr.hli hpr.hnp hpr.hoi0 hpr.hoi1 hpr.no_ray as ⟨hi_arr, hhi⟩
  step with need3_multi_any_spec s li np hpr.hli hpr.hnp hpr.hoi0 hpr.hoi1 as ⟨multi, _⟩
  set c0 := Array.make 3#usize [i, i1, i2]
  set ct := Array.make 3#usize [i3, i4, i5]
  apply WP.spec_bind (need3_loop_spec c0 lo hi_arr (Array.repeat 3#usize 0#i32) (Array.repeat 3#usize 0#i32))
  rintro ⟨l1, h1⟩ hlh
  have hfrom_lt : from_p.val.toNat < 131072 := by omega
  have htl_lt : s.tl.val.toNat < 131072 := by omega
  have hc0_eq : ∀ j < 3, (c0.val[j]!).val = axCoord j from_p.val.toNat := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · simp [c0, Array.make, axCoord, hi]
    · simp [c0, Array.make, axCoord, hi1]
    · simp [c0, Array.make, axCoord, hi2]
  have hct_eq : ∀ j < 3, (ct.val[j]!).val = axCoord j s.tl.val.toNat := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · simp [ct, Array.make, axCoord, hi3]
    · simp [ct, Array.make, axCoord, hi4]
    · simp [ct, Array.make, axCoord, hi5]
  have hl1_eq : ∀ j < 3, (l1.val[j]!).val =
      rLo (axCoord j from_p.val.toNat) (axCoord j s.tl.val.toNat) (sglList (sgOf s li.val j) np.val) := by
    intro j hj
    rw [(hlh j hj).1, hlo j hj, hc0_eq j hj, min_comm, ← foldr_min_shift]
    rfl
  have hh1_eq : ∀ j < 3, (h1.val[j]!).val =
      rHi (axCoord j from_p.val.toNat) (axCoord j s.tl.val.toNat) (sglList (sgOf s li.val j) np.val) := by
    intro j hj
    rw [(hlh j hj).2, hhi j hj, hc0_eq j hj, max_comm, ← foldr_max_shift]
    rfl
  have hc0_b : ∀ j < 3, -32 ≤ (c0.val[j]!).val ∧ (c0.val[j]!).val ≤ 31 := fun j hj => by
    rw [hc0_eq j hj]; exact axCoord_bounds j _ hfrom_lt
  have hct_b : ∀ j < 3, -32 ≤ (ct.val[j]!).val ∧ (ct.val[j]!).val ≤ 31 := fun j hj => by
    rw [hct_eq j hj]; exact axCoord_bounds j _ htl_lt
  have hl1_b : ∀ j < 3, -32 ≤ (l1.val[j]!).val ∧ (l1.val[j]!).val ≤ 31 := fun j hj => by
    rw [hl1_eq j hj]
    have hca := axCoord_bounds j _ hfrom_lt
    have hcb := axCoord_bounds j _ htl_lt
    have hrs := sglList_bounds hpr j hj
    refine ⟨?_, le_trans (rLo_le_left _ _ _) hca.2⟩
    unfold rLo
    exact rLo_ge (-32) _ _ (by omega) (fun v hv => (hrs v hv).1)
  have hh1_b : ∀ j < 3, -32 ≤ (h1.val[j]!).val ∧ (h1.val[j]!).val ≤ 31 := fun j hj => by
    rw [hh1_eq j hj]
    have hca := axCoord_bounds j _ hfrom_lt
    have hcb := axCoord_bounds j _ htl_lt
    have hrs := sglList_bounds hpr j hj
    refine ⟨le_trans hca.1 (left_le_rHi _ _ _), ?_⟩
    unfold rHi
    exact rHi_le 31 _ _ (by omega) (fun v hv => (hrs v hv).2)
  step with need3_trav_spec c0 ct l1 h1
    (fun j hj => by have := hc0_b j hj; omega)
    (fun j hj => by have := hct_b j hj; omega)
    (fun j hj => by have := hl1_b j hj; omega)
    (fun j hj => by have := hh1_b j hj; omega) as ⟨tq, htq⟩
  have htq_nonneg : ∀ j < 3, 0 ≤ (tq.val[j]!).val := by
    intro j hj
    rw [htq j hj, hc0_eq j hj, hct_eq j hj, hl1_eq j hj, hh1_eq j hj]
    exact trav_nonneg _ _ _ _ (rLo_le_left _ _ _) (left_le_rHi _ _ _)
      (rLo_le_right _ _ _) (right_le_rHi _ _ _)
  have htq_le : ∀ j < 3, (tq.val[j]!).val ≤
      min 1000 (L42.axNeed (axCoord j) from_p.val.toNat s.tl.val.toNat pl) := by
    intro j hj
    rw [htq j hj]
    apply le_min
    · exact trav_le_1000 _ _ _ _ (hc0_b j hj) (hct_b j hj) (hl1_b j hj) (hh1_b j hj)
    · rw [hc0_eq j hj, hct_eq j hj, hl1_eq j hj, hh1_eq j hj, axNeed_eq]
      exact (axis_bound (axCoord j) (axCoord j from_p.val.toNat) (axCoord j s.tl.val.toNat) pl
        (sglList (sgOf s li.val j) np.val) [] (sglList_hrs hpr j hj)
        (by simp) (by simp) (by simp)).1
  have hax1d' : ¬ (s.c.ax1d = true) := by rw [hax1d]; decide
  by_cases haotm : s.c.aotm = true
  · by_cases hmul : multi = true
    · simp only [haotm, hmul, hax1d', Bool.false_eq_true, ite_true, ite_false]
      step with need3_multi_spec s li np pl from_p.val.toNat s.tl.val.toNat
        hfrom_lt htl_lt hpr c0 ct l1 h1 tq hc0_eq hct_eq hl1_eq hh1_eq htq htq_le as ⟨tq1, htq1⟩
      try simp only [WP.spec_ok]
      refine fun j hj => ?_
      have h1 := htq_nonneg j hj
      have h2 := htq1 j hj
      exact ⟨by omega, le_trans h2.2 (min_le_left _ _), le_trans h2.2 (min_le_right _ _)⟩
    · simp only [haotm, hmul, hax1d', Bool.false_eq_true, ite_true, ite_false, WP.spec_ok]
      exact ⟨trivial, fun j hj =>
        ⟨htq_nonneg j hj, le_trans (htq_le j hj) (min_le_left _ _),
          le_trans (htq_le j hj) (min_le_right _ _)⟩⟩
  · simp only [haotm, hax1d', Bool.false_eq_true, ite_false, WP.spec_ok]
    exact ⟨trivial, fun j hj =>
      ⟨htq_nonneg j hj, le_trans (htq_le j hj) (min_le_left _ _),
        le_trans (htq_le j hj) (min_le_right _ _)⟩⟩

/-! ## 15. `aot_ok`: refinement of L42 `aotOk` -/

theorem aot_ok_loop_spec (s : Srch) (tq lo hi l : Array Std.I32 3#usize)
    (haotc : s.c.aotc = false)
    (haotp : s.c.aotp = false ∨ s.c.prime = false)
    (hhd0 : 0 ≤ s.hd.val) (hhd1 : s.hd.val < 131072)
    (htl0 : 0 ≤ s.tl.val) (htl1 : s.tl.val < 131072)
    (hcnt : ∀ j < 3, 0 ≤ (s.cnt.val[j]!).val ∧ (s.cnt.val[j]!).val ≤ 1000)
    (htq : ∀ j < 3, 0 ≤ (tq.val[j]!).val ∧ (tq.val[j]!).val ≤ 1000) :
    u2rs.search.Search.aot_ok_loop s tq lo hi l 0#usize ⦃ r =>
      r.1 = s ∧ ∀ j < 3,
        (r.2.val[j]!).val = L42.evenUp ((s.cnt.val[j]!).val + (tq.val[j]!).val) ⦄ := by
  unfold u2rs.search.Search.aot_ok_loop
  have haotc' : ¬ (s.c.aotc = true) := by rw [haotc]; decide
  have haotp_ite : ∀ (e1 e2 : Result Std.I32),
      (if s.c.aotp then if s.c.prime then e1 else e2 else e2) = e2 := by
    intro e1 e2
    rcases haotp with h | h <;> simp [h]
  apply loop.spec_decr_nat (fun p => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ ∀ j < p.2.val,
      (p.1.val[j]!).val = L42.evenUp ((s.cnt.val[j]!).val + (tq.val[j]!).val))
  · rintro ⟨l1, q1⟩ ⟨hq3, hinv⟩
    simp only at hq3 hinv ⊢
    unfold u2rs.search.Search.aot_ok_loop.body
    by_cases hlt : q1 < 3#usize
    · simp only [hlt, ite_true, haotc', ite_false, haotp_ite, lift, bind_ok]
      have hq1 : q1.val < 3 := by scalar_tac
      have hqi : (UScalar.hcast IScalarTy.I32 q1).val = (q1.val : Int) :=
        usize_hcast_i32_val q1 hq1
      refine WP.spec_bind (coord_spec (UScalar.hcast .I32 q1) s.hd (by omega) (by omega) hhd0 hhd1) ?_
      intro _ _
      refine WP.spec_bind (coord_spec (UScalar.hcast .I32 q1) s.tl (by omega) (by omega) htl0 htl1) ?_
      intro _ _
      have ltq : tq.val.length = 3 := tq.property
      have lcnt : s.cnt.val.length = 3 := s.cnt.property
      have ll1 : l1.val.length = 3 := l1.property
      step as ⟨t, ht⟩
      have htv : t.val = (tq.val[q1.val]!).val := by rw [ht, U2rs.gb _ _ (by omega)]
      simp only [Bool.false_eq_true, ite_false, bind_ok]
      refine WP.spec_bind (Array.index_usize_spec s.cnt q1 (by simp only [Std.Array.length]; rw [lcnt]; exact hq1)) ?_
      intro i2 hi2
      have hi2v : i2.val = (s.cnt.val[q1.val]!).val := by rw [hi2, U2rs.gb _ _ (by rw [lcnt]; exact hq1)]
      have ht_rng : 0 ≤ t.val ∧ t.val ≤ 1000 := by rw [htv]; exact htq q1.val hq1
      have hi2_rng : 0 ≤ i2.val ∧ i2.val ≤ 1000 := by rw [hi2v]; exact hcnt q1.val hq1
      refine WP.spec_bind (IScalar.add_spec (x := i2) (y := t) (by scalar_tac) (by scalar_tac)) ?_
      intro i3 hi3
      refine WP.spec_bind (IScalar.add_spec (x := i3) (y := 1#i32) (by scalar_tac) (by scalar_tac)) ?_
      intro i4 hi4
      refine WP.spec_bind (Array.update_spec l1 q1 (i4 &&& ~~~ 1#i32) (by simp only [Std.Array.length]; rw [ll1]; exact hq1)) ?_
      intro a ha
      refine WP.spec_bind (Std.Usize.add_spec (x := q1) (y := 1#usize) (by scalar_tac)) ?_
      intro q2 hq2
      rw [WP.spec_ok]
      dsimp only
      have h1u : (1#usize).val = 1 := by simp
      refine ⟨by omega, ?_, by omega⟩
      intro j hj
      have ha_j : (a.val[j]!).val =
          if j = q1.val then (i4 &&& ~~~ 1#i32).val else (l1.val[j]!).val := by
        rw [ha, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
        split <;> rfl
      rw [ha_j]
      by_cases hjq : j = q1.val
      · subst hjq
        simp only [ite_true]
        rw [evenUp_eq_and_not_one i3 i4 (by omega) hi4, hi3, hi2v, htv]
      · simp only [hjq, ite_false]
        exact hinv j (by omega)
    · have hq_eq : q1.val = 3 := by scalar_tac
      simp only [hlt, ite_false, WP.spec_ok]
      exact ⟨trivial, fun j hj => hinv j (by omega)⟩
  · exact ⟨by simp, fun j hj => absurd (by simpa using hj) (Nat.not_lt_zero j)⟩

/-- Full WP specification of `aot_ok`: updates only `aot_l`, establishes `AotLow`, characterizes
the boolean return value via `accTest`, and proves that L42 acceptance (`L42.aotOk`) implies
Rust acceptance (`r.1 = true`). -/
theorem aot_ok_spec (s : Srch) (occ : _root_.Array Bool) (st : L42.St) (N : Nat)
    (a b : Nat) (li nn : Std.Usize) (pl : List L42.Ob)
    (hinv : Inv s) (hrel : Rel s occ st N) (hpr : PendRel s li nn pl)
    (hax1d : s.c.ax1d = false) (haotc : s.c.aotc = false)
    (haotp : s.c.aotp = false ∨ s.c.prime = false)
    (hhd : s.hd.val = (a : Int)) (ha : a < 131072)
    (htl : s.tl.val = (b : Int)) (hb : b < 131072) :
    u2rs.search.Search.aot_ok s li nn ⦃ r =>
      (∃ l1, r.2 = { s with aot_l := l1 }) ∧
      AotLow r.2 st.c a b pl ∧
      (r.1 = true ↔ accTest (N : Int) (r.2.aot_l.val[0]!).val
        (r.2.aot_l.val[1]!).val (r.2.aot_l.val[2]!).val) ∧
      (L42.aotOk N st.c a b pl = true → r.1 = true) ⦄ := by
  unfold u2rs.search.Search.aot_ok
  have hhd0 : 0 ≤ s.hd.val := by omega
  have hhd1 : s.hd.val < 131072 := by omega
  have htl0 : 0 ≤ s.tl.val := by omega
  have htl1 : s.tl.val < 131072 := by omega
  have hhd_nat : s.hd.val.toNat = a := by omega
  have htl_nat : s.tl.val.toNat = b := by omega
  apply WP.spec_bind (need3_spec s s.hd li nn pl hax1d hhd0 hhd1 htl0 htl1 hpr)
  rintro ⟨⟨tq, lo, hi⟩, self1⟩ ⟨hself1, htq⟩
  rw [show self1 = s from hself1]
  have hcnt : ∀ j < 3, 0 ≤ (s.cnt.val[j]!).val ∧ (s.cnt.val[j]!).val ≤ 1000 := by
    intro j hj
    have hlen : s.cnt.val.length = 3 := s.cnt.property
    have hj' : j < s.cnt.val.length := by omega
    have h := hinv.cnt_rng j hj'
    rwa [← U2rs.gb s.cnt.val j hj'] at h
  apply WP.spec_bind (aot_ok_loop_spec s tq lo hi (Array.repeat 3#usize 0#i32)
    haotc haotp hhd0 hhd1 htl0 htl1 hcnt (fun j hj => ⟨(htq j hj).1, (htq j hj).2.1⟩))
  rintro ⟨self2, l1⟩ ⟨hself2, hl1⟩
  rw [show self2 = s from hself2]
  have ll1 : l1.val.length = 3 := l1.property
  have hl1_props : ∀ j < 3, 0 ≤ (l1.val[j]!).val ∧ (l1.val[j]!).val ≤ 2002 ∧
      (l1.val[j]!).val % 2 = 0 ∧ (s.cnt.val[j]!).val ≤ (l1.val[j]!).val := by
    intro j hj
    rw [hl1 j hj]
    have h1 := hcnt j hj
    have h2 := htq j hj
    have h2_0 : 0 ≤ (tq.val[j]!).val := h2.1
    have h2_1 : (tq.val[j]!).val ≤ 1000 := h2.2.1
    unfold L42.evenUp
    omega
  step as ⟨z, hz⟩
  have hzv : z.val = (l1.val[2]!).val := by rw [hz, U2rs.gb _ _ (by scalar_tac)]
  step as ⟨i, hi_eq⟩
  have hiv : i.val = (l1.val[1]!).val := by rw [hi_eq, U2rs.gb _ _ (by scalar_tac)]
  step with imax_spec i z as ⟨y, hy⟩
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = (l1.val[0]!).val := by rw [hi1, U2rs.gb _ _ (by scalar_tac)]
  step with imax_spec i1 y as ⟨x, hx⟩
  have h0 := hl1_props 0 (by omega)
  have h1 := hl1_props 1 (by omega)
  have h2 := hl1_props 2 (by omega)
  have hz_rng : 0 ≤ z.val ∧ z.val ≤ 2002 := by omega
  have hy_rng : 0 ≤ y.val ∧ y.val ≤ 2002 := by omega
  have hx_rng : 0 ≤ x.val ∧ x.val ≤ 2002 := by omega
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  try simp only [WP.spec_ok]
  have hL0 : (l1.val[0]!).val ≤ L42.evenUp ((st.c.x : Int) + L42.axNeed L42.cx a b pl) := by
    rw [hl1 0 (by omega), hrel.cx]
    have ht := (htq 0 (by omega)).2.2
    rw [hhd_nat, htl_nat] at ht
    exact evenUp_mono (Int.add_le_add_left ht _)
  have hL1 : (l1.val[1]!).val ≤ L42.evenUp ((st.c.y : Int) + L42.axNeed L42.cy a b pl) := by
    rw [hl1 1 (by omega), hrel.cy]
    have ht := (htq 1 (by omega)).2.2
    rw [hhd_nat, htl_nat] at ht
    exact evenUp_mono (Int.add_le_add_left ht _)
  have hL2 : (l1.val[2]!).val ≤ L42.evenUp ((st.c.z : Int) + L42.axNeed L42.cz a b pl) := by
    rw [hl1 2 (by omega), hrel.cz]
    have ht := (htq 2 (by omega)).2.2
    rw [hhd_nat, htl_nat] at ht
    exact evenUp_mono (Int.add_le_add_left ht _)
  have hi3_val : i3.val =
      max (l1.val[0]!).val (max (l1.val[1]!).val (l1.val[2]!).val) +
      max (l1.val[1]!).val (l1.val[2]!).val + (l1.val[2]!).val := by
    omega
  have hiff : (decide (i3.val ≤ s.c.n.val)) = true ↔
      accTest (N : Int) (l1.val[0]!).val (l1.val[1]!).val (l1.val[2]!).val := by
    unfold accTest
    have hN := hrel.hN
    rw [decide_eq_true_eq]
    omega
  refine ⟨⟨l1, rfl⟩, ⟨fun j hj => ⟨(hl1_props j hj).1, (hl1_props j hj).2.2.1, (hl1_props j hj).2.2.2⟩,
    hL0, hL1, hL2⟩, ?_, fun haot => ?_⟩
  · have hle_iff : (decide (i3 ≤ s.c.n)) = decide (i3.val ≤ s.c.n.val) := by
      congr 1
    rw [hle_iff]; exact hiff
  · have hacc := accTest_of_le hL0 hL1 hL2 ((aotOk_iff N st.c a b pl).mp haot)
    have hle_iff : (decide (i3 ≤ s.c.n)) = decide (i3.val ≤ s.c.n.val) := by
      congr 1
    rw [hle_iff]; exact hiff.mpr hacc

/-- Main Surface B refinement theorem: if L42's `aotOk` accepts, then Rust's `aot_ok`
succeeds with `ok (true, { s with aot_l := l1 })` and satisfies `AotLow`. -/
theorem aot_ok_true_of_aotOk (s : Srch) (occ : _root_.Array Bool) (st : L42.St) (N : Nat)
    (a b : Nat) (li nn : Std.Usize) (pl : List L42.Ob)
    (hinv : Inv s) (hrel : Rel s occ st N) (hpr : PendRel s li nn pl)
    (hax1d : s.c.ax1d = false) (haotc : s.c.aotc = false)
    (haotp : s.c.aotp = false ∨ s.c.prime = false)
    (hhd : s.hd.val = (a : Int)) (ha : a < 131072)
    (htl : s.tl.val = (b : Int)) (hb : b < 131072)
    (haot : L42.aotOk N st.c a b pl = true) :
    ∃ l1 : Array Std.I32 3#usize,
      u2rs.search.Search.aot_ok s li nn = ok (true, { s with aot_l := l1 }) ∧
      AotLow { s with aot_l := l1 } st.c a b pl := by
  obtain ⟨⟨res, s'⟩, hok, ⟨l1, hs'⟩, hlow, _, htrue⟩ :=
    wp_spec_to_exists (aot_ok_spec s occ st N a b li nn pl hinv hrel hpr
      hax1d haotc haotp hhd ha htl hb)
  have hr : res = true := htrue haot
  subst hr
  subst hs'
  exact ⟨l1, hok, hlow⟩

end Aot
end U2rs
