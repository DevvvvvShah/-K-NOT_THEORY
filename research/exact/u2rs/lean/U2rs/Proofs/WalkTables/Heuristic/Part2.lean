import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkHK
import U2rs.Proofs.WalkLeg
import U2rs.Proofs.WalkTables.Common
import U2rs.Proofs.WalkTables.BvTable
import U2rs.Proofs.WalkTables.Heuristic.Part1

/-! Part 2 of 3 of `U2rs.Proofs.WalkTables.Heuristic` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
namespace U2rs
namespace WalkTables
local macro "okinj " h:ident : tactic => `(tactic| first
  | (replace $h := Aeneas.Std.Result.ok_injective $h; subst $h)
  | (simp only [Bool.false_eq_true, ite_true, ite_false, ok.injEq] at $h:ident; subst $h)
  | (exfalso; simp at $h:ident; done))
local macro "stepd" : tactic => `(tactic| (step <;> first | assumption | omega | scalar_tac | simp_all))

/-- Goal 2a (`w_hv_le`): `w_hv` is a sound non-negative lower bound on the remaining steps `R - a`
along the gap walk `q` (combining `ent_dist_le`, `w_brow_spec`, `WalkLeg.legHalf_le`, and `bv_hk_bound`),
and changes only `gw.w_br` and `gw.w_brok` while preserving `BvTableOk`. -/
theorem w_hv_le (s : Srch) (q_i32 : Std.I32) (mask : Std.U32)
    (hBv : BvTableOk s) (R a : Nat) (q : Nat → Nat)
    (ha : a < R) (hq_eq : q_i32.val = (q a : Int)) (hq_lt : q a < 131072)
    (hmask_le : mask.val ≤ s.gw.w_full.val)
    (hpen_hd : q_i32 ≠ s.hd → 1 ≤ a)
    (hEnt_cur : ∀ x y z d, x.val = L42.cx (q a) → y.val = L42.cy (q a) → z.val = L42.cz (q a) →
      u2rs.gw3.Search.ent_dist s x y z = ok d → 0 ≤ d.val ∧ d.val ≤ (R - a : Int))
    (hD : ∀ i j t1 t2, a < t1 → t1 ≤ t2 → t2 ≤ R → i < s.gw.w_m.val → j < s.gw.w_m.val →
      q t1 = (s.gw.w_cell.val[i]!).val.toNat → q t2 = (s.gw.w_cell.val[j]!).val.toNat →
      L42.legD (s.gw.w_cell.val[j]!).val.toNat (wfMask s.gw.w_f (j / 16) (j % 16))
               (s.gw.w_cell.val[i]!).val.toNat (wfMask s.gw.w_f (i / 16) (i % 16)) ≤ t2 - t1)
    (hHalf : ∀ j t, a < t → t < R → j < s.gw.w_m.val → q t = (s.gw.w_cell.val[j]!).val.toNat →
      ∀ pen : Nat, pen ≤ 2 → (pen ≠ 0 → 1 ≤ a) →
      L42.mdist (q a) (q t) +
        (if (wfMask s.gw.w_f (j / 16) (j % 16) &&& L42.tw (q t) (q a) != 0) = true then 0 else pen) ≤
        t - a)
    (hE : ∀ i t, t ≤ R → i < s.gw.w_m.val → q t = (s.gw.w_cell.val[i]!).val.toNat →
      (s.gw.w_st.val[i]!).val ≤ (R - t : Int))
    (hrem_strict : ∀ o, (U2rs.WalkHK.rest s.gw.w_full.val mask.val).testBit o = true →
      ∃ t j, a < t ∧ t < R ∧ j < s.gw.w_m.val ∧ q t = (s.gw.w_cell.val[j]!).val.toNat ∧
        ((s.gw.w_cov.val[j]!).val).testBit o = true)
    {res : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w_hv s q_i32 mask = ok (res, s')) :
    s' = { s with gw := { s.gw with w_br := s'.gw.w_br, w_brok := s'.gw.w_brok } } ∧
    BvTableOk s' ∧ 0 ≤ res.val ∧ res.val ≤ (R - a : Int) := by
  unfold u2rs.gw3.Search.w_hv at hok
  obtain ⟨x, hx, hok⟩ := bind_eq_ok hok
  obtain ⟨y, hy, hok⟩ := bind_eq_ok hok
  obtain ⟨z, hz, hok⟩ := bind_eq_ok hok
  obtain ⟨h, hh, hok⟩ := bind_eq_ok hok
  have hxv : x.val = L42.cx (q a) := by
    have := ok_of_spec (Geometry.cx_spec q_i32 (by omega)) hx
    rw [show q_i32.val.toNat = q a by omega] at this
    exact this.1
  have hyv : y.val = L42.cy (q a) := by
    have := ok_of_spec (Geometry.cy_spec q_i32 (by omega)) hy
    rw [show q_i32.val.toNat = q a by omega] at this
    exact this.1
  have hzv : z.val = L42.cz (q a) := by
    have := ok_of_spec (Geometry.cz_spec q_i32 (by omega) (by omega)) hz
    rw [show q_i32.val.toNat = q a by omega] at this
    exact this.1
  obtain ⟨hh_nn, hh_le⟩ := hEnt_cur x y z h hxv hyv hzv hh
  by_cases hfull : mask = s.gw.w_full
  · simp only [hfull, ite_true] at hok
    replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨rfl, hBv, hh_nn, hh_le⟩
  · simp only [hfull, ite_false, lift, bind_ok] at hok
    set rem : Std.Usize := UScalar.cast .Usize (s.gw.w_full &&& ~~~ mask) with hrem_def
    have hrem_val : rem.val = U2rs.WalkHK.rest s.gw.w_full.val mask.val := by
      rw [hrem_def, u32_cast_usize_val, u32_and_not_eq_rest10 s.gw.w_full mask hBv.hfull]
    have hrem_le : rem.val ≤ s.gw.w_full.val := by
      rw [hrem_val]; exact U2rs.WalkHK.rest_le _ _
    obtain ⟨brok, hbrok, hok⟩ := bind_eq_ok hok
    obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
    try simp only [lift, bind_ok] at hok
    obtain ⟨penon, hpenon, hok⟩ := bind_eq_ok hok
    obtain ⟨br, hbr, hok⟩ := bind_eq_ok hok
    obtain ⟨best, hbest, hok⟩ := bind_eq_ok hok
    try simp only [lift, bind_ok] at hok
    have hbrok_eq : brok = s.gw.w_brok.val[rem.val]! := by
      have h64 := hBv.hfull
      rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize s.gw.w_brok rem ⦃ r => r = s.gw.w_brok.val[rem.val]'(by simp; omega) ⦄) hbrok,
        ← gb _ _ (by simp; omega)]
    have hs1_props : s1 = { s with gw := { s.gw with w_br := s1.gw.w_br, w_brok := s1.gw.w_brok } } ∧
        s1.gw.w_brok.val[rem.val]! = true ∧ BvTableOk s1 := by
      cases brok with
      | true =>
        okinj hs1
        exact ⟨rfl, hbrok_eq.symm, hBv⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hs1
        exact w_brow_spec s rem hBv hrem_le hs1
    obtain ⟨hs1_eq, hs1_brok, hBv1⟩ := hs1_props
    have hbr_eq : br = s1.gw.w_br.val[rem.val]! := by
      have hfull1 : s1.gw.w_full = s.gw.w_full := by rw [hs1_eq]
      have hlt_br : rem.val < s1.gw.w_br.val.length := lt_of_le_of_lt (hfull1 ▸ hrem_le) hBv1.hbr_len
      have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array Std.I16 16#usize) 4#usize))
          s1.gw.w_br rem ⦃ r => r = s1.gw.w_br.val[rem.val]'hlt_br ⦄ := by
        step; all_goals (try simp only [alloc.vec.Vec.length]); all_goals omega
      rw [ok_of_spec hs hbr, ← gb _ _ hlt_br]
    have hpen_cases : (penon = 0#i16 ∨ penon = 2#i16) ∧ (penon.val.toNat ≤ 2) ∧ (penon.val.toNat ≠ 0 → 1 ≤ a) := by
      by_cases hne : q_i32 != s1.hd
      · simp only [hne, ite_true] at hpenon; replace hpenon := Aeneas.Std.Result.ok_injective hpenon; subst hpenon
        have hne' : q_i32 ≠ s.hd := by rw [show s.hd = s1.hd by rw [hs1_eq]]; exact bne_iff_ne.mp hne
        exact ⟨Or.inr rfl, by decide, fun _ => hpen_hd hne'⟩
      · simp only [hne, Bool.false_eq_true, ite_false] at hpenon; replace hpenon := Aeneas.Std.Result.ok_injective hpenon; subst hpenon
        exact ⟨Or.inl rfl, by decide, fun h0 => absurd rfl h0⟩
    have hxb : -32768 ≤ x.val ∧ x.val ≤ 32767 := by rw [hxv]; try unfold L42.cx; omega
    have hyb : -32768 ≤ y.val ∧ y.val ≤ 32767 := by rw [hyv]; try unfold L42.cy; omega
    have hzb : -32768 ≤ z.val ∧ z.val ≤ 32767 := by rw [hzv]; try unfold L42.cz; omega
    obtain ⟨_, hbest_all⟩ := w_hv_loop0_spec s1.gw.w_x s1.gw.w_y s1.gw.w_z s1.gw.w_f
      s1.gw.w_nv hBv1.hnv_le (IScalar.cast .I16 x) (IScalar.cast .I16 y) (IScalar.cast .I16 z)
      penon br u2rs.gw3.WINF hpen_cases.1 hBv1.hwf_bit hbest
    -- Show `best.val ≤ R - a` by either `rem = 0` (impossible? Wait: if `rem = 0`, `b1` could be `WINF`,
    -- except `mask ≠ w_full` and `mask ≤ w_full` implies `rem ≠ 0` whenever `mask ⊆ w_full`!)
    -- Notice: if `rem = 0`, `hrem_strict` is vacuously true, so handle `rem ≠ 0` directly:
    have hrem_ne0 : rem.val ≠ 0 := by
      intro h0
      apply hfull
      apply UScalar.eq_of_val_eq
      apply Nat.eq_of_testBit_eq
      intro k
      have hk := congrArg (fun n => n.testBit k) h0
      rw [hrem_val, U2rs.WalkHK.testBit_rest, Nat.zero_testBit] at hk
      -- Since `mask ≤ w_full` and `w_full = 2^k - 1` (Wait: if `mask` has a bit outside `w_full`, `hfull` could differ;
      -- actually `rem = 0` means `w_full ⊆ mask`; since `mask ≤ w_full`, `w_full = mask`!)
      have hle_bits : s.gw.w_full.val ≤ mask.val := by
        apply Nat.le_of_testBit
        intro i hi
        have hi' := congrArg (fun n => n.testBit i) h0
        rw [hrem_val, U2rs.WalkHK.testBit_rest, Nat.zero_testBit, hi, Bool.true_and] at hi'
        cases hm : mask.val.testBit i
        · rw [hm] at hi'; exact absurd hi' (by decide)
        · rfl
      have heq : mask.val = s.gw.w_full.val := by omega
      rw [heq]
    -- Pick the FIRST index `t > a` (`a < t < R`) where `q t` hits a site `j` covering part of `rem`
    have hex_o : ∃ o, rem.val.testBit o = true := by
      refine Classical.byContradiction fun hno => hrem_ne0 ?_
      apply Nat.eq_of_testBit_eq; intro o; simp only [Nat.zero_testBit]
      cases hb : rem.val.testBit o
      · rfl
      · exact absurd ⟨o, hb⟩ hno
    obtain ⟨o0, ho0⟩ := hex_o
    have hP : ∃ n, ∃ j, a + 1 + n < R ∧ j < s.gw.w_m.val ∧
        q (a + 1 + n) = (s.gw.w_cell.val[j]!).val.toNat ∧
        rem.val &&& (s.gw.w_cov.val[j]!).val ≠ 0 := by
      obtain ⟨t, j, ht1, ht2, hj, hqt, hcov⟩ := hrem_strict o0 (by rw [← hrem_val]; exact ho0)
      refine ⟨t - (a + 1), j, by omega, hj, by rw [show a + 1 + (t - (a + 1)) = t by omega]; exact hqt, ?_⟩
      intro h0
      have := congrArg (fun x => Nat.testBit x o0) h0
      try dsimp only at this
      rw [Nat.testBit_and, ho0, hcov, Nat.zero_testBit] at this
      exact Bool.noConfusion this
    classical
    let n := Nat.find hP
    obtain ⟨j, hnt, hj, hqj, hrcj⟩ := Nat.find_spec hP
    have hmin : ∀ n' < n, ¬ ∃ j', a + 1 + n' < R ∧ j' < s.gw.w_m.val ∧
        q (a + 1 + n') = (s.gw.w_cell.val[j']!).val.toNat ∧
        rem.val &&& (s.gw.w_cov.val[j']!).val ≠ 0 := fun n' h => Nat.find_min hP h
    have hcov_rest : ∀ o', (U2rs.WalkHK.rest rem.val (s.gw.w_cov.val[j]!).val).testBit o' = true →
        U2rs.WalkHK.Meets s.gw.w_m.val R (fun i => (s.gw.w_cell.val[i]!).val.toNat)
          (fun i => (s.gw.w_cov.val[i]!).val) q (a + 1 + n) o' := by
      intro o' ho'
      rw [U2rs.WalkHK.testBit_rest] at ho'
      have ho'r : rem.val.testBit o' = true := by rw [Bool.and_eq_true] at ho'; exact ho'.1
      obtain ⟨t, j', ht1, ht2, hj', hqt, hcov'⟩ := hrem_strict o' (by rw [← hrem_val]; exact ho'r)
      refine ⟨t, j', ?_, by omega, hj', hqt, hcov'⟩
      refine Classical.byContradiction fun hlt => ?_
      refine hmin (t - (a + 1)) (by omega) ⟨j', by omega, hj',
        by rw [show a + 1 + (t - (a + 1)) = t by omega]; exact hqt, ?_⟩
      intro h0
      have := congrArg (fun x => Nat.testBit x o') h0
      try dsimp only at this
      rw [Nat.testBit_and, ho'r, hcov', Nat.zero_testBit] at this
      exact Bool.noConfusion this
    have hbv_bound := bv_hk_bound s hBv R (a + 1) q
      (fun i j t1 t2 h1 => hD i j t1 t2 (by omega)) hE
      (U2rs.WalkHK.rest rem.val (s.gw.w_cov.val[j]!).val) j (a + 1 + n)
      (by omega) (le_trans (U2rs.WalkHK.rest_le _ _) hrem_le) hj (by omega) hqj hcov_rest
    have hbr_j : ((br.val[j / 16]!).val[j % 16]!).val ≤ (R - (a + 1 + n) : Int) := by
      rw [hbr_eq, hBv1.hbrok rem.val (by rw [hs1_eq]; exact hrem_le) hs1_brok j
        (by rw [hs1_eq]; exact hj) (by rw [hs1_eq]; exact hrcj)]
      rw [hs1_eq]
      exact hbv_bound
    have hleg := hHalf j (a + 1 + n) (by omega) hnt hj hqj penon.val.toNat hpen_cases.2.1 hpen_cases.2.2
    have hpen_eq : (penon.val.toNat : Int) = penon.val := by
      rcases hpen_cases.1 with rfl | rfl <;> decide
    have hbest_j := hbest_all (j / 16) (by have h1 := hBv1.hnv_cov; have h2 : s1.gw.w_m.val = s.gw.w_m.val := (by rw [hs1_eq]); exact Nat.div_lt_of_lt_mul (by omega))
      (j % 16) (by omega) (q (a + 1 + n)) (q a)
      (by rw [hqj]; have := hBv.hcell_rng j hj; omega) hq_lt
      (by rw [hs1_eq, hqj]; exact (hBv.hcoords j hj).1)
      (by rw [hs1_eq, hqj]; exact (hBv.hcoords j hj).2.1)
      (by rw [hs1_eq, hqj]; exact (hBv.hcoords j hj).2.2)
      (by rw [i32_cast_i16_val x hxb.1 hxb.2, hxv])
      (by rw [i32_cast_i16_val y hyb.1 hyb.2, hyv])
      (by rw [i32_cast_i16_val z hzb.1 hzb.2, hzv])
    rw [hs1_eq] at hbest_j
    have hbest_le : best.val ≤ (R - a : Int) := by
      by_cases htw : (wfMask s.gw.w_f (j / 16) (j % 16) &&& L42.tw (q (a + 1 + n)) (q a) != 0) = true
      · rw [if_pos htw] at hbest_j hleg; omega
      · rw [if_neg htw] at hbest_j hleg; omega
    have hcast := i16_cast_i32_val best
    by_cases hgt : IScalar.cast .I32 best > h
    · simp only [hgt, ite_true] at hok
      replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      have hgt' : h.val < (IScalar.cast .I32 best).val := hgt
      exact ⟨hs1_eq, hBv1, by omega, by omega⟩
    · simp only [hgt, Bool.false_eq_true, ite_false] at hok
      replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      exact ⟨hs1_eq, hBv1, hh_nn, hh_le⟩

theorem w_h_loop0_spec (wm : Std.Usize) (wx wy wz : Array (Array Std.I16 16#usize) 4#usize)
    (wst : Array Std.I32 64#usize) (x y z : Std.I32) (v0 : Array Std.I32 64#usize)
    (hm : wm.val ≤ 64) {v1 : Array Std.I32 64#usize}
    (hok : u2rs.gw3.Search.w_h_loop0 wm wx wy wz wst x y z v0 0#usize = ok v1) :
    ∀ i < wm.val, (v1.val[i]!).val =
      |x.val - ((wx.val[i / 16]!).val[i % 16]!).val| +
      |y.val - ((wy.val[i / 16]!).val[i % 16]!).val| +
      |z.val - ((wz.val[i / 16]!).val[i % 16]!).val| +
      (wst.val[i]!).val := by
  unfold u2rs.gw3.Search.w_h_loop0 at hok
  refine loop_ok_inv
    _
    (fun p => p.2.val ≤ wm.val ∧ ∀ i < p.2.val, (p.1.val[i]!).val =
      |x.val - ((wx.val[i / 16]!).val[i % 16]!).val| +
      |y.val - ((wy.val[i / 16]!).val[i % 16]!).val| +
      |z.val - ((wz.val[i / 16]!).val[i % 16]!).val| +
      (wst.val[i]!).val)
    (fun r => ∀ i < wm.val, (r.val[i]!).val =
      |x.val - ((wx.val[i / 16]!).val[i % 16]!).val| +
      |y.val - ((wy.val[i / 16]!).val[i % 16]!).val| +
      |z.val - ((wz.val[i / 16]!).val[i % 16]!).val| +
      (wst.val[i]!).val)
    ?_ (v0, 0#usize) v1 ⟨by simp, fun _ h => by simp at h⟩ hok
  rintro ⟨v, i1⟩ cf ⟨hle, hinv⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.w_h_loop0.body at hbody
  by_cases hlt : i1 < wm
  · simp only [hlt, ite_true] at hbody
    have hlt' : i1.val < wm.val := by scalar_tac
    obtain ⟨i2, hi2, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨a4, ha4, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i4, hi4, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨i6, hi6, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i7, hi7, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a5, ha5, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i9, hi9, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨i11, hi11, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i12, hi12, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i13, hi13, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a6, ha6, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i15, hi15, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨i17, hi17, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i18, hi18, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i19, hi19, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i20, hi20, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i21, hi21, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a7, ha7, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i22, hi22, hbody⟩ := bind_eq_ok hbody
    first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
    have hi2v : i2.val = i1.val / 16 := usize_shr_4_eq_ok i1 i2 (by omega) hi2
    have hmod : (i1 &&& 15#usize).val = i1.val % 16 := usize_and_15_val i1
    have hread : ∀ (arr : Array (Array Std.I16 16#usize) 4#usize) (ar : Array Std.I16 16#usize) (val : Std.I16),
        Array.index_usize arr i2 = ok ar → Array.index_usize ar (i1 &&& 15#usize) = ok val →
        val = (arr.val[i1.val / 16]!).val[i1.val % 16]! := by
      intro arr ar val h1 h2
      have h1e : ar = arr.val[i1.val / 16]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize arr i2 ⦃ r => r = arr.val[i2.val]'(by simp; omega) ⦄) h1,
          ← gb _ _ (by simp; omega), hi2v]
      have hlt16 : (i1 &&& 15#usize).val < ar.val.length := by
        rw [hmod, ar.property]; exact Nat.mod_lt _ (by decide)
      rw [ok_of_spec (Aeneas.Std.Array.index_usize_spec ar (i1 &&& 15#usize) hlt16) h2,
        ← gb _ _ hlt16, hmod, h1e]
    have hi4e := hread wx a4 i4 ha4 hi4
    have hi9e := hread wy a5 i9 ha5 hi9
    have hi15e := hread wz a6 i15 ha6 hi15
    have hi20e : i20 = wst.val[i1.val]! := by
      rw [ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.index_usize wst i1 ⦃ r => r = wst.val[i1.val]'(by simp; omega) ⦄) hi20, ← gb _ _ (by simp; omega)]
    have i32_sub_ok : ∀ (p q r : Std.I32), p - q = ok r → r.val = p.val - q.val := by
      intro p q r hsub
      by_cases hb : IScalar.inBounds .I32 (p.val - q.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p - q = ok w := hw; rw [this] at hsub; replace hsub := Aeneas.Std.Result.ok_injective hsub; subst hsub; exact hwv
      · have : p - q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hsub; simp at hsub
    have i32_add_ok : ∀ (p q r : Std.I32), p + q = ok r → r.val = p.val + q.val := by
      intro p q r hadd
      by_cases hb : IScalar.inBounds .I32 (p.val + q.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p + q = ok w := hw; rw [this] at hadd; replace hadd := Aeneas.Std.Result.ok_injective hadd; subst hadd; exact hwv
      · have : p + q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hadd; simp at hadd
    have hi6v := i32_sub_ok _ _ _ hi6
    have hi11v := i32_sub_ok _ _ _ hi11
    have hi17v := i32_sub_ok _ _ _ hi17
    have hi7v := i32_abs_eq_ok hi7
    have hi12v := i32_abs_eq_ok hi12
    have hi18v := i32_abs_eq_ok hi18
    have hi13v := i32_add_ok _ _ _ hi13
    have hi19v := i32_add_ok _ _ _ hi19
    have hi21v := i32_add_ok _ _ _ hi21
    have ha7e : a7 = v.set i1 i21 := (ok_of_spec (Aeneas.Std.Array.update_spec v i1 i21 (by simp; omega)) ha7 :)
    have hi22v : i22.val = i1.val + 1 := by
      have := UScalar.add_equiv i1 1#usize; rw [hi22] at this; exact this.2.1
    try dsimp only
    refine ⟨by omega, fun idx hidx => ?_⟩
    rw [ha7e, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
    by_cases hidx_eq : idx = i1.val
    · subst hidx_eq
      rw [if_pos rfl, hi21v, hi19v, hi13v, hi7v, hi12v, hi18v, hi6v, hi11v, hi17v,
        i16_cast_i32_val, i16_cast_i32_val, i16_cast_i32_val, hi4e, hi9e, hi15e, hi20e]
    · rw [if_neg hidx_eq]; exact hinv idx (by omega)
  · simp only [hlt, Bool.false_eq_true, ite_false] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
    have heq : i1.val = wm.val := by scalar_tac
    rw [← heq]; exact hinv

theorem w_h_loop1_loop0_spec (v : Array Std.I32 64#usize) (b0 : Std.U64) (mn0 : Std.I32)
    {mn1 : Std.I32} (hok : u2rs.gw3.Search.w_h_loop1_loop0 v b0 mn0 = ok mn1) :
    mn1.val ≤ mn0.val ∧ ∀ i < 64, b0.bv.getLsbD i = true → mn1.val ≤ (v.val[i]!).val := by
  unfold u2rs.gw3.Search.w_h_loop1_loop0 at hok
  refine loop_ok_inv
    _
    (fun p => p.2.val ≤ mn0.val ∧
      ∀ i < 64, b0.bv.getLsbD i = true → p.1.bv.getLsbD i = false → p.2.val ≤ (v.val[i]!).val)
    (fun r => r.val ≤ mn0.val ∧ ∀ i < 64, b0.bv.getLsbD i = true → r.val ≤ (v.val[i]!).val)
    ?_ (b0, mn0) mn1 ⟨le_refl _, fun _ _ h1 h2 => by rw [h1] at h2; cases h2⟩ hok
  rintro ⟨b, mn⟩ cf ⟨hmn_le, hinv⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.w_h_loop1_loop0.body at hbody
  by_cases hnz : b != 0#u64
  · simp only [hnz, ite_true] at hbody
    have hne : b.val ≠ 0 := by
      have := bne_iff_ne.mp hnz; intro h0; exact this (UScalar.eq_of_val_eq h0)
    obtain ⟨n, hn, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨b_sub, hb_sub, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨v_n, hv_n, hbody⟩ := bind_eq_ok hbody
    obtain ⟨n', hn', htz_nz, _⟩ := StdSpecs.u64_trailing_zeros_spec b
    rw [hn'] at hn; replace hn := Aeneas.Std.Result.ok_injective hn; subst hn
    obtain ⟨hn_lt, hn_bit, hn_low⟩ := htz_nz hne
    have hnv : (UScalar.cast UScalarTy.Usize n').val = n'.val := u32_cast_usize_val n'
    have hb_sub_v : b_sub.val = b.val - 1 :=
      by
        have := UScalar.sub_equiv b 1#u64; rw [hb_sub] at this
        have h2 := this.2.1
        have : (1#u64).val = 1 := rfl
        omega
    have hvn_eq : v_n = v.val[n'.val]! := by
      rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize v (UScalar.cast .Usize n')
          ⦃ r => r = v.val[(UScalar.cast .Usize n').val]'(by simp; omega) ⦄) hv_n,
        ← gb _ _ (by simp; omega), hnv]
    obtain ⟨_, hbits_hi⟩ := u64_clear_lsb b b_sub n' hne hb_sub_v hn_lt hn_bit hn_low
    have hstep_inv : ∀ mn' : Std.I32, mn'.val ≤ mn.val → mn'.val ≤ (v.val[n'.val]!).val →
        mn'.val ≤ mn0.val ∧
        ∀ i < 64, b0.bv.getLsbD i = true → (b &&& b_sub).bv.getLsbD i = false → mn'.val ≤ (v.val[i]!).val := by
      intro mn' h1 h2
      try dsimp only
      refine ⟨by omega, fun i hi hb0i hnew_f => ?_⟩
      by_cases hin : i = n'.val
      · subst hin; exact h2
      · by_cases hlt_n : i < n'.val
        · exact le_trans h1 (hinv i hi hb0i (hn_low i hlt_n))
        · rw [hbits_hi i (by omega)] at hnew_f
          exact le_trans h1 (hinv i hi hb0i hnew_f)
    try (obtain ⟨i3', hi3', hbody⟩ := bind_eq_ok hbody
         rw [hv_n] at hi3'; replace hi3' := Aeneas.Std.Result.ok_injective hi3'; subst hi3')
    by_cases hlt_mn : v_n < mn
    · rw [if_pos hlt_mn] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
      have hlt' : v_n.val < mn.val := by scalar_tac
      exact hstep_inv v_n (by omega) (by rw [hvn_eq])
    · rw [if_neg hlt_mn] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
      have hge' : mn.val ≤ v_n.val := by scalar_tac
      exact hstep_inv mn (le_refl _) (by rw [← hvn_eq]; exact hge')
  · simp only [hnz, Bool.false_eq_true, ite_false] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
    have hb0_eq : b = 0#u64 := by by_contra hc; exact hnz (bne_iff_ne.mpr hc)
    subst hb0_eq
    exact ⟨hmn_le, fun i hi h => hinv i hi h (by simp)⟩

end WalkTables
end U2rs
