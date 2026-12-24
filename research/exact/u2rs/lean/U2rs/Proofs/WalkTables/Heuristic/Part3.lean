import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkHK
import U2rs.Proofs.WalkLeg
import U2rs.Proofs.WalkTables.Common
import U2rs.Proofs.WalkTables.BvTable
import U2rs.Proofs.WalkTables.Heuristic.Part2

/-! Part 3 of 3 of `U2rs.Proofs.WalkTables.Heuristic` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
namespace U2rs
namespace WalkTables
local macro "okinj " h:ident : tactic => `(tactic| first
  | (replace $h := Aeneas.Std.Result.ok_injective $h; subst $h)
  | (simp only [Bool.false_eq_true, ite_true, ite_false, ok.injEq] at $h:ident; subst $h)
  | (exfalso; simp at $h:ident; done))
local macro "stepd" : tactic => `(tactic| (step <;> first | assumption | omega | scalar_tac | simp_all))

/-- the scalar branch of `w_h` (fewer than two kept obligations): no Held-Karp tables are needed -/
theorem w_h_scalar_le (s : Srch) (q_i32 : Std.I32) (mask : Std.U32)
    (hm : s.gw.w_m.val ≤ 64) (hk : s.gw.w_k.val ≤ 10)
    (hcell_rng : ∀ j < s.gw.w_m.val, 0 ≤ (s.gw.w_cell.val[j]!).val ∧ (s.gw.w_cell.val[j]!).val < 131072)
    (hcoords : ∀ j < s.gw.w_m.val,
      ((s.gw.w_x.val[j / 16]!).val[j % 16]!).val = L42.cx (s.gw.w_cell.val[j]!).val.toNat ∧
      ((s.gw.w_y.val[j / 16]!).val[j % 16]!).val = L42.cy (s.gw.w_cell.val[j]!).val.toNat ∧
      ((s.gw.w_z.val[j / 16]!).val[j % 16]!).val = L42.cz (s.gw.w_cell.val[j]!).val.toNat)
    (hdp : s.gw.w_hdp = false) (R a : Nat) (q : Nat → Nat)
    (ha : a < R) (hq_eq : q_i32.val = (q a : Int)) (hq_lt : q a < 131072) (htl_lt : q R < 131072)
    (htx : s.gw.w_tx.val = L42.cx (q R)) (hty : s.gw.w_ty.val = L42.cy (q R))
    (htz : s.gw.w_tz.val = L42.cz (q R))
    (hmd_end : (L42.mdist (q a) (q R) : Int) ≤ (R - a : Int))
    (hmd_step : ∀ t, a ≤ t → t < R → (L42.mdist (q a) (q t) : Int) ≤ (t - a : Int))
    (hE : ∀ i t, a ≤ t → t < R → i < s.gw.w_m.val → q t = (s.gw.w_cell.val[i]!).val.toNat →
      (s.gw.w_st.val[i]!).val ≤ (R - t : Int))
    (hob_unmet : ∀ o < s.gw.w_k.val, mask.val.testBit o = false →
      ∃ t j, a ≤ t ∧ t < R ∧ j < s.gw.w_m.val ∧ q t = (s.gw.w_cell.val[j]!).val.toNat ∧
        (s.gw.w_ob.val[o]!).bv.getLsbD j = true)
    {res : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w_h s q_i32 mask = ok (res, s')) :
    s' = s ∧ 0 ≤ res.val ∧ res.val ≤ (R - a : Int) := by
  unfold u2rs.gw3.Search.w_h at hok
  simp only [hdp, Bool.false_eq_true, ite_false] at hok
  obtain ⟨x, hx, hok⟩ := bind_eq_ok hok
  obtain ⟨y, hy, hok⟩ := bind_eq_ok hok
  obtain ⟨z, hz, hok⟩ := bind_eq_ok hok
  obtain ⟨i, hi, hok⟩ := bind_eq_ok hok
  obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
  obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok
  obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
  obtain ⟨i4, hi4, hok⟩ := bind_eq_ok hok
  obtain ⟨i5, hi5, hok⟩ := bind_eq_ok hok
  obtain ⟨i6, hi6, hok⟩ := bind_eq_ok hok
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
  have i32_sub_ok : ∀ (p r1 r2 : Std.I32), p - r1 = ok r2 → r2.val = p.val - r1.val := by
    intro p r1 r2 hsub
    by_cases hb : IScalar.inBounds .I32 (p.val - r1.val)
    · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
      have : p - r1 = ok w := hw; rw [this] at hsub; replace hsub := Aeneas.Std.Result.ok_injective hsub; subst hsub; exact hwv
    · have : p - r1 = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hsub; simp at hsub
  have i32_add_ok : ∀ (p r1 r2 : Std.I32), p + r1 = ok r2 → r2.val = p.val + r1.val := by
    intro p r1 r2 hadd
    by_cases hb : IScalar.inBounds .I32 (p.val + r1.val)
    · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
      have : p + r1 = ok w := hw; rw [this] at hadd; replace hadd := Aeneas.Std.Result.ok_injective hadd; subst hadd; exact hwv
    · have : p + r1 = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hadd; simp at hadd
  have hh_val : h.val = (L42.mdist (q a) (q R) : Int) := by
    rw [i32_add_ok _ _ _ hh, i32_add_ok _ _ _ hi4, i32_abs_eq_ok hi1, i32_abs_eq_ok hi3,
      i32_abs_eq_ok hi6, i32_sub_ok _ _ _ hi, i32_sub_ok _ _ _ hi2, i32_sub_ok _ _ _ hi5,
      hxv, hyv, hzv, htx, hty, htz, mdist_eq_abs_coords hq_lt htl_lt]
  by_cases hfull : mask = s.gw.w_full
  · simp only [hfull, ite_true] at hok
    replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨rfl, by omega, by omega⟩
  · simp only [hfull, ite_false] at hok
    obtain ⟨v1, hv1, hok⟩ := bind_eq_ok hok
    obtain ⟨h1, hh1, hok⟩ := bind_eq_ok hok
    replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    have hv1_spec := w_h_loop0_spec s.gw.w_m s.gw.w_x s.gw.w_y s.gw.w_z s.gw.w_st x y z _ hm hv1
    have hh1_bounds : 0 ≤ h1.val ∧ h1.val ≤ (R - a : Int) := by
      unfold u2rs.gw3.Search.w_h_loop1 at hh1
      refine loop_ok_inv
        _
        (fun p => p.2.val ≤ s.gw.w_k.val ∧ 0 ≤ p.1.val ∧ p.1.val ≤ (R - a : Int))
        (fun r => 0 ≤ r.val ∧ r.val ≤ (R - a : Int))
        ?_ (h, 0#usize) h1 ⟨by simp, by show 0 ≤ h.val; omega, by show h.val ≤ (R - a : Int); omega⟩ hh1
      rintro ⟨hc, o⟩ cf ⟨hole, hcnn, hcle⟩ hbody
      try dsimp only at *
      unfold u2rs.gw3.Search.w_h_loop1.body at hbody
      by_cases holt : o < s.gw.w_k
      · simp only [holt, ite_true] at hbody
        have holt' : o.val < s.gw.w_k.val := by scalar_tac
        obtain ⟨sh, hsh, hbody⟩ := bind_eq_ok hbody
        try simp only [lift, bind_ok] at hbody
        have hk6 := hk
        have hshv : sh.val = mask.val / 2 ^ o.val := by
          have hs : mask >>> o ⦃ r => r.val = mask.val / 2 ^ o.val ⦄ := by
            step*; all_goals first | scalar_tac | (try rw [Nat.shiftRight_eq_div_pow]; omega)
          exact (ok_of_spec hs hsh :)
        by_cases hbit0 : (sh &&& 1#u32) = 0#u32
        · simp only [hbit0, ite_true] at hbody
          obtain ⟨b, hb, hbody⟩ := bind_eq_ok hbody
          obtain ⟨mn0, _, hbody⟩ := bind_eq_ok hbody
          obtain ⟨mn1, hmn1, hbody⟩ := bind_eq_ok hbody
          obtain ⟨h2, hh2, hbody⟩ := bind_eq_ok hbody
          obtain ⟨o1, ho1, hbody⟩ := bind_eq_ok hbody
          first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
          have hbit_f : mask.val.testBit o.val = false := by
            have hv : (sh &&& 1#u32).val = sh.val % 2 := by
              show (sh &&& 1#u32).bv.toNat = _
              rw [UScalar.bv_and, BitVec.toNat_and]
              have h1 : (1#u32).bv.toNat = 1 := rfl
              rw [h1]; simpa using Nat.and_two_pow_sub_one_eq_mod sh.val 1
            have h0 : sh.val % 2 = 0 := by rw [← hv, hbit0]; rfl
            rw [Nat.testBit_eq_decide_div_mod_eq, ← hshv, h0]; rfl
          have hb_eq : b = s.gw.w_ob.val[o.val]! := by
            rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize s.gw.w_ob o ⦃ r => r = s.gw.w_ob.val[o.val]'(by simp; omega) ⦄) hb,
              ← gb _ _ (by simp; omega)]
          obtain ⟨t, j, ht1, ht2, hj, hqt, hob_j⟩ := hob_unmet o.val holt' hbit_f
          obtain ⟨_, hmn1_all⟩ := w_h_loop1_loop0_spec v1 b mn0 hmn1
          have hmn1_j := hmn1_all j (by have := hm; omega) (by rw [hb_eq]; exact hob_j)
          have hv1_j := hv1_spec j hj
          obtain ⟨hcxj, hcyj, hczj⟩ := hcoords j hj
          rw [hxv, hyv, hzv, hcxj, hcyj, hczj, ← hqt, ← mdist_eq_abs_coords hq_lt (by rw [hqt]; have := hcell_rng j hj; omega)] at hv1_j
          have hmd_t := hmd_step t ht1 ht2
          have hE_t := hE j t ht1 ht2 hj hqt
          have hmn1_le : mn1.val ≤ (R - a : Int) := by omega
          have ho1v : o1.val = o.val + 1 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : o + 1#usize ⦃ r => r.val = o.val + 1 ⦄) ho1 :)
          by_cases hgt : mn1 > hc
          · simp only [hgt, ite_true] at hh2; replace hh2 := Aeneas.Std.Result.ok_injective hh2; subst hh2
            have hgt' : hc.val < mn1.val := by scalar_tac
            try dsimp only
            exact ⟨by omega, by omega, hmn1_le⟩
          · simp only [hgt, Bool.false_eq_true, ite_false] at hh2; replace hh2 := Aeneas.Std.Result.ok_injective hh2; subst hh2
            try dsimp only
            exact ⟨by omega, hcnn, hcle⟩
        · simp only [hbit0, ite_false] at hbody
          obtain ⟨o1, ho1, hbody⟩ := bind_eq_ok hbody
          first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
          have ho1v : o1.val = o.val + 1 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : o + 1#usize ⦃ r => r.val = o.val + 1 ⦄) ho1 :)
          try dsimp only
          exact ⟨by omega, hcnn, hcle⟩
      · simp only [holt, Bool.false_eq_true, ite_false] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
        exact ⟨hcnn, hcle⟩
    exact ⟨rfl, hh1_bounds.1, hh1_bounds.2⟩

/-- Goal 2b (`w_h_le`): `w_h` returns a non-negative lower bound on `R - a` for both `w_hdp = true`
(`w_hv_le`) and `w_hdp = false` (scalar heuristic), preserving `BvTableOk`. -/
theorem w_h_le (s : Srch) (q_i32 : Std.I32) (mask : Std.U32)
    (hBv : BvTableOk s) (R a : Nat) (q : Nat → Nat)
    (ha : a < R) (hq_eq : q_i32.val = (q a : Int)) (hq_lt : q a < 131072) (htl_lt : q R < 131072)
    (hmask_le : mask.val ≤ s.gw.w_full.val)
    (htx : s.gw.w_tx.val = L42.cx (q R)) (hty : s.gw.w_ty.val = L42.cy (q R))
    (htz : s.gw.w_tz.val = L42.cz (q R))
    (hmd_end : (L42.mdist (q a) (q R) : Int) ≤ (R - a : Int))
    (hmd_step : ∀ t, a ≤ t → t < R → (L42.mdist (q a) (q t) : Int) ≤ (t - a : Int))
    (hpen_hd : q_i32 ≠ s.hd → 1 ≤ a)
    (hEnt_cur : ∀ x y z d, x.val = L42.cx (q a) → y.val = L42.cy (q a) → z.val = L42.cz (q a) →
      u2rs.gw3.Search.ent_dist s x y z = ok d → 0 ≤ d.val ∧ d.val ≤ (R - a : Int))
    (hD : ∀ i j t1 t2, t1 ≤ t2 → t2 ≤ R → i < s.gw.w_m.val → j < s.gw.w_m.val →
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
    (hob_unmet : ∀ o < s.gw.w_k.val, mask.val.testBit o = false →
      ∃ t j, a ≤ t ∧ t < R ∧ j < s.gw.w_m.val ∧ q t = (s.gw.w_cell.val[j]!).val.toNat ∧
        (s.gw.w_ob.val[o]!).bv.getLsbD j = true)
    {res : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w_h s q_i32 mask = ok (res, s')) :
    s' = { s with gw := { s.gw with w_br := s'.gw.w_br, w_brok := s'.gw.w_brok } } ∧
    BvTableOk s' ∧ 0 ≤ res.val ∧ res.val ≤ (R - a : Int) := by
  unfold u2rs.gw3.Search.w_h at hok
  cases hdp : s.gw.w_hdp with
  | true =>
    try simp only [hdp, ite_true] at hok
    exact w_hv_le s q_i32 mask hBv R a q ha hq_eq hq_lt hmask_le hpen_hd hEnt_cur
      (fun i j t1 t2 _ => hD i j t1 t2) hHalf hE hrem_strict hok
  | false =>
    obtain ⟨e, h1, h2⟩ := w_h_scalar_le s q_i32 mask hBv.hm hBv.hk hBv.hcell_rng hBv.hcoords hdp R a q ha hq_eq
      hq_lt htl_lt htx hty htz hmd_end hmd_step (fun i t _ h => hE i t (by omega)) hob_unmet hok
    subst e
    exact ⟨rfl, hBv, h1, h2⟩

/-- Cache invariant for `w_hc` (`ghh` table): every entry matching the current 24-bit epoch
`gh_ep & 0xffffff` stores a value between `Lo r` and `Bound r m2`
(where `key = r * 1024 + m2`, `r < 131072`, `m2 < 1024`). -/
def HcCacheOk (s : Srch) (Lo : Nat → Int) (Bound : Nat → Nat → Int) : Prop :=
  ∀ idx < s.gw.ghh.val.length,
    let e := (s.gw.ghh.val[idx]!).val
    e / 2 ^ 40 = s.gw.gh_ep.val &&& 16777215 →
    let key := (e / 2 ^ 8) % 2 ^ 32
    key < 131072 * 1024 →
    Lo (key / 1024) ≤ (e % 256 : Int) ∧ (e % 256 : Int) ≤ Bound (key / 1024) (key % 1024)

theorem pack_ghh_fields {ep key hv : Nat} (hep : ep < 2 ^ 24) (hkey : key < 2 ^ 32) (hhv : hv < 2 ^ 8) :
    let e := (ep <<< 40) ||| (key <<< 8) ||| hv
    e < 2 ^ 64 ∧ e / 2 ^ 40 = ep ∧ (e / 2 ^ 8) % 2 ^ 32 = key ∧ e % 256 = hv := by
  intro e
  have he_lt : e < 2 ^ 64 := by
    refine Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) (by omega)
    · rw [Nat.shiftLeft_eq]; omega
    · rw [Nat.shiftLeft_eq]; omega
  refine ⟨he_lt, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro j
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    have h1 : ¬ (40 ≤ 40 + j) → False := fun h => h (by omega)
    have h2 : key.testBit (40 + j - 8) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hkey (Nat.pow_le_pow_right (by omega) (by omega)))
    have h3 : hv.testBit (40 + j) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hhv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h2, h3]
  · apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hj : j < 32
    · have h1 : ¬ (40 ≤ 8 + j) := by omega
      have h3 : hv.testBit (8 + j) = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hhv (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hj, h1, h3]
    · have h2 : key.testBit j = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hkey (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hj, h2]
  · apply Nat.eq_of_testBit_eq; intro j
    have h256 : (256 : Nat) = 2 ^ 8 := by norm_num
    rw [h256, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hj : j < 8
    · have h1 : ¬ (40 ≤ j) := by omega
      have h2 : ¬ (8 ≤ j) := by omega
      simp [hj, h1, h2]
    · have h3 : hv.testBit j = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hhv (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hj, h3]

private theorem u64_shl40_ok {x y : Std.U64} (h : x <<< 40#i32 = ok y) :
    y.val = (x.val * 2 ^ 40) % 2 ^ 64 := by
  have hs : x <<< 40#i32 ⦃ y => y.val = (x.val * 2 ^ 40) % 2 ^ 64 ⦄ := by
    step; simp [*, Nat.shiftLeft_eq, U64.size, U64.numBits]
  exact (ok_of_spec hs h :)

private theorem u64_shl8_ok {x y : Std.U64} (h : x <<< 8#i32 = ok y) :
    y.val = (x.val * 2 ^ 8) % 2 ^ 64 := by
  have hs : x <<< 8#i32 ⦃ y => y.val = (x.val * 2 ^ 8) % 2 ^ 64 ⦄ := by
    step; simp [*, Nat.shiftLeft_eq, U64.size, U64.numBits]
  exact (ok_of_spec hs h :)

set_option maxHeartbeats 1000000 in
/-- Goal 2c (`w_hc_le`): under `HcCacheOk s Lo Bound`, `w_hc` returns a non-negative lower bound
`Lo r ≤ h ≤ Bound r m2`, preserves `HcCacheOk` (caching `min h 255`), and changes only
`gw.{ghh, w_hins, w_br, w_brok}`. -/
theorem w_hc_le (s : Srch) (r : Std.I32) (m2 : Std.U32) (Lo : Nat → Int) (Bound : Nat → Nat → Int)
    (hLo : ∀ q, Lo q ≤ 1)
    (hr : 0 ≤ r.val ∧ r.val < 131072) (hm2 : m2.val < 1024)
    (hCache : HcCacheOk s Lo Bound)
    (T : Srch → Prop) (hT : T s)
    (hTw : ∀ (x : Srch) g n, T x → T { x with gw := { x.gw with ghh := g, w_hins := n } })
    (hw_h : ∀ h s1, u2rs.gw3.Search.w_h s r m2 = ok (h, s1) →
      s1 = { s with gw := { s.gw with w_br := s1.gw.w_br, w_brok := s1.gw.w_brok } } ∧
      0 ≤ h.val ∧ Lo r.val.toNat ≤ h.val ∧ h.val ≤ Bound r.val.toNat m2.val ∧ T s1)
    {h : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w_hc s r m2 = ok (h, s')) :
    s' = { s with gw := { s.gw with ghh := s'.gw.ghh, w_hins := s'.gw.w_hins, w_br := s'.gw.w_br, w_brok := s'.gw.w_brok } } ∧
    HcCacheOk s' Lo Bound ∧ 0 ≤ h.val ∧ Lo r.val.toNat ≤ h.val ∧ h.val ≤ Bound r.val.toNat m2.val ∧ T s' := by
  unfold u2rs.gw3.Search.w_hc at hok
  try simp only [lift, bind_ok] at hok
  obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
  obtain ⟨key, hkey, hok⟩ := bind_eq_ok hok
  obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
  obtain ⟨res, hloop, hok⟩ := bind_eq_ok hok
  have hi_v : (IScalar.hcast UScalarTy.U32 r).val = r.val.toNat := i32_hcast_u32_val r hr.1
  have hi1_v : i1.val = r.val.toNat * 1024 := by
    have hs : (IScalar.hcast UScalarTy.U32 r) <<< u2rs.cfg.GWKMAX ⦃ y => y.val = (IScalar.hcast UScalarTy.U32 r).val * 1024 ⦄ := by
      unfold u2rs.cfg.GWKMAX
      step as ⟨y, hy⟩
      rw [hy, Nat.shiftLeft_eq]
      have : (IScalar.hcast UScalarTy.U32 r).val * 1024 < U32.size := by
        rw [hi_v]; simp [U32.size, U32.numBits]; omega
      simpa using Nat.mod_eq_of_lt this
    rw [ok_of_spec hs hi1, hi_v]
  have hkey_v : key.val = r.val.toNat * 1024 + m2.val := by
    have hs : i1 + m2 ⦃ y => y.val = i1.val + m2.val ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
    rw [ok_of_spec hs hkey, hi1_v]
  have hep_v : (UScalar.cast UScalarTy.U64 (s.gw.gh_ep &&& 16777215#u32)).val =
      s.gw.gh_ep.val &&& 16777215 := by
    rw [u32_cast_u64_val]
    show (s.gw.gh_ep &&& 16777215#u32).bv.toNat = _
    rw [UScalar.bv_and, BitVec.toNat_and]
    rfl
  have hep_lt : (s.gw.gh_ep.val &&& 16777215) < 2 ^ 24 := by
    have h1 : s.gw.gh_ep.val &&& 16777215 ≤ 16777215 := Nat.and_le_right
    omega
  have hloop_spec : ∃ h_out s_out, res = (h_out, packSearch s_out) ∧
      s_out = { s with gw := { s.gw with ghh := s_out.gw.ghh, w_hins := s_out.gw.w_hins, w_br := s_out.gw.w_br, w_brok := s_out.gw.w_brok } } ∧
      HcCacheOk s_out Lo Bound ∧ 0 ≤ h_out.val ∧ Lo r.val.toNat ≤ h_out.val ∧ h_out.val ≤ Bound r.val.toNat m2.val ∧ T s_out := by
    unfold u2rs.gw3.Search.w_hc_loop at hloop
    refine loop_ok_inv
      (fun hsh1 => u2rs.gw3.Search.w_hc_loop.body s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt
        s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out
        s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm
        s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on
        s.collected s.gw.gh_ep s.gw.ghh s.gw.gct s.gw.w_m s.gw.w_k s.gw.w_r s.gw.w_tx s.gw.w_ty
        s.gw.w_tz s.gw.w_full s.gw.w_x s.gw.w_y s.gw.w_z s.gw.w_cell s.gw.w_st s.gw.w_cov
        s.gw.w_ob s.gw.w_states s.gw.w_hins s.gw.w_cins s.gw.w_hdp s.gw.w_nv s.gw.w_d s.gw.w_bv
        s.gw.w_br s.gw.w_brok s.gw.w_f s.gw.w_ne s.gw.w_ex s.gw.w_ey s.gw.w_ez s.gw.w_ne2
        s.gw.w_fx s.gw.w_fy s.gw.w_fz s.gw.w_f2 s.gw.wc_l s.gw.wc_h s.gw.wc_bmn s.gw.wc_bmx
        s.gw.wg_ep s.gw.wg_epc s.gw.wi_c s.gw.wi_l s.gw.wi_dead s.gw.wi_ok s.gw.cand_row
        s.gw.cand_off s.gw.cand_len s.gw.cand_t s.gw.wpc s.gw.w_fl s.gw.w_dead1 s.gw.w_cl
        s.gw.cell_c s.gw.w_ncl s.gw.w3_t0 s.gw.w3_t1 s.gw.msk s.gw.keep s.gw.ksz s.gw.kc s.gw.kns s.gw.kdm s.scr r m2 key
        (UScalar.cast .U64 (s.gw.gh_ep &&& 16777215#u32)) hsh1)
      (fun _ => True)
      (fun p => ∃ h_out s_out, p = (h_out, packSearch s_out) ∧
        s_out = { s with gw := { s.gw with ghh := s_out.gw.ghh, w_hins := s_out.gw.w_hins, w_br := s_out.gw.w_br, w_brok := s_out.gw.w_brok } } ∧
        HcCacheOk s_out Lo Bound ∧ 0 ≤ h_out.val ∧ Lo r.val.toNat ≤ h_out.val ∧ h_out.val ≤ Bound r.val.toNat m2.val ∧ T s_out)
      ?_ (UScalar.cast .Usize i3) res trivial hloop
    intro hsh1 cf _ hbody
    unfold u2rs.gw3.Search.w_hc_loop.body at hbody
    obtain ⟨e, he, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i35, hi35, hbody⟩ := bind_eq_ok hbody
    have he_lt : hsh1.val < s.gw.ghh.val.length := by
      by_contra hge
      have hfail : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) s.gw.ghh hsh1 = fail .arrayOutOfBounds := by
        have hnone : s.gw.ghh.val[hsh1.val]? = none := List.getElem?_eq_none (by omega)
        have hn2 : (s.gw.ghh.slice)[hsh1.val]? = none := hnone
        simp only [alloc.vec.Vec.index, Slice.index_usize, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.index]
        try unfold Slice.index_usize
        try simp only [Slice.getElem?_Usize_eq, Slice.getElem?_Nat_eq]
        rw [show (s.gw.ghh.slice.val)[hsh1.val]? = none from hn2]
      rw [hfail] at he; simp at he
    have he_eq : e = s.gw.ghh.val[hsh1.val]! := by
      have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) s.gw.ghh hsh1
          ⦃ y => y = s.gw.ghh.val[hsh1.val]'he_lt ⦄ := by
        step; all_goals (try simp only [alloc.vec.Vec.length]); all_goals (first | exact he_lt | assumption | omega | simp_all)
      rw [ok_of_spec hs he, ← gb _ _ he_lt]
    have hi35v : i35.val = e.val / 2 ^ 40 := u64_shr_eq_ok e i35 40#i32 (by decide) hi35
    by_cases hmiss : i35 != UScalar.cast .U64 (s.gw.gh_ep &&& 16777215#u32)
    · simp only [hmiss, ite_true] at hbody
      obtain ⟨⟨h_val, s1⟩, hh_call, hbody⟩ := bind_eq_ok hbody
      obtain ⟨hins1, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨cap4, _, hbody⟩ := bind_eq_ok hbody
      try simp only [lift, bind_ok] at hbody
      obtain ⟨hs1_eq, hh_nn, hh_lo, hh_le, hT1⟩ := hw_h h_val s1 hh_call
      obtain ⟨br', brok', hs1_eq'⟩ : ∃ br' brok',
          s1 = { s with gw := { s.gw with w_br := br', w_brok := brok' } } := ⟨_, _, hs1_eq⟩
      clear hs1_eq
      have hs1_eq := hs1_eq'
      clear hs1_eq'
      by_cases hover : hins1 > UScalar.hcast .I32 cap4
      · simp only [hover, ite_true] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
        refine ⟨h_val, { s1 with gw := { s1.gw with w_hins := hins1 } }, rfl, by rw [hs1_eq], ?_, hh_nn, hh_lo, hh_le,
          hTw s1 s1.gw.ghh hins1 hT1⟩
        intro idx hidx; dsimp only at hidx ⊢; rw [hs1_eq] at hidx ⊢; exact hCache idx hidx
      · simp only [hover, ite_false] at hbody
        obtain ⟨h1, hh1, hbody⟩ := bind_eq_ok hbody
        try simp only [lift, bind_ok] at hbody
        obtain ⟨i40, hi40, hbody⟩ := bind_eq_ok hbody
        obtain ⟨i42, hi42, hbody⟩ := bind_eq_ok hbody
        obtain ⟨⟨_, fb⟩, hfb, hbody⟩ := bind_eq_ok hbody
        try simp only [lift, bind_ok] at hbody
        replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
        have hh1_props : 0 ≤ h1.val ∧ h1.val ≤ 255 ∧ h1.val ≤ h_val.val := by
          by_cases h255 : h_val > 255#i32
          · rw [if_pos h255] at hh1; replace hh1 := Aeneas.Std.Result.ok_injective hh1; subst hh1
            have : 255 < h_val.val := by scalar_tac
            exact ⟨by decide, by decide, by show (255 : Int) ≤ h_val.val; omega⟩
          · rw [if_neg h255] at hh1; replace hh1 := Aeneas.Std.Result.ok_injective hh1; subst hh1
            have : h_val.val ≤ 255 := by scalar_tac
            exact ⟨hh_nn, this, le_refl _⟩
        have hh1_lo : Lo r.val.toNat ≤ h1.val := by
          have hl1 := hLo r.val.toNat
          by_cases h255 : h_val > 255#i32
          · rw [if_pos h255] at hh1; replace hh1 := Aeneas.Std.Result.ok_injective hh1; subst hh1
            show Lo r.val.toNat ≤ 255
            omega
          · rw [if_neg h255] at hh1; replace hh1 := Aeneas.Std.Result.ok_injective hh1; subst hh1
            exact hh_lo
        have hhv_v : (IScalar.hcast UScalarTy.U64 h1).val = h1.val.toNat := i32_hcast_u64_val h1 hh1_props.1
        have hi40_v : i40.val = (s.gw.gh_ep.val &&& 16777215) <<< 40 := by
          have h := u64_shl40_ok hi40
          rw [hep_v, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq] at h
          exact h
        have hi42_v : i42.val = key.val <<< 8 := by
          have hkv : (UScalar.cast UScalarTy.U64 key).val = key.val := u32_cast_u64_val key
          have hkl : key.val < 2 ^ 32 := key.bv.isLt
          have h := u64_shl8_ok hi42
          rw [hkv, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq] at h
          exact h
        have hent_val : ((i40 ||| i42) ||| IScalar.hcast .U64 h1).val =
            ((s.gw.gh_ep.val &&& 16777215) <<< 40) ||| (key.val <<< 8) ||| h1.val.toNat := by
          show (((i40 ||| i42) ||| IScalar.hcast .U64 h1).bv.toNat) = _
          rw [UScalar.bv_or, UScalar.bv_or, BitVec.toNat_or, BitVec.toNat_or]
          show (i40.val ||| i42.val) ||| (IScalar.hcast .U64 h1).val = _
          rw [hi40_v, hi42_v, hhv_v]
        have hfb_eq : fb ((i40 ||| i42) ||| IScalar.hcast .U64 h1) =
            s1.gw.ghh.set hsh1 ((i40 ||| i42) ||| IScalar.hcast .U64 h1) := by
          have hlen1 : hsh1.val < s1.gw.ghh.val.length := by rw [hs1_eq]; exact he_lt
          have hs : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) s1.gw.ghh hsh1
              ⦃ p => p.2 ((i40 ||| i42) ||| IScalar.hcast .U64 h1) = s1.gw.ghh.set hsh1 ((i40 ||| i42) ||| IScalar.hcast .U64 h1) ⦄ := by
            step; all_goals (try simp only [alloc.vec.Vec.length]); all_goals (first | exact hlen1 | omega | rw [p_post1])
          exact (ok_of_spec hs hfb :)
        obtain ⟨_, _, hpk_key, hpk_hv⟩ := pack_ghh_fields hep_lt (show key.val < 2 ^ 32 from key.bv.isLt) (by omega : h1.val.toNat < 2 ^ 8)
        refine ⟨h_val, { s1 with gw := { s1.gw with ghh := fb _, w_hins := hins1 } }, rfl,
          by rw [hs1_eq], ?_, hh_nn, hh_lo, hh_le, hTw s1 _ hins1 hT1⟩
        intro idx hidx
        dsimp only at hidx ⊢
        rw [hfb_eq, alloc.vec.Vec.set_val_eq] at hidx ⊢
        rw [List.length_set] at hidx
        rw [gsetv _ _ _ _ (by rw [hs1_eq]; exact he_lt)]
        by_cases hidx_eq : idx = hsh1.val
        · subst hidx_eq
          rw [if_pos rfl, hent_val, hpk_key, hkey_v]
          intro _ _
          have h3 := congrArg (Nat.cast : Nat → Int) hpk_hv
          rw [hkey_v] at h3
          push_cast at h3 ⊢
          rw [h3]
          rw [show (r.val.toNat * 1024 + m2.val) / 1024 = r.val.toNat by omega,
            show (r.val.toNat * 1024 + m2.val) % 1024 = m2.val by omega]
          exact ⟨by omega, by omega⟩
        · rw [if_neg hidx_eq]
          rw [hs1_eq] at hidx ⊢
          exact hCache idx hidx
    · simp only [hmiss, ite_false] at hbody
      have hep_eq : e.val / 2 ^ 40 = s.gw.gh_ep.val &&& 16777215 := by
        have h0 : i35 = UScalar.cast .U64 (s.gw.gh_ep &&& 16777215#u32) := by
          by_contra hc; exact hmiss (bne_iff_ne.mpr hc)
        rw [← hi35v, h0, hep_v]
      obtain ⟨i36, hi36, hbody⟩ := bind_eq_ok hbody
      try simp only [lift, bind_ok] at hbody
      have hi36v : i36.val = e.val / 2 ^ 8 := u64_shr_eq_ok e i36 8#i32 (by decide) hi36
      have hkey_ext : (UScalar.cast UScalarTy.U32 (i36 &&& 4294967295#u64)).val = (e.val / 2 ^ 8) % 2 ^ 32 := by
        have hand_v : (i36 &&& 4294967295#u64).val = (e.val / 2 ^ 8) % 2 ^ 32 := by
          show (i36 &&& 4294967295#u64).bv.toNat = _
          rw [UScalar.bv_and, BitVec.toNat_and]
          show i36.val &&& (4294967295#u64).bv.toNat = _
          rw [hi36v]
          have hmask : (4294967295#u64).bv.toNat = 2 ^ 32 - 1 := by decide
          rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
        have hs : lift (UScalar.cast UScalarTy.U32 (i36 &&& 4294967295#u64))
            ⦃ y => y.val = (i36 &&& 4294967295#u64).val % 2 ^ 32 ⦄ := by
          simp only [lift, WP.spec_ok]; rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]
        rw [ok_of_spec hs rfl, hand_v, Nat.mod_mod]
      by_cases hhit : UScalar.cast UScalarTy.U32 (i36 &&& 4294967295#u64) = key
      · simp only [hhit, ite_true, lift, bind_ok] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
        have hkey_match : (e.val / 2 ^ 8) % 2 ^ 32 = r.val.toNat * 1024 + m2.val := by
          rw [← hkey_ext, hhit, hkey_v]
        have hv_val : (e &&& 255#u64).val = e.val % 256 := by
          show (e &&& 255#u64).bv.toNat = _
          rw [UScalar.bv_and, BitVec.toNat_and]
          have hmask : (255#u64).bv.toNat = 2 ^ 8 - 1 := by decide
          rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
          rfl
        have hh_v : (UScalar.hcast IScalarTy.I32 (e &&& 255#u64)).val = (e.val % 256 : Int) := by
          rw [u64_hcast_i32_val _ (by rw [hv_val]; omega), hv_val]
          omega
        have hc := hCache hsh1.val he_lt (by rw [← he_eq]; exact hep_eq)
          (by rw [← he_eq, hkey_match]; omega)
        rw [← he_eq, hkey_match, show (r.val.toNat * 1024 + m2.val) / 1024 = r.val.toNat by omega,
          show (r.val.toNat * 1024 + m2.val) % 1024 = m2.val by omega] at hc
        exact ⟨UScalar.hcast .I32 (e &&& 255#u64), s, rfl, rfl, hCache, by omega, by rw [hh_v]; exact hc.1,
          by rw [hh_v]; exact hc.2, hT⟩
      · simp only [hhit, ite_false] at hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        try simp only [lift, bind_ok] at hbody
        replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
        trivial
  obtain ⟨h_out, s_out, hres_eq, hs_out, hC_out, hnn_out, hle_out, hT_out⟩ := hloop_spec
  rw [hres_eq] at hok
  dsimp only [packSearch] at hok
  replace hok := Aeneas.Std.Result.ok_injective hok
  rw [Prod.mk.injEq] at hok
  obtain ⟨rfl, rfl⟩ := hok
  exact ⟨hs_out, hC_out, hnn_out, hle_out, hT_out⟩

end WalkTables
end U2rs
