import U2rs.Proofs.WalkTablesPrep
import U2rs.Proofs.WalkTables.EntDist
import U2rs.Proofs.Geometry
import U2rs.Proofs.Basic

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkDfs

/-! ## Concrete instances of `MdistSpec` and `LtSpec` -/

theorem mdist_spec_inst : U2rs.WalkTablesPrep.MdistSpec :=
  fun a b ha0 ha1 hb0 hb1 => U2rs.Geometry.mdist_spec a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩

theorem lt_spec_inst : U2rs.WalkTablesPrep.LtSpec :=
  fun s i hlo hhi => U2rs.lt_spec s i ⟨hlo, by omega⟩

/-! ## Unconditional proof of `gw_sites_loop0` and `gw_sites_loop1` -/

private theorem u64_shr_and1_ne0_iff (x : Std.U64) (i : Std.Usize) (hi : i.val < 64)
    {s1 : Std.U64} (h : x >>> i = ok s1) :
    ((s1 &&& 1#u64) != 0#u64) = true ↔ x.bv.getLsbD i.val = true := by
  have hs : x >>> i ⦃ r => r.val = x.val / 2 ^ i.val ⦄ := by
    step as ⟨r, hr⟩
    rw [hr, Nat.shiftRight_eq_div_pow]
  have hs1v : s1.val = x.val / 2 ^ i.val := by
    rw [h] at hs; exact (WP.spec_ok s1).mp hs
  have hand : (s1 &&& 1#u64).val = (x.val / 2 ^ i.val) % 2 := by
    show s1.val &&& 1 = _
    rw [hs1v]
    exact Nat.and_two_pow_sub_one_eq_mod (n := 1) _
  have hbit : (x.bv.getLsbD i.val = true) ↔ (x.val / 2 ^ i.val) % 2 = 1 := by
    show x.val.testBit i.val = true ↔ _
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  refine Iff.trans ?_ hbit.symm
  constructor
  · intro hne
    have hnz : (s1 &&& 1#u64).val ≠ 0 := fun h0 => by
      have : s1 &&& 1#u64 = 0#u64 := UScalar.eq_of_val_eq h0
      exact (bne_iff_ne.mp hne) this
    omega
  · intro h1
    apply bne_iff_ne.mpr
    intro h0
    have : (s1 &&& 1#u64).val = 0 := by rw [h0]; rfl
    omega

private theorem u32_or_shl_bit (c : Std.U32) (j : Std.Usize) (hj : j.val < 32)
    {s1 : Std.U32} (h : 1#u32 <<< j = ok s1) :
    ∀ k, (c ||| s1).bv.getLsbD k = true ↔ c.bv.getLsbD k = true ∨ k = j.val := by
  have hs : 1#u32 <<< j ⦃ r => r.val = 2 ^ j.val ⦄ := by
    step as ⟨r, hr⟩
    rw [hr, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]
    have hlt : 2 ^ j.val < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hj
    simpa [U32.size, U32.numBits] using hlt
  have hs1v : s1.val = 2 ^ j.val := by
    rw [h] at hs; exact (WP.spec_ok s1).mp hs
  intro k
  rw [UScalar.bv_or, BitVec.getLsbD_or, Bool.or_eq_true]
  suffices s1.bv.getLsbD k = true ↔ k = j.val by rw [this]
  show s1.val.testBit k = true ↔ k = j.val
  rw [hs1v, Nat.testBit_two_pow, decide_eq_true_eq]
  exact eq_comm

private theorem u64_or_shl_bit (b : Std.U64) (i : Std.Usize) (hi : i.val < 64)
    {s1 : Std.U64} (h : 1#u64 <<< i = ok s1) :
    ∀ k, (b ||| s1).bv.getLsbD k = true ↔ b.bv.getLsbD k = true ∨ k = i.val := by
  have hs : 1#u64 <<< i ⦃ r => r.val = 2 ^ i.val ⦄ := by
    step as ⟨r, hr⟩
    rw [hr, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]
    have hlt : 2 ^ i.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hi
    simpa [U64.size, U64.numBits] using hlt
  have hs1v : s1.val = 2 ^ i.val := by
    rw [h] at hs; exact (WP.spec_ok s1).mp hs
  intro k
  rw [UScalar.bv_or, BitVec.getLsbD_or, Bool.or_eq_true]
  suffices s1.bv.getLsbD k = true ↔ k = i.val by rw [this]
  show s1.val.testBit k = true ↔ k = i.val
  rw [hs1v, Nat.testBit_two_pow, decide_eq_true_eq]
  exact eq_comm

private theorem u32_cast_u8_val_of_lt (c : Std.U32) (hlt : c.val < 128) :
    (UScalar.cast UScalarTy.U8 c).val = c.val := by
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u8_or_low7_clean_and_bit7 (b m : Std.U8)
    (hb : (b.val &&& 127) = 0) (hm : m.val < 128) :
    ((b ||| m).val &&& 128) = (b.val &&& 128) ∧
    ((b ||| m).val &&& 127) = m.val := by
  have hor : (b ||| m).val = b.val ||| m.val := by
    show (b ||| m).bv.toNat = b.bv.toNat ||| m.bv.toNat
    rw [UScalar.bv_or, BitVec.toNat_or]
  rw [hor]
  constructor
  · apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_and]
    by_cases hk : k = 7
    · subst hk
      have hmf : m.val.testBit 7 = false :=
        Nat.testBit_eq_false_of_lt (by omega)
      simp [hmf]
    · have hf : (128 : Nat).testBit k = false := by
        show (2 ^ 7).testBit k = false
        rw [Nat.testBit_two_pow, decide_eq_false_iff_not]; exact Ne.symm hk
      simp [hf]
  · apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_or]
    by_cases hk : k < 7
    · have ht : (127 : Nat).testBit k = true := by
        rw [show (127 : Nat) = 2 ^ 7 - 1 by decide, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hk
      have hbf : b.val.testBit k = false := by
        have := congrArg (fun n => n.testBit k) hb
        rw [Nat.testBit_and, ht, Bool.and_true, Nat.zero_testBit] at this
        exact this
      simp [ht, hbf]
    · have hf : (127 : Nat).testBit k = false := by
        rw [show (127 : Nat) = 2 ^ 7 - 1 by decide, Nat.testBit_two_pow_sub_one]
        exact decide_eq_false hk
      have hmf : m.val.testBit k = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (by
          have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          exact this))
      simp [hf, hmf]

/-- `gw_sites_loop0_loop0` computes the bitmask `c1` whose bit `j < kk` equals `keep[j]`'s bit `i`. -/
theorem gw_sites_loop0_loop0_spec (keep : Array Std.U64 224#usize) (kk i : Std.Usize)
    (hkk : kk.val ≤ 6) (hi : i.val < 64) {c1 : Std.U32}
    (hok : u2rs.gw3.Search.gw_sites_loop0_loop0 keep kk i 0#u32 0#usize = ok c1) :
    c1.val < 2 ^ kk.val ∧
    ∀ j < kk.val, c1.bv.getLsbD j = (keep.val[j]!).bv.getLsbD i.val := by
  unfold u2rs.gw3.Search.gw_sites_loop0_loop0 at hok
  refine U2rs.WalkTablesPrep.loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_sites_loop0_loop0.body keep kk i p.1 p.2)
    (fun p => kk.val - p.2.val)
    (fun p => p.2.val ≤ kk.val ∧ p.1.val < 2 ^ p.2.val ∧
      ∀ j < p.2.val, p.1.bv.getLsbD j = (keep.val[j]!).bv.getLsbD i.val)
    (fun r => r.val < 2 ^ kk.val ∧ ∀ j < kk.val, r.bv.getLsbD j = (keep.val[j]!).bv.getLsbD i.val)
    ?_ (0#u32, 0#usize) c1 ⟨Nat.zero_le _, by decide, fun _ h => by simp at h⟩ hok
  rintro ⟨c, j⟩ cf ⟨hjle, hclt, hinv⟩ hbody
  dsimp only at hjle hclt hinv hbody
  unfold u2rs.gw3.Search.gw_sites_loop0_loop0.body at hbody
  by_cases hjlt : j < kk
  · simp only [hjlt, ite_true] at hbody
    have hjlt' : j.val < kk.val := hjlt
    obtain ⟨w, hw, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
    obtain ⟨s1, hs1, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨c2, hc2, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
    obtain ⟨j1, hj1, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    have hwe : w = keep.val[j.val]! := by
      have hs := Aeneas.Std.Array.index_usize_spec keep j (by change j.val < keep.val.length; rw [keep.property]; show j.val < 224; omega)
      rw [hw] at hs; rw [(WP.spec_ok w).mp hs, ← U2rs.gb _ _ (by show j.val < keep.val.length; rw [keep.property]; show j.val < 224; omega)]
    have hj1v : j1.val = j.val + 1 := by
      have := UScalar.add_equiv j 1#usize; rw [hj1] at this; exact this.2.1
    have hbit_iff := u64_shr_and1_ne0_iff w i hi hs1
    have hc2_bits : ∀ k, c2.bv.getLsbD k = true ↔
        c.bv.getLsbD k = true ∨ (k = j.val ∧ (keep.val[j.val]!).bv.getLsbD i.val = true) := by
      by_cases hnz : (s1 &&& 1#u64) != 0#u64
      · simp only [hnz, ite_true] at hc2
        obtain ⟨sh, hsh, hc2⟩ := U2rs.WalkTablesPrep.bind_eq_ok hc2
        replace hc2 := Aeneas.Std.Result.ok_injective hc2
        subst hc2
        have hkt : (keep.val[j.val]!).bv.getLsbD i.val = true := by rw [← hwe]; exact hbit_iff.mp hnz
        intro k
        rw [u32_or_shl_bit c j (by omega) hsh k]
        exact or_congr_right ⟨fun h => ⟨h, hkt⟩, fun h => h.1⟩
      · simp only [hnz, ite_false] at hc2
        replace hc2 := Aeneas.Std.Result.ok_injective hc2
        subst hc2
        have hkf : (keep.val[j.val]!).bv.getLsbD i.val = false := by
          cases hb : (keep.val[j.val]!).bv.getLsbD i.val
          · rfl
          · exfalso; rw [← hwe] at hb; exact absurd (hbit_iff.mpr hb) hnz
        intro k; exact (or_iff_left fun h => by rw [hkf] at h; exact Bool.noConfusion h.2).symm
    have hc2_lt : c2.val < 2 ^ (j.val + 1) := by
      by_contra hge
      apply hge
      apply Nat.lt_pow_two_of_testBit
      intro k hk
      by_contra hkb
      have hkb' : c2.bv.getLsbD k = true := by
        show c2.val.testBit k = true
        cases h : c2.val.testBit k
        · exact absurd h hkb
        · rfl
      rcases (hc2_bits k).mp hkb' with hck | ⟨hkj, _⟩
      · have hcf : c.val.testBit k = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hclt (Nat.pow_le_pow_right (by omega) (by omega)))
        have hck' : c.val.testBit k = true := hck
        rw [hcf] at hck'; cases hck'
      · omega
    refine ⟨⟨by show j1.val ≤ kk.val; omega, by rw [hj1v]; exact hc2_lt, fun j' hj' => ?_⟩,
      by show kk.val - j1.val < kk.val - j.val; omega⟩
    rw [hj1v] at hj'
    by_cases heq : j' = j.val
    · subst heq
      rw [Bool.eq_iff_iff, hc2_bits j.val]
      have hcf : c.bv.getLsbD j.val = false :=
        Nat.testBit_eq_false_of_lt hclt
      simp [hcf]
    · rw [Bool.eq_iff_iff, hc2_bits j']
      have := hinv j' (by omega)
      simp [heq, this]
  · simp only [hjlt, Bool.false_eq_true, ite_false] at hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    have hjeq : j.val = kk.val := by scalar_tac
    rw [← hjeq]; exact ⟨hclt, hinv⟩

/-- `gw_sites_loop1_loop0` remaps every set bit `idx < m` of `x` to `map1[idx]` in `b`. -/
theorem gw_sites_loop1_loop0_spec (map1 : Array Std.Usize 64#usize) (m : Std.Usize)
    (hm : m.val ≤ 64) (hmap : ∀ idx < m.val, (map1.val[idx]!).val < 64)
    (b0 x0 : Std.U64) (hx : ∀ k, x0.bv.getLsbD k = true → k < m.val)
    {b1 : Std.U64}
    (hok : u2rs.gw3.Search.gw_sites_loop1_loop0 map1 b0 x0 = ok b1) :
    ∀ idx < m.val, (b0.bv.getLsbD (map1.val[idx]!).val = true ∨ x0.bv.getLsbD idx = true) →
      b1.bv.getLsbD (map1.val[idx]!).val = true := by
  unfold u2rs.gw3.Search.gw_sites_loop1_loop0 at hok
  refine U2rs.WalkTablesPrep.loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_sites_loop1_loop0.body map1 p.1 p.2)
    (fun p => p.2.val)
    (fun p => (∀ k, p.2.bv.getLsbD k = true → k < m.val) ∧
      ∀ idx < m.val, (b0.bv.getLsbD (map1.val[idx]!).val = true ∨ x0.bv.getLsbD idx = true) →
        (p.1.bv.getLsbD (map1.val[idx]!).val = true ∨ p.2.bv.getLsbD idx = true))
    (fun r => ∀ idx < m.val, (b0.bv.getLsbD (map1.val[idx]!).val = true ∨ x0.bv.getLsbD idx = true) →
      r.bv.getLsbD (map1.val[idx]!).val = true)
    ?_ (b0, x0) b1 ⟨hx, fun idx _ h => h⟩ hok
  rintro ⟨b, x⟩ cf ⟨hx_m, hinv⟩ hbody
  dsimp only at hx_m hinv hbody
  unfold u2rs.gw3.Search.gw_sites_loop1_loop0.body at hbody
  by_cases hnz : x != 0#u64
  · simp only [hnz, ite_true] at hbody
    have hx_nz : x.val ≠ 0 := fun h0 => (bne_iff_ne.mp hnz) (UScalar.eq_of_val_eq h0)
    obtain ⟨tz, htz, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨xm1, hxm1, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
    obtain ⟨mi, hmi, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
    obtain ⟨sh, hsh, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    obtain ⟨tz', htz', htz_nz, _⟩ := U2rs.StdSpecs.u64_trailing_zeros_spec x
    rw [htz'] at htz; replace htz := Aeneas.Std.Result.ok_injective htz; subst htz
    obtain ⟨htz_lt, htz_bit, htz_low⟩ := htz_nz hx_nz
    have htz_m : tz'.val < m.val := hx_m tz'.val htz_bit
    have hcu_v : (UScalar.cast UScalarTy.Usize tz').val = tz'.val := by
      rw [UScalar.cast_val_eq]
      refine Nat.mod_eq_of_lt (lt_of_lt_of_le (show tz'.val < 2 ^ 32 by omega) (Nat.pow_le_pow_right (by omega) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))
    have hxm1v : xm1.val = x.val - 1 := by
      have := UScalar.sub_equiv x 1#u64; rw [hxm1] at this
      have h1 := this.2.1; simp at h1 ⊢; omega
    obtain ⟨hdec, hhigh⟩ := U2rs.WalkTables.u64_clear_lsb x xm1 tz' hx_nz hxm1v htz_lt htz_bit htz_low
    have hmie : mi = map1.val[tz'.val]! := by
      have hs := Aeneas.Std.Array.index_usize_spec map1 (UScalar.cast .Usize tz')
        (by show (UScalar.cast UScalarTy.Usize tz').val < map1.val.length; rw [map1.property, hcu_v]; show tz'.val < 64; omega)
      rw [U2rs.WalkTablesPrep.ok_of_spec hs hmi, ← U2rs.gb _ _ (by rw [map1.property, hcu_v]; show tz'.val < 64; omega), hcu_v]
    have hmi_lt : mi.val < 64 := by rw [hmie]; exact hmap tz'.val htz_m
    refine ⟨⟨fun k hkb => ?_, fun idx hidx hor => ?_⟩, hdec⟩
    · by_cases hlt : k < tz'.val
      · omega
      · by_cases heq : k = tz'.val
        · subst heq; omega
        · have hkgt : tz'.val < k := by omega
          rw [hhigh k hkgt] at hkb
          exact hx_m k hkb
    · rcases hinv idx hidx hor with hb_t | hx_t
      · left; exact (u64_or_shl_bit b mi hmi_lt hsh _).mpr (Or.inl hb_t)
      · by_cases hidx_tz : idx = tz'.val
        · subst hidx_tz
          left; rw [← hmie]
          exact (u64_or_shl_bit b mi hmi_lt hsh _).mpr (Or.inr rfl)
        · have hidx_gt : tz'.val < idx := by
            by_contra hle
            have hlt : idx < tz'.val := by omega
            have := htz_low idx hlt
            rw [this] at hx_t; cases hx_t
          right; rw [hhigh idx hidx_gt]; exact hx_t
  · simp only [hnz, Bool.false_eq_true, ite_false] at hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    have hx0 : x.val = 0 := by
      have : x = 0#u64 := by by_contra hc; exact hnz (bne_iff_ne.mpr hc)
      rw [this]; rfl
    intro idx hidx hor
    rcases hinv idx hidx hor with hb_t | hx_t
    · exact hb_t
    · exfalso
      have : x.bv.getLsbD idx = false := by
        show x.val.testBit idx = false
        rw [hx0, Nat.zero_testBit]
      rw [this] at hx_t; cases hx_t

theorem gw_sites_loop1_spec (w_ob : Array Std.U64 6#usize) (keep : Array Std.U64 224#usize)
    (kk : Std.Usize) (map1 : Array Std.Usize 64#usize) (m : Std.Usize) (used : Std.U64)
    (hkk : kk.val ≤ 6) (hm : m.val ≤ 64)
    (hmap : ∀ idx < m.val, (map1.val[idx]!).val < 64)
    (hkeep_sub : ∀ j < kk.val, ∀ idx, (keep.val[j]!).bv.getLsbD idx = true → idx < m.val) :
    U2rs.WalkTablesPrep.GwSitesLoop1Spec w_ob keep kk map1 m 0#usize used := by
  intro a7 hok
  unfold u2rs.gw3.Search.gw_sites_loop1 at hok
  have hmain : ∀ j < kk.val, ∀ idx < m.val, (keep.val[j]!).bv.getLsbD idx = true →
      (a7.val[j]!).bv.getLsbD (map1.val[idx]!).val = true := by
    refine U2rs.WalkTablesPrep.loop_ok_decr_nat
      (fun p => u2rs.gw3.Search.gw_sites_loop1.body keep kk map1 p.1 p.2)
      (fun p => kk.val - p.2.val)
      (fun p => p.2.val ≤ kk.val ∧
        ∀ j < p.2.val, ∀ idx < m.val, (keep.val[j]!).bv.getLsbD idx = true →
          (p.1.val[j]!).bv.getLsbD (map1.val[idx]!).val = true)
      (fun r => ∀ j < kk.val, ∀ idx < m.val, (keep.val[j]!).bv.getLsbD idx = true →
        (r.val[j]!).bv.getLsbD (map1.val[idx]!).val = true)
      ?_ (w_ob, 0#usize) a7 ⟨Nat.zero_le _, fun _ h => by simp at h⟩ hok
    rintro ⟨ob, j⟩ cf ⟨hjle, hinv⟩ hbody
    dsimp only at hjle hinv hbody
    unfold u2rs.gw3.Search.gw_sites_loop1.body at hbody
    by_cases hjlt : j < kk
    · simp only [hjlt, ite_true] at hbody
      have hjlt' : j.val < kk.val := hjlt
      obtain ⟨x, hx, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨b, hb, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨ob1, hob1, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨j1, hj1, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      replace hbody := Aeneas.Std.Result.ok_injective hbody
      subst hbody
      have hxe : x = keep.val[j.val]! := by
        have hs := Aeneas.Std.Array.index_usize_spec keep j (by show j.val < keep.val.length; rw [keep.property]; show j.val < 224; omega)
        rw [U2rs.WalkTablesPrep.ok_of_spec hs hx, ← U2rs.gb _ _ (by show j.val < keep.val.length; rw [keep.property]; show j.val < 224; omega)]
      have hob1e : ob1 = ob.set j b := by
        have hs := Aeneas.Std.Array.update_spec ob j b (by show j.val < ob.val.length; rw [ob.property]; show j.val < 6; omega)
        rw [hob1] at hs; exact (WP.spec_ok ob1).mp hs
      have hj1v : j1.val = j.val + 1 := by
        have := UScalar.add_equiv j 1#usize; rw [hj1] at this; exact this.2.1
      have hb_spec := gw_sites_loop1_loop0_spec map1 m hm hmap 0#u64 x (by rw [hxe]; exact hkeep_sub j.val hjlt') hb
      refine ⟨⟨by show j1.val ≤ kk.val; omega, fun j' hj' idx hidx hk' => ?_⟩,
        by show kk.val - j1.val < kk.val - j.val; omega⟩
      rw [hob1e, Std.Array.set_val_eq]
      by_cases heq : j' = j.val
      · subst heq
        rw [gs_self _ _ _ (by show j.val < ob.val.length; rw [ob.property]; show j.val < 6; omega)]
        exact hb_spec idx hidx (Or.inr (by rw [hxe]; exact hk'))
      · rw [gs_ne _ _ _ _ heq]
        exact hinv j' (by have : j' < j1.val := hj'; omega) idx hidx hk'
    · simp only [hjlt, Bool.false_eq_true, ite_false] at hbody
      replace hbody := Aeneas.Std.Result.ok_injective hbody
      subst hbody
      have hjeq : j.val = kk.val := by scalar_tac
      rw [← hjeq]; exact hinv
  exact fun j hj idx hidx hk _ => hmain j hj idx hidx hk

end U2rs.WalkDfs

/-! ## `gw_sites_loop0_spec` and `gw_sites_spec_uncond` (with `ent_dist_le` bound on `w_st`) -/

open U2rs U2rs.WalkDfs

private theorem usize_add_ok_sp (x y : Std.Usize) {r : Std.Usize} (h : x + y = ok r) :
    r.val = x.val + y.val := by
  have := UScalar.add_equiv x y; rw [h] at this; exact this.2.1

private theorem array_update_ok_sp {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (v : α)
    (hi : i.val < n.val) {r : Array α n} (h : Array.update a i v = ok r) : r = a.set i v := by
  have hs := Aeneas.Std.Array.update_spec a i v (by change i.val < a.val.length; rw [a.property]; exact hi)
  rw [h] at hs; exact (WP.spec_ok r).mp hs

private theorem array_index_ok_sp {α : Type} [Inhabited α] {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (hi : i.val < n.val) {r : α} (h : Array.index_usize a i = ok r) : r = a.val[i.val]! := by
  have hs := Aeneas.Std.Array.index_usize_spec a i (by change i.val < a.val.length; rw [a.property]; exact hi)
  rw [h] at hs; rw [(WP.spec_ok r).mp hs, ← U2rs.gb _ _ (by rw [a.property]; exact hi)]

private theorem i32_cast_i16_val_sp (x : Std.I32) (hlo : -32768 ≤ x.val) (hhi : x.val ≤ 32767) :
    (IScalar.cast IScalarTy.I16 x).val = x.val := by
  rw [IScalar.cast_val_eq]
  simp only [IScalarTy.numBits, Int.bmod]
  norm_num
  split_ifs <;> omega

set_option maxHeartbeats 2000000 in
/-- Full unconditional specification of `gw_sites_loop0`: builds `w_cell`, `w_x/y/z`, `w_st`,
`w_cov`, `map`, updates `cinf[s] |= c1` (preserving bit 7 and recording every modified cell in
`w_cl[w_ncl]`), and bounds `w_st[wm] ≤ R_rem` via `ent_dist_le` whenever `hR_of_idx` holds. -/
theorem gw_sites_loop0_spec_core (s : u2rs.search.Search) (m kk : Std.Usize) (used : Std.U64)
    (hm : m.val ≤ 64) (hkk : kk.val ≤ 6)
    (hcinf_len : s.cinf.val.length = 131072)
    (hclean : ∀ p < 131072, ((s.cinf.val[p]!).val &&& 127) = 0)
    (hncl0 : s.gw.w_ncl.val = 0)
    (hcell_rng : ∀ idx < m.val, 0 ≤ (s.gw.cell_c.val[idx]!).val ∧ (s.gw.cell_c.val[idx]!).val < 131072)
    (hwinf : 0 ≤ u2rs.gw3.WINF.val)
    (hnodup : ∀ i j, i < m.val → j < m.val → i ≠ j → s.gw.cell_c.val[i]! ≠ s.gw.cell_c.val[j]!)
    (hR_of_idx : ∀ idx < m.val, used.bv.getLsbD idx = true →
      ∃ R_rem : Nat, 1 ≤ R_rem ∧
        ((∃ l < (16 : Nat), ((s.gw.w_ex.val[l]!) : Std.I16).val = L42.cx (s.gw.cell_c.val[idx]!).val.toNat ∧
            ((s.gw.w_ey.val[l]!) : Std.I16).val = L42.cy (s.gw.cell_c.val[idx]!).val.toNat ∧
            ((s.gw.w_ez.val[l]!) : Std.I16).val = L42.cz (s.gw.cell_c.val[idx]!).val.toNat) ∨
         (0 < s.gw.w_ne2.val ∧ s.gw.w_ne2.val ≤ 32 ∧
            ∃ z < s.gw.w_ne2.val, ∃ c2 < 131072,
              ((s.gw.w_fx.val[z / 16]!).val[z % 16]!).val = L42.cx c2 ∧
              ((s.gw.w_fy.val[z / 16]!).val[z % 16]!).val = L42.cy c2 ∧
              ((s.gw.w_fz.val[z / 16]!).val[z % 16]!).val = L42.cz c2 ∧
              (L42.mdist (s.gw.cell_c.val[idx]!).val.toNat c2 + 2 : Int) ≤ (R_rem : Int))))
    {v i a a1 a2 a3 a4 a5 a6 i1 map1}
    (hok : u2rs.gw3.Search.gw_sites_loop0 s.c s.allowed s.occ s.cinf
      s.cobl
      s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs
      s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup
      s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx
      s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi
      s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos
      s.code s.split_depth s.replay_len s.replay s.collect_on
      s.collected s.gw.gh_ep s.gw.ghh s.gw.gct 0#usize s.gw.w_k
      s.gw.w_r s.gw.w_tx s.gw.w_ty s.gw.w_tz s.gw.w_full
      s.gw.w_x s.gw.w_y s.gw.w_z s.gw.w_cell s.gw.w_st
      s.gw.w_cov s.gw.w_ob s.gw.w_states s.gw.w_hins s.gw.w_cins
      s.gw.w_hdp s.gw.w_nv s.gw.w_d s.gw.w_bv s.gw.w_br
      s.gw.w_brok s.gw.w_f s.gw.w_ne s.gw.w_ex s.gw.w_ey
      s.gw.w_ez s.gw.w_ne2 s.gw.w_fx s.gw.w_fy s.gw.w_fz
      s.gw.w_f2 s.gw.wc_l s.gw.wc_h s.gw.wc_bmn s.gw.wc_bmx
      s.gw.wg_ep s.gw.wg_epc s.gw.wi_c s.gw.wi_l s.gw.wi_dead
      s.gw.wi_ok s.gw.cand_row s.gw.cand_off s.gw.cand_len
      s.gw.cand_t s.gw.wpc s.gw.w_fl s.gw.w_dead1 s.gw.w_cl
      s.gw.cell_c s.gw.w_ncl s.gw.w3_t0 s.gw.w3_t1 s.gw.msk
      s.gw.keep s.gw.ksz s.gw.kc s.gw.kns s.gw.kdm s.scr m kk used (Array.repeat 64#usize 0#usize) 0#usize =
      ok (v, i, a, a1, a2, a3, a4, a5, a6, i1, map1)) :
    i.val ≤ m.val ∧ i1.val = s.gw.w_ncl.val + i.val ∧ i1.val ≤ 64 ∧
    v.val.length = s.cinf.val.length ∧
    (∀ p < s.cinf.val.length, ((v.val[p]!).val &&& 128) = ((s.cinf.val[p]!).val &&& 128)) ∧
    (∀ t < s.gw.w_ncl.val, a6.val[t]! = s.gw.w_cl.val[t]!) ∧
    (∀ p < s.cinf.val.length, v.val[p]! ≠ s.cinf.val[p]! →
      ∃ t, s.gw.w_ncl.val ≤ t ∧ t < i1.val ∧ (a6.val[t]!).val = (p : Int)) ∧
    (∀ idx < m.val, used.bv.getLsbD idx = true →
      (map1.val[idx]!).val < i.val ∧
      a3.val[(map1.val[idx]!).val]! = s.gw.cell_c.val[idx]! ∧
      (∀ j < kk.val, (a5.val[(map1.val[idx]!).val]!).bv.getLsbD j = (s.gw.keep.val[j]!).bv.getLsbD idx)) ∧
    (∀ wm < i.val, ∃ idx < m.val, used.bv.getLsbD idx = true ∧ (map1.val[idx]!).val = wm ∧
      a3.val[wm]! = s.gw.cell_c.val[idx]! ∧
      ((a.val[wm / 16]!).val[wm % 16]!).val = L42.cx (a3.val[wm]!).val.toNat ∧
      ((a1.val[wm / 16]!).val[wm % 16]!).val = L42.cy (a3.val[wm]!).val.toNat ∧
      ((a2.val[wm / 16]!).val[wm % 16]!).val = L42.cz (a3.val[wm]!).val.toNat ∧
      (∀ j < kk.val, (a5.val[wm]!).bv.getLsbD j = (s.gw.keep.val[j]!).bv.getLsbD idx) ∧
      ((v.val[(a3.val[wm]!).val.toNat]!).val &&& 127) = (a5.val[wm]!).val) ∧
    (∀ wm < i.val, 0 ≤ (a4.val[wm]!).val ∧
      ∀ R_rem : Nat, 1 ≤ R_rem →
        ((∃ l < (16 : Nat), ((s.gw.w_ex.val[l]!) : Std.I16).val = L42.cx (a3.val[wm]!).val.toNat ∧
            ((s.gw.w_ey.val[l]!) : Std.I16).val = L42.cy (a3.val[wm]!).val.toNat ∧
            ((s.gw.w_ez.val[l]!) : Std.I16).val = L42.cz (a3.val[wm]!).val.toNat) ∨
         (0 < s.gw.w_ne2.val ∧ s.gw.w_ne2.val ≤ 32 ∧
            ∃ z < s.gw.w_ne2.val, ∃ c2 < 131072,
              ((s.gw.w_fx.val[z / 16]!).val[z % 16]!).val = L42.cx c2 ∧
              ((s.gw.w_fy.val[z / 16]!).val[z % 16]!).val = L42.cy c2 ∧
              ((s.gw.w_fz.val[z / 16]!).val[z % 16]!).val = L42.cz c2 ∧
              (L42.mdist (a3.val[wm]!).val.toNat c2 + 2 : Int) ≤ (R_rem : Int))) →
        (a4.val[wm]!).val ≤ (R_rem : Int)) := by
  let SInv := fun (st : alloc.vec.Vec Std.U8 × Std.Usize × Array (Array Std.I16 16#usize) 4#usize ×
      Array (Array Std.I16 16#usize) 4#usize × Array (Array Std.I16 16#usize) 4#usize ×
      Array Std.I32 64#usize × Array Std.I32 64#usize × Array Std.U8 64#usize ×
      Array Std.I32 64#usize × Std.Usize × Array Std.Usize 64#usize × Std.Usize) =>
    let (vc, wm, wx, wy, wz, wc, wst, wcov, wcl, ncl, mp, idx) := st
    idx.val ≤ m.val ∧ wm.val ≤ idx.val ∧ ncl.val = s.gw.w_ncl.val + wm.val ∧ ncl.val ≤ 64 ∧
    vc.val.length = s.cinf.val.length ∧
    (∀ p < s.cinf.val.length, ((vc.val[p]!).val &&& 128) = ((s.cinf.val[p]!).val &&& 128)) ∧
    (∀ p < s.cinf.val.length, (∀ j < idx.val, (s.gw.cell_c.val[j]!).val.toNat ≠ p) →
      vc.val[p]! = s.cinf.val[p]!) ∧
    (∀ t < s.gw.w_ncl.val, wcl.val[t]! = s.gw.w_cl.val[t]!) ∧
    (∀ p < s.cinf.val.length, vc.val[p]! ≠ s.cinf.val[p]! →
      ∃ t, s.gw.w_ncl.val ≤ t ∧ t < ncl.val ∧ (wcl.val[t]!).val = (p : Int)) ∧
    (∀ j < idx.val, used.bv.getLsbD j = true →
      (mp.val[j]!).val < wm.val ∧
      wc.val[(mp.val[j]!).val]! = s.gw.cell_c.val[j]! ∧
      (∀ k < kk.val, (wcov.val[(mp.val[j]!).val]!).bv.getLsbD k = (s.gw.keep.val[k]!).bv.getLsbD j)) ∧
    (∀ w < wm.val, ∃ j < idx.val, used.bv.getLsbD j = true ∧ (mp.val[j]!).val = w ∧
      wc.val[w]! = s.gw.cell_c.val[j]! ∧
      ((wx.val[w / 16]!).val[w % 16]!).val = L42.cx (wc.val[w]!).val.toNat ∧
      ((wy.val[w / 16]!).val[w % 16]!).val = L42.cy (wc.val[w]!).val.toNat ∧
      ((wz.val[w / 16]!).val[w % 16]!).val = L42.cz (wc.val[w]!).val.toNat ∧
      (∀ k < kk.val, (wcov.val[w]!).bv.getLsbD k = (s.gw.keep.val[k]!).bv.getLsbD j) ∧
      ((vc.val[(wc.val[w]!).val.toNat]!).val &&& 127) = (wcov.val[w]!).val) ∧
    (∀ w < wm.val, 0 ≤ (wst.val[w]!).val ∧
      ∀ R_rem : Nat, 1 ≤ R_rem →
        ((∃ l < (16 : Nat), ((s.gw.w_ex.val[l]!) : Std.I16).val = L42.cx (wc.val[w]!).val.toNat ∧
            ((s.gw.w_ey.val[l]!) : Std.I16).val = L42.cy (wc.val[w]!).val.toNat ∧
            ((s.gw.w_ez.val[l]!) : Std.I16).val = L42.cz (wc.val[w]!).val.toNat) ∨
         (0 < s.gw.w_ne2.val ∧ s.gw.w_ne2.val ≤ 32 ∧
            ∃ z < s.gw.w_ne2.val, ∃ c2 < 131072,
              ((s.gw.w_fx.val[z / 16]!).val[z % 16]!).val = L42.cx c2 ∧
              ((s.gw.w_fy.val[z / 16]!).val[z % 16]!).val = L42.cy c2 ∧
              ((s.gw.w_fz.val[z / 16]!).val[z % 16]!).val = L42.cz c2 ∧
              (L42.mdist (wc.val[w]!).val.toNat c2 + 2 : Int) ≤ (R_rem : Int))) →
        (wst.val[w]!).val ≤ (R_rem : Int))
  unfold u2rs.gw3.Search.gw_sites_loop0 at hok
  refine U2rs.WalkTablesPrep.loop_ok_decr_nat
    _
    (fun st => m.val - st.2.2.2.2.2.2.2.2.2.2.2.val)
    SInv
    (fun r =>
      let (vc, wm, wx, wy, wz, wc, wst, wcov, wcl, ncl, mp) := r
      wm.val ≤ m.val ∧ ncl.val = s.gw.w_ncl.val + wm.val ∧ ncl.val ≤ 64 ∧
      vc.val.length = s.cinf.val.length ∧
      (∀ p < s.cinf.val.length, ((vc.val[p]!).val &&& 128) = ((s.cinf.val[p]!).val &&& 128)) ∧
      (∀ t < s.gw.w_ncl.val, wcl.val[t]! = s.gw.w_cl.val[t]!) ∧
      (∀ p < s.cinf.val.length, vc.val[p]! ≠ s.cinf.val[p]! →
        ∃ t, s.gw.w_ncl.val ≤ t ∧ t < ncl.val ∧ (wcl.val[t]!).val = (p : Int)) ∧
      (∀ j < m.val, used.bv.getLsbD j = true →
        (mp.val[j]!).val < wm.val ∧
        wc.val[(mp.val[j]!).val]! = s.gw.cell_c.val[j]! ∧
        (∀ k < kk.val, (wcov.val[(mp.val[j]!).val]!).bv.getLsbD k = (s.gw.keep.val[k]!).bv.getLsbD j)) ∧
      (∀ w < wm.val, ∃ j < m.val, used.bv.getLsbD j = true ∧ (mp.val[j]!).val = w ∧
        wc.val[w]! = s.gw.cell_c.val[j]! ∧
        ((wx.val[w / 16]!).val[w % 16]!).val = L42.cx (wc.val[w]!).val.toNat ∧
        ((wy.val[w / 16]!).val[w % 16]!).val = L42.cy (wc.val[w]!).val.toNat ∧
        ((wz.val[w / 16]!).val[w % 16]!).val = L42.cz (wc.val[w]!).val.toNat ∧
        (∀ k < kk.val, (wcov.val[w]!).bv.getLsbD k = (s.gw.keep.val[k]!).bv.getLsbD j) ∧
        ((vc.val[(wc.val[w]!).val.toNat]!).val &&& 127) = (wcov.val[w]!).val) ∧
      (∀ w < wm.val, 0 ≤ (wst.val[w]!).val ∧
        ∀ R_rem : Nat, 1 ≤ R_rem →
          ((∃ l < (16 : Nat), ((s.gw.w_ex.val[l]!) : Std.I16).val = L42.cx (wc.val[w]!).val.toNat ∧
              ((s.gw.w_ey.val[l]!) : Std.I16).val = L42.cy (wc.val[w]!).val.toNat ∧
              ((s.gw.w_ez.val[l]!) : Std.I16).val = L42.cz (wc.val[w]!).val.toNat) ∨
           (0 < s.gw.w_ne2.val ∧ s.gw.w_ne2.val ≤ 32 ∧
              ∃ z < s.gw.w_ne2.val, ∃ c2 < 131072,
                ((s.gw.w_fx.val[z / 16]!).val[z % 16]!).val = L42.cx c2 ∧
                ((s.gw.w_fy.val[z / 16]!).val[z % 16]!).val = L42.cy c2 ∧
                ((s.gw.w_fz.val[z / 16]!).val[z % 16]!).val = L42.cz c2 ∧
                (L42.mdist (wc.val[w]!).val.toNat c2 + 2 : Int) ≤ (R_rem : Int))) →
          (wst.val[w]!).val ≤ (R_rem : Int)))
    ?_
    (s.cinf, 0#usize, s.gw.w_x, s.gw.w_y, s.gw.w_z, s.gw.w_cell, s.gw.w_st, s.gw.w_cov, s.gw.w_cl, s.gw.w_ncl,
      Array.repeat 64#usize 0#usize, 0#usize)
    (v, i, a, a1, a2, a3, a4, a5, a6, i1, map1)
    ⟨Nat.zero_le _, Nat.zero_le _, by simp, by first | omega | scalar_tac | (simp; omega) | decide, rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ h => absurd rfl h,
      fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
    hok
  rintro ⟨vc, wm, wx, wy, wz, wc, wst, wcov, wcl, ncl, mp, idx⟩ cf hI hbody
  dsimp (config := {zetaDelta := true}) only [SInv] at hI
  obtain ⟨hidx_le, hwm_le, hncl_eq, hncl_64, hvc_len, hvc_b7, hvc_unt, hwcl_old, hvc_rec,
    hmp_fwd, hmp_bwd, hst_ok⟩ := hI
  unfold u2rs.gw3.Search.gw_sites_loop0.body at hbody
  by_cases hlt : idx < m
  · simp only [hlt, ite_true] at hbody
    have hlt' : idx.val < m.val := hlt
    obtain ⟨sh, hsh, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    have hbit_iff := u64_shr_and1_ne0_iff used idx (by omega) hsh
    by_cases hnz : (sh &&& 1#u64) != 0#u64
    · simp only [hnz, ite_true] at hbody
      have hused_t : used.bv.getLsbD idx.val = true := hbit_iff.mp hnz
      obtain ⟨c1, hc1, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨s2, hs2, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨mp', hmp', hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨i38, hi38, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨i39, hi39, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      try simp only [lift, bind_ok] at hbody
      obtain ⟨⟨a50, fb0⟩, hfb0, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨a51, ha51, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨i42, hi42, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨⟨a52, fb1⟩, hfb1, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨a53, ha53, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨i45, hi45, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨⟨a54, fb2⟩, hfb2, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨a55, ha55, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨a56, ha56, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨i48, hi48, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨a60, ha60, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨a61, ha61, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨wm1, hwm1, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨⟨i53, fb3⟩, hfb3, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨a62, ha62, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨ncl1, hncl1, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      obtain ⟨idx1, hidx1, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      replace hbody := Aeneas.Std.Result.ok_injective hbody
      subst hbody
      have hwm_lt64 : wm.val < 64 := by omega
      have hncl_lt64 : ncl.val < 64 := by omega
      have hwm1v : wm1.val = wm.val + 1 := usize_add_ok_sp wm 1#usize hwm1
      have hncl1v : ncl1.val = ncl.val + 1 := usize_add_ok_sp ncl 1#usize hncl1
      have hidx1v : idx1.val = idx.val + 1 := usize_add_ok_sp idx 1#usize hidx1
      obtain ⟨hc1_lt, hc1_bits⟩ := gw_sites_loop0_loop0_spec s.gw.keep kk idx hkk (by omega) hc1
      have hc1_128 : c1.val < 128 := lt_of_lt_of_le hc1_lt (by
        have : 2 ^ kk.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) hkk
        omega)
      have hcast_c1 : (UScalar.cast UScalarTy.U8 c1).val = c1.val := u32_cast_u8_val_of_lt c1 hc1_128
      have hs2e : s2 = s.gw.cell_c.val[idx.val]! := array_index_ok_sp s.gw.cell_c idx (by scalar_tac) hs2
      have hs2r : 0 ≤ s2.val ∧ s2.val < 131072 := by rw [hs2e]; exact hcell_rng idx.val hlt'
      have hmp'e : mp' = mp.set idx wm := array_update_ok_sp mp idx wm (by scalar_tac) hmp'
      have hi38v : i38.val = L42.cx s2.val.toNat := (U2rs.WalkTablesPrep.ok_of_spec (U2rs.Geometry.cx_spec s2 hs2r.1) hi38).1
      have hi42v : i42.val = L42.cy s2.val.toNat := (U2rs.WalkTablesPrep.ok_of_spec (U2rs.Geometry.cy_spec s2 hs2r.1) hi42).1
      have hi45v : i45.val = L42.cz s2.val.toNat := (U2rs.WalkTablesPrep.ok_of_spec (U2rs.Geometry.cz_spec s2 hs2r.1 hs2r.2) hi45).1
      have hx_b : -32768 ≤ i38.val ∧ i38.val ≤ 32767 := by rw [hi38v]; unfold L42.cx; omega
      have hy_b : -32768 ≤ i42.val ∧ i42.val ≤ 32767 := by rw [hi42v]; unfold L42.cy; omega
      have hz_b : -32768 ≤ i45.val ∧ i45.val ≤ 32767 := by rw [hi45v]; unfold L42.cz; omega
      have hi39v : i39.val = wm.val / 16 := U2rs.WalkTables.usize_shr_4_eq_ok wm i39 (by omega) hi39
      have hmod : (wm &&& 15#usize).val = wm.val % 16 := U2rs.WalkTablesPrep.usize_and_15_val wm
      have hfb0p : a50 = wx.val[i39.val]! ∧ fb0 a51 = wx.set i39 a51 := by
        have hs := Aeneas.Std.Array.index_mut_usize_spec wx i39 (by show i39.val < wx.val.length; rw [wx.property]; show i39.val < 4; omega)
        rw [hfb0] at hs; obtain ⟨h1, h2⟩ := (WP.spec_ok _).mp hs
        exact ⟨by rw [h1, ← U2rs.gb _ _ (by show i39.val < wx.val.length; rw [wx.property]; show i39.val < 4; omega)], congrFun h2 a51⟩
      have hfb1p : a52 = wy.val[i39.val]! ∧ fb1 a53 = wy.set i39 a53 := by
        have hs := Aeneas.Std.Array.index_mut_usize_spec wy i39 (by show i39.val < wy.val.length; rw [wy.property]; show i39.val < 4; omega)
        rw [hfb1] at hs; obtain ⟨h1, h2⟩ := (WP.spec_ok _).mp hs
        exact ⟨by rw [h1, ← U2rs.gb _ _ (by show i39.val < wy.val.length; rw [wy.property]; show i39.val < 4; omega)], congrFun h2 a53⟩
      have hfb2p : a54 = wz.val[i39.val]! ∧ fb2 a55 = wz.set i39 a55 := by
        have hs := Aeneas.Std.Array.index_mut_usize_spec wz i39 (by show i39.val < wz.val.length; rw [wz.property]; show i39.val < 4; omega)
        rw [hfb2] at hs; obtain ⟨h1, h2⟩ := (WP.spec_ok _).mp hs
        exact ⟨by rw [h1, ← U2rs.gb _ _ (by show i39.val < wz.val.length; rw [wz.property]; show i39.val < 4; omega)], congrFun h2 a55⟩
      have ha51e : a51 = a50.set (wm &&& 15#usize) (IScalar.cast .I16 i38) :=
        array_update_ok_sp a50 (wm &&& 15#usize) (IScalar.cast .I16 i38) (show (wm &&& 15#usize).val < 16 by rw [hmod]; omega) ha51
      have ha53e : a53 = a52.set (wm &&& 15#usize) (IScalar.cast .I16 i42) :=
        array_update_ok_sp a52 (wm &&& 15#usize) (IScalar.cast .I16 i42) (show (wm &&& 15#usize).val < 16 by rw [hmod]; omega) ha53
      have ha55e : a55 = a54.set (wm &&& 15#usize) (IScalar.cast .I16 i45) :=
        array_update_ok_sp a54 (wm &&& 15#usize) (IScalar.cast .I16 i45) (show (wm &&& 15#usize).val < 16 by rw [hmod]; omega) ha55
      have ha56e : a56 = wc.set wm s2 := array_update_ok_sp wc wm s2 hwm_lt64 ha56
      have ha60e : a60 = wst.set wm i48 := array_update_ok_sp wst wm i48 hwm_lt64 ha60
      have ha61e : a61 = wcov.set wm (UScalar.cast .U8 c1) := array_update_ok_sp wcov wm (UScalar.cast .U8 c1) hwm_lt64 ha61
      have ha62e : a62 = wcl.set ncl s2 := array_update_ok_sp wcl ncl s2 hncl_lt64 ha62
      have hcu_v : (IScalar.hcast UScalarTy.Usize s2).val = s2.val.toNat :=
        U2rs.WalkTablesPrep.i32_hcast_usize_val s2 hs2r.1
      have hlt_s2 : (IScalar.hcast UScalarTy.Usize s2).val < vc.val.length := by omega
      have hfb3p : i53 = vc.val[s2.val.toNat]! ∧
          fb3 (i53 ||| UScalar.cast .U8 c1) = vc.set (IScalar.hcast .Usize s2) (i53 ||| UScalar.cast .U8 c1) := by
        have hs := alloc.vec.Vec.index_mut_usize_spec vc (IScalar.hcast .Usize s2) hlt_s2
        have hfb3' : alloc.vec.Vec.index_mut_usize vc (IScalar.hcast .Usize s2) = ok (i53, fb3) := by
          simpa [alloc.vec.Vec.index_mut_slice_index] using hfb3
        rw [hfb3'] at hs; obtain ⟨h1, h2⟩ := (WP.spec_ok _).mp hs
        exact ⟨by rw [h1, ← U2rs.gb _ _ hlt_s2, hcu_v], congrFun h2 _⟩
      have hi53_eq_cinf : i53 = s.cinf.val[s2.val.toNat]! := by
        rw [hfb3p.1]
        exact hvc_unt s2.val.toNat (by omega) (fun j hj he =>
          hnodup j idx.val (by omega) hlt' (by omega) (IScalar.eq_of_val_eq (by
            have hjr := hcell_rng j (by omega)
            rw [hs2e] at he hs2r; omega)))
      have hor_props := u8_or_low7_clean_and_bit7 i53 (UScalar.cast .U8 c1)
        (by rw [hi53_eq_cinf]; exact hclean s2.val.toNat (by omega)) (by rw [hcast_c1]; exact hc1_128)
      have hv_new_len : (fb3 (i53 ||| UScalar.cast .U8 c1)).val.length = s.cinf.val.length := by
        rw [hfb3p.2, alloc.vec.Vec.set_val_eq, List.length_set, hvc_len]
      have hv_new_get : ∀ p, (fb3 (i53 ||| UScalar.cast .U8 c1)).val[p]! =
          if p = s2.val.toNat then i53 ||| UScalar.cast .U8 c1 else vc.val[p]! := by
        intro p
        rw [hfb3p.2, alloc.vec.Vec.set_val_eq, gsetv _ _ _ _ hlt_s2, hcu_v]
      have hcoord_new : ∀ w < wm.val + 1,
          (((fb0 a51).val[w / 16]!).val[w % 16]!).val = L42.cx (a56.val[w]!).val.toNat ∧
          (((fb1 a53).val[w / 16]!).val[w % 16]!).val = L42.cy (a56.val[w]!).val.toNat ∧
          (((fb2 a55).val[w / 16]!).val[w % 16]!).val = L42.cz (a56.val[w]!).val.toNat := by
        intro w hw
        rw [hfb0p.2, hfb1p.2, hfb2p.2, ha56e]
        simp only [Std.Array.set_val_eq, hi39v]
        have lc : wm.val < wc.val.length := by rw [wc.property]; show wm.val < 64; omega
        have lx : wm.val / 16 < wx.val.length := by rw [wx.property]; show wm.val / 16 < 4; omega
        have ly : wm.val / 16 < wy.val.length := by rw [wy.property]; show wm.val / 16 < 4; omega
        have lz : wm.val / 16 < wz.val.length := by rw [wz.property]; show wm.val / 16 < 4; omega
        have l50 : wm.val % 16 < a50.val.length := by rw [a50.property]; show wm.val % 16 < 16; omega
        have l52 : wm.val % 16 < a52.val.length := by rw [a52.property]; show wm.val % 16 < 16; omega
        have l54 : wm.val % 16 < a54.val.length := by rw [a54.property]; show wm.val % 16 < 16; omega
        by_cases heq : w = wm.val
        · subst heq
          simp only [ha51e, ha53e, ha55e, gs_self _ _ _ lc, gs_self _ _ _ lx, gs_self _ _ _ ly, gs_self _ _ _ lz,
            Std.Array.set_val_eq, hmod, hi39v]
          simp only [gs_self _ _ _ l50, gs_self _ _ _ l52, gs_self _ _ _ l54,
            i32_cast_i16_val_sp i38 hx_b.1 hx_b.2, i32_cast_i16_val_sp i42 hy_b.1 hy_b.2,
            i32_cast_i16_val_sp i45 hz_b.1 hz_b.2, hi38v, hi42v, hi45v, and_self]
        · have hlt_w : w < wm.val := by omega
          rw [gs_ne _ _ _ _ heq]
          obtain ⟨_, _, _, _, _, hx0, hy0, hz0, _, _⟩ := hmp_bwd w hlt_w
          by_cases hdiv : w / 16 = wm.val / 16
          · have hneq : w % 16 ≠ wm.val % 16 := by omega
            rw [hfb0p.1, hi39v] at ha51e
            rw [hfb1p.1, hi39v] at ha53e
            rw [hfb2p.1, hi39v] at ha55e
            simp only [hdiv, gs_self _ _ _ lx, gs_self _ _ _ ly, gs_self _ _ _ lz]
            simp only [ha51e, ha53e, ha55e, Std.Array.set_val_eq, hmod, gs_ne _ _ _ _ hneq]
            rw [hdiv] at hx0 hy0 hz0
            exact ⟨hx0, hy0, hz0⟩
          · simp only [gs_ne _ _ _ _ hdiv]
            exact ⟨hx0, hy0, hz0⟩
      -- Note: `ent_dist` only reads `s.gw.{w_ex, w_ey, w_ez, w_ne2, w_fx, w_fy, w_fz}`
      have hed_nn : 0 ≤ i48.val := by
        -- `ent_dist` returns either `1` or a min starting at `WINF` of sums of absolute values
        obtain ⟨R0, hR0, hE0⟩ := hR_of_idx idx.val hlt' hused_t
        rw [← hs2e] at hE0
        refine (U2rs.WalkTables.ent_dist_le _ i38 i42 i45 s2.val.toNat R0 (by omega)
          hi38v hi42v hi45v hwinf hR0 ?_ hi48).1
        exact hE0
      dsimp (config := {zetaDelta := true}) only [SInv]
      refine ⟨⟨by omega, by omega, by omega, by omega, hv_new_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
      · intro p hp
        rw [hv_new_get]
        by_cases hps : p = s2.val.toNat
        · subst hps; rw [if_pos rfl, hor_props.1, hi53_eq_cinf]
        · rw [if_neg hps]; exact hvc_b7 p hp
      · intro p hp hall
        rw [hv_new_get]
        have hps : p ≠ s2.val.toNat := fun he => hall idx.val (by omega) (by rw [← hs2e]; exact he.symm)
        rw [if_neg hps]
        exact hvc_unt p hp (fun j hj => hall j (by omega))
      · intro t ht
        rw [ha62e, Std.Array.set_val_eq, gs_ne _ _ _ _ (by omega)]
        exact hwcl_old t ht
      · intro p hp hne
        rw [hv_new_get] at hne
        by_cases hps : p = s2.val.toNat
        · subst hps
          exact ⟨ncl.val, by omega, by omega, by
            rw [ha62e, Std.Array.set_val_eq, gs_self _ _ _ (by show ncl.val < wcl.val.length; rw [wcl.property]; show ncl.val < 64; omega)]; omega⟩
        · rw [if_neg hps] at hne
          obtain ⟨t, ht1, ht2, htp⟩ := hvc_rec p hp hne
          exact ⟨t, ht1, by omega, by
            rw [ha62e, Std.Array.set_val_eq, gs_ne _ _ _ _ (by omega)]; exact htp⟩
      · intro j hj hju
        rw [hmp'e, ha56e, ha61e]
        simp only [Std.Array.set_val_eq]
        by_cases hjeq : j = idx.val
        · subst hjeq
          rw [gs_self _ _ _ (by show idx.val < mp.val.length; rw [mp.property]; show idx.val < 64; omega),
            gs_self _ _ _ (by show wm.val < wc.val.length; rw [wc.property]; show wm.val < 64; omega),
            gs_self _ _ _ (by show wm.val < wcov.val.length; rw [wcov.property]; show wm.val < 64; omega)]
          refine ⟨by omega, hs2e, fun k hk => ?_⟩
          show ((UScalar.cast .U8 c1).val.testBit k) = _
          rw [hcast_c1]
          exact hc1_bits k hk
        · rw [gs_ne _ _ _ _ hjeq]
          obtain ⟨hmj, hwcj, hcovj⟩ := hmp_fwd j (by omega) hju
          rw [gs_ne _ _ _ _ (by omega), gs_ne _ _ _ _ (by omega)]
          exact ⟨by omega, hwcj, hcovj⟩
      · intro w hw
        rw [ha56e, ha61e, hmp'e]
        simp only [Std.Array.set_val_eq]
        by_cases hweq : w = wm.val
        · subst hweq
          obtain ⟨hxw, hyw, hzw⟩ := hcoord_new wm.val (by omega)
          rw [ha56e, Std.Array.set_val_eq, gs_self _ _ _ (by show wm.val < wc.val.length; rw [wc.property]; show wm.val < 64; omega)] at hxw hyw hzw
          refine ⟨idx.val, by omega, hused_t,
            by rw [gs_self _ _ _ (by show idx.val < mp.val.length; rw [mp.property]; show idx.val < 64; omega)],
            by rw [gs_self _ _ _ (by show wm.val < wc.val.length; rw [wc.property]; show wm.val < 64; omega), hs2e],
            by rw [gs_self _ _ _ (by show wm.val < wc.val.length; rw [wc.property]; show wm.val < 64; omega)]; exact hxw,
            by rw [gs_self _ _ _ (by show wm.val < wc.val.length; rw [wc.property]; show wm.val < 64; omega)]; exact hyw,
            by rw [gs_self _ _ _ (by show wm.val < wc.val.length; rw [wc.property]; show wm.val < 64; omega)]; exact hzw,
            fun k hk => ?_, ?_⟩
          · rw [gs_self _ _ _ (by show wm.val < wcov.val.length; rw [wcov.property]; show wm.val < 64; omega)]
            show ((UScalar.cast .U8 c1).val.testBit k) = _
            rw [hcast_c1]; exact hc1_bits k hk
          · rw [gs_self _ _ _ (by show wm.val < wc.val.length; rw [wc.property]; show wm.val < 64; omega),
              gs_self _ _ _ (by show wm.val < wcov.val.length; rw [wcov.property]; show wm.val < 64; omega),
              hv_new_get, if_pos rfl, hor_props.2]
        · have hwlt : w < wm.val := by omega
          obtain ⟨j, hj, hju, hmj, hwcj, _, _, _, hcovj, hciv⟩ := hmp_bwd w hwlt
          obtain ⟨hxw, hyw, hzw⟩ := hcoord_new w (by omega)
          rw [ha56e, Std.Array.set_val_eq, gs_ne _ _ _ _ hweq] at hxw hyw hzw
          refine ⟨j, by omega, hju,
            by rw [gs_ne _ _ _ _ (by omega)]; exact hmj,
            by rw [gs_ne _ _ _ _ hweq]; exact hwcj,
            by rw [gs_ne _ _ _ _ hweq]; exact hxw,
            by rw [gs_ne _ _ _ _ hweq]; exact hyw,
            by rw [gs_ne _ _ _ _ hweq]; exact hzw,
            by rw [gs_ne _ _ _ _ hweq]; exact hcovj, ?_⟩
          have hne_s2 : (wc.val[w]!).val.toNat ≠ s2.val.toNat := by
            intro he; apply hnodup j idx.val (by omega) hlt' (by omega)
            rw [← hwcj, ← hs2e]
            exact IScalar.eq_of_val_eq (by
              have hjr := hcell_rng j (by omega)
              rw [← hwcj] at hjr; omega)
          rw [gs_ne _ _ _ _ hweq, gs_ne _ _ _ _ hweq, hv_new_get, if_neg hne_s2]
          exact hciv
      · intro w hw
        rw [ha60e, ha56e]
        simp only [Std.Array.set_val_eq]
        by_cases hweq : w = wm.val
        · subst hweq
          rw [gs_self _ _ _ (by show wm.val < wst.val.length; rw [wst.property]; show wm.val < 64; omega),
            gs_self _ _ _ (by show wm.val < wc.val.length; rw [wc.property]; show wm.val < 64; omega)]
          refine ⟨hed_nn, fun R_rem hR1 hEnt =>
            (U2rs.WalkTables.ent_dist_le _ i38 i42 i45 s2.val.toNat R_rem (by omega)
              hi38v hi42v hi45v hwinf hR1 ?_ hi48).2⟩
          exact hEnt
        · rw [gs_ne _ _ _ _ hweq, gs_ne _ _ _ _ hweq]
          exact hst_ok w (by omega)
    · simp only [hnz, Bool.false_eq_true, ite_false] at hbody
      obtain ⟨idx1, hidx1, hbody⟩ := U2rs.WalkTablesPrep.bind_eq_ok hbody
      replace hbody := Aeneas.Std.Result.ok_injective hbody
      subst hbody
      have hidx1v : idx1.val = idx.val + 1 := usize_add_ok_sp idx 1#usize hidx1
      have hused_f : used.bv.getLsbD idx.val = false := by
        cases hb : used.bv.getLsbD idx.val
        · rfl
        · exfalso; exact absurd (hbit_iff.mpr hb) hnz
      dsimp (config := {zetaDelta := true}) only [SInv]
      refine ⟨⟨by omega, by omega, hncl_eq, hncl_64, hvc_len, hvc_b7,
        fun p hp hall => hvc_unt p hp (fun j hj => hall j (by omega)),
        hwcl_old, hvc_rec,
        fun j hj hju => ?_,
        fun w hw => ?_, hst_ok⟩, by omega⟩
      · by_cases hjeq : j = idx.val
        · subst hjeq; rw [hused_f] at hju; cases hju
        · exact hmp_fwd j (by omega) hju
      · obtain ⟨j, hj, hju, rest⟩ := hmp_bwd w hw
        exact ⟨j, by omega, hju, rest⟩
  · simp only [hlt, Bool.false_eq_true, ite_false] at hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    have hieq : idx.val = m.val := by scalar_tac
    rw [hieq] at hwm_le hmp_fwd hmp_bwd
    exact ⟨hwm_le, hncl_eq, hncl_64, hvc_len, hvc_b7, hwcl_old, hvc_rec, hmp_fwd, hmp_bwd, hst_ok⟩

