import U2rs.Proofs.WalkDfs.SitesProof

/-! # The site table that `gw_sites` builds -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkFinish
open U2rs.WalkDfs U2rs.WalkTablesPrep

/-- one kept mask over the collected sites becomes the mask over the listed sites -/
theorem loop1_loop0_iff (map1 : Array Std.Usize 64#usize) (x0 : Std.U64)
    (hmap : ∀ idx, x0.bv.getLsbD idx = true → idx < 64 ∧ (map1.val[idx]!).val < 64) {b1 : Std.U64}
    (hok : u2rs.gw3.Search.gw_sites_loop1_loop0 map1 0#u64 x0 = ok b1) :
    ∀ w, b1.bv.getLsbD w = true ↔ ∃ idx, x0.bv.getLsbD idx = true ∧ (map1.val[idx]!).val = w := by
  unfold u2rs.gw3.Search.gw_sites_loop1_loop0 at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_sites_loop1_loop0.body map1 p.1 p.2)
    (fun p => p.2.val)
    (fun p => (∀ k, p.2.bv.getLsbD k = true → x0.bv.getLsbD k = true) ∧
      ∀ w, (p.1.bv.getLsbD w = true ∨ ∃ idx, p.2.bv.getLsbD idx = true ∧ (map1.val[idx]!).val = w) ↔
        ∃ idx, x0.bv.getLsbD idx = true ∧ (map1.val[idx]!).val = w)
    (fun r => ∀ w, r.bv.getLsbD w = true ↔ ∃ idx, x0.bv.getLsbD idx = true ∧ (map1.val[idx]!).val = w)
    ?_ (0#u64, x0) b1 ⟨fun _ h => h, fun w => by simp⟩ hok
  rintro ⟨b, x⟩ cf ⟨hsub, hinv⟩ hbody
  dsimp only at hsub hinv hbody
  unfold u2rs.gw3.Search.gw_sites_loop1_loop0.body at hbody
  by_cases hnz : x != 0#u64
  · simp only [hnz, ite_true] at hbody
    have hx_nz : x.val ≠ 0 := fun h0 => (bne_iff_ne.mp hnz) (UScalar.eq_of_val_eq h0)
    obtain ⟨tz, htz, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨xm1, hxm1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨mi, hmi, hbody⟩ := bind_eq_ok hbody
    obtain ⟨sh, hsh, hbody⟩ := bind_eq_ok hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    obtain ⟨tz', htz', htz_nz, _⟩ := U2rs.StdSpecs.u64_trailing_zeros_spec x
    rw [htz'] at htz; replace htz := Aeneas.Std.Result.ok_injective htz; subst htz
    obtain ⟨htz_lt, htz_bit, htz_low⟩ := htz_nz hx_nz
    have hcu_v : (UScalar.cast UScalarTy.Usize tz').val = tz'.val := by
      rw [UScalar.cast_val_eq]
      refine Nat.mod_eq_of_lt (lt_of_lt_of_le (show tz'.val < 2 ^ 32 by omega) (Nat.pow_le_pow_right (by omega) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))
    have htz0 : x0.bv.getLsbD tz'.val = true := hsub _ htz_bit
    have hxm1v : xm1.val = x.val - 1 := by
      have := UScalar.sub_equiv x 1#u64; rw [hxm1] at this
      have h1 := this.2.1; simp at h1 ⊢; omega
    obtain ⟨hdec, hhigh⟩ := U2rs.WalkTables.u64_clear_lsb x xm1 tz' hx_nz hxm1v htz_lt htz_bit htz_low
    have hmie : mi = map1.val[tz'.val]! := by
      have hlt : (UScalar.cast UScalarTy.Usize tz').val < map1.val.length := by
        rw [map1.property, hcu_v]; show tz'.val < 64; omega
      have hs := Aeneas.Std.Array.index_usize_spec map1 (UScalar.cast .Usize tz') hlt
      rw [ok_of_spec hs hmi, ← U2rs.gb _ _ hlt, hcu_v]
    have hmi_lt : mi.val < 64 := by rw [hmie]; exact (hmap _ htz0).2
    have hb1 := u64_or_shl_bit b mi hmi_lt hsh
    -- the bits of the new rest
    have hsub' : ∀ k, (x &&& xm1).bv.getLsbD k = true → x.bv.getLsbD k = true := by
      intro k hk
      rw [UScalar.bv_and, BitVec.getLsbD_and, Bool.and_eq_true] at hk
      exact hk.1
    have hkeep : ∀ k, x.bv.getLsbD k = true → k ≠ tz'.val → (x &&& xm1).bv.getLsbD k = true := by
      intro k hk hne
      have : tz'.val < k := by
        rcases Nat.lt_trichotomy k tz'.val with h | h | h
        · rw [htz_low k h] at hk; cases hk
        · exact absurd h hne
        · exact h
      rw [hhigh k this]; exact hk
    refine ⟨⟨fun k hk => hsub k (hsub' k hk), fun w => ?_⟩, hdec⟩
    rw [hb1, ← hinv w]
    constructor
    · rintro ((h | h) | ⟨idx, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨tz'.val, htz_bit, by rw [← hmie]; exact h.symm⟩
      · exact Or.inr ⟨idx, hsub' _ h1, h2⟩
    · rintro (h | ⟨idx, h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · by_cases e : idx = tz'.val
        · exact Or.inl (Or.inr (by rw [← h2, e, hmie]))
        · exact Or.inr ⟨idx, hkeep idx h1 e, h2⟩
  · simp only [hnz, Bool.false_eq_true, ite_false] at hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    have hx0 : x.val = 0 := by
      have : x = 0#u64 := by by_contra hc; exact hnz (bne_iff_ne.mpr hc)
      rw [this]; rfl
    intro w
    rw [← hinv w]
    refine ⟨Or.inl, fun h => h.resolve_right ?_⟩
    rintro ⟨idx, h1, -⟩
    have : x.bv.getLsbD idx = false := by
      show x.val.testBit idx = false
      rw [hx0, Nat.zero_testBit]
    rw [this] at h1; cases h1

theorem loop1_iff (w_ob : Array Std.U64 10#usize) (keep : Array Std.U64 224#usize) (kk : Std.Usize)
    (map1 : Array Std.Usize 64#usize) (hkk : kk.val ≤ 10)
    (hmap : ∀ j < kk.val, ∀ idx, (keep.val[j]!).bv.getLsbD idx = true → idx < 64 ∧ (map1.val[idx]!).val < 64)
    {a7 : Array Std.U64 10#usize} (hok : u2rs.gw3.Search.gw_sites_loop1 w_ob keep kk map1 0#usize = ok a7) :
    ∀ j < kk.val, ∀ w, (a7.val[j]!).bv.getLsbD w = true ↔
      ∃ idx, (keep.val[j]!).bv.getLsbD idx = true ∧ (map1.val[idx]!).val = w := by
  unfold u2rs.gw3.Search.gw_sites_loop1 at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_sites_loop1.body keep kk map1 p.1 p.2)
    (fun p => kk.val - p.2.val)
    (fun p => p.2.val ≤ kk.val ∧ ∀ j < p.2.val, ∀ w, (p.1.val[j]!).bv.getLsbD w = true ↔
      ∃ idx, (keep.val[j]!).bv.getLsbD idx = true ∧ (map1.val[idx]!).val = w)
    (fun r => ∀ j < kk.val, ∀ w, (r.val[j]!).bv.getLsbD w = true ↔
      ∃ idx, (keep.val[j]!).bv.getLsbD idx = true ∧ (map1.val[idx]!).val = w)
    ?_ (w_ob, 0#usize) a7 ⟨Nat.zero_le _, fun _ h => by simp at h⟩ hok
  rintro ⟨ob, j⟩ cf ⟨hjle, hinv⟩ hbody
  dsimp only at hjle hinv hbody
  unfold u2rs.gw3.Search.gw_sites_loop1.body at hbody
  by_cases hjlt : j < kk
  · simp only [hjlt, ite_true] at hbody
    have hjlt' : j.val < kk.val := hjlt
    obtain ⟨x, hx, hbody⟩ := bind_eq_ok hbody
    obtain ⟨b, hb, hbody⟩ := bind_eq_ok hbody
    obtain ⟨ob1, hob1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨j1, hj1, hbody⟩ := bind_eq_ok hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    have hxe : x = keep.val[j.val]! := by
      have hl : j.val < keep.val.length := by rw [keep.property]; show j.val < 224; omega
      have hs := Aeneas.Std.Array.index_usize_spec keep j hl
      rw [ok_of_spec hs hx, ← U2rs.gb _ _ hl]
    have hob1e : ob1 = ob.set j b := by
      have hs := Aeneas.Std.Array.update_spec ob j b (by show j.val < ob.val.length; rw [ob.property]; show j.val < 10; omega)
      rw [hob1] at hs; simpa only [WP.spec_ok] using hs
    have hj1v : j1.val = j.val + 1 := by
      have := UScalar.add_equiv j 1#usize; rw [hj1] at this; exact this.2.1
    have hb_spec := loop1_loop0_iff map1 x (by rw [hxe]; exact hmap j.val hjlt') hb
    refine ⟨⟨by show j1.val ≤ kk.val; omega, fun j' hj' w => ?_⟩, by show kk.val - j1.val < kk.val - j.val; omega⟩
    rw [hob1e, Std.Array.set_val_eq]
    by_cases heq : j' = j.val
    · subst heq
      rw [U2rs.gsetv _ _ _ _ (by rw [ob.property]; show j.val < 10; omega), if_pos rfl, ← hxe]
      exact hb_spec w
    · rw [U2rs.gsetv _ _ _ _ (by rw [ob.property]; show j.val < 10; omega), if_neg heq]
      exact hinv j' (by have : j' < j1.val := hj'; omega) w
  · simp only [hjlt, Bool.false_eq_true, ite_false] at hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    have hjeq : j.val = kk.val := by scalar_tac
    rw [← hjeq]; exact hinv

/-- what `gw_finish` reads of the site table -/
structure SiteTable (s s' : Srch) (m kk : Std.Usize) (used : Std.U64) : Prop where
  /-- the frame: `gw_sites` writes `cobl` and the site table only -/
  frame : s' = { s with cobl := s'.cobl, gw := { s.gw with
    w_m := s'.gw.w_m, w_x := s'.gw.w_x, w_y := s'.gw.w_y, w_z := s'.gw.w_z, w_cell := s'.gw.w_cell,
    w_st := s'.gw.w_st, w_cov := s'.gw.w_cov, w_ob := s'.gw.w_ob, w_cl := s'.gw.w_cl, w_ncl := s'.gw.w_ncl } }
  hm : s'.gw.w_m.val ≤ m.val
  site : ∀ wm < s'.gw.w_m.val, ∃ idx < m.val, used.bv.getLsbD idx = true ∧
    s'.gw.w_cell.val[wm]! = s.gw.cell_c.val[idx]! ∧
    ((s'.gw.w_x.val[wm / 16]!).val[wm % 16]!).val = L42.cx (s'.gw.w_cell.val[wm]!).val.toNat ∧
    ((s'.gw.w_y.val[wm / 16]!).val[wm % 16]!).val = L42.cy (s'.gw.w_cell.val[wm]!).val.toNat ∧
    ((s'.gw.w_z.val[wm / 16]!).val[wm % 16]!).val = L42.cz (s'.gw.w_cell.val[wm]!).val.toNat ∧
    (∀ j < kk.val, (s'.gw.w_cov.val[wm]!).bv.getLsbD j = (s.gw.keep.val[j]!).bv.getLsbD idx) ∧
    (s'.cobl.val[(s'.gw.w_cell.val[wm]!).val.toNat]!).val = (s'.gw.w_cov.val[wm]!).val
  cov_lt : ∀ wm < s'.gw.w_m.val, (s'.gw.w_cov.val[wm]!).val < 2 ^ kk.val
  listed : ∀ idx < m.val, used.bv.getLsbD idx = true →
    ∃ wm < s'.gw.w_m.val, s'.gw.w_cell.val[wm]! = s.gw.cell_c.val[idx]!
  distinct : ∀ a < s'.gw.w_m.val, ∀ b < s'.gw.w_m.val, a ≠ b →
    (s'.gw.w_cell.val[a]!).val.toNat ≠ (s'.gw.w_cell.val[b]!).val.toNat
  cell_rng : ∀ wm < s'.gw.w_m.val, 0 ≤ (s'.gw.w_cell.val[wm]!).val ∧ (s'.gw.w_cell.val[wm]!).val < 131072
  st : ∀ wm < s'.gw.w_m.val, 0 ≤ (s'.gw.w_st.val[wm]!).val ∧
    ∀ R_rem : Nat, 1 ≤ R_rem →
      ((∃ l < (16 : Nat), ((s.gw.w_ex.val[l]!) : Std.I16).val = L42.cx (s'.gw.w_cell.val[wm]!).val.toNat ∧
          ((s.gw.w_ey.val[l]!) : Std.I16).val = L42.cy (s'.gw.w_cell.val[wm]!).val.toNat ∧
          ((s.gw.w_ez.val[l]!) : Std.I16).val = L42.cz (s'.gw.w_cell.val[wm]!).val.toNat) ∨
       (0 < s.gw.w_ne2.val ∧ s.gw.w_ne2.val ≤ 32 ∧
          ∃ z < s.gw.w_ne2.val, ∃ c2 < 131072,
            ((s.gw.w_fx.val[z / 16]!).val[z % 16]!).val = L42.cx c2 ∧
            ((s.gw.w_fy.val[z / 16]!).val[z % 16]!).val = L42.cy c2 ∧
            ((s.gw.w_fz.val[z / 16]!).val[z % 16]!).val = L42.cz c2 ∧
            (L42.mdist (s'.gw.w_cell.val[wm]!).val.toNat c2 + 2 : Int) ≤ (R_rem : Int))) →
      (s'.gw.w_st.val[wm]!).val ≤ (R_rem : Int)
  ob : ∀ j < kk.val, ∀ w, (s'.gw.w_ob.val[j]!).bv.getLsbD w = true ↔
    ∃ idx, (s.gw.keep.val[j]!).bv.getLsbD idx = true ∧ ∃ wm < s'.gw.w_m.val, wm = w ∧
      s'.gw.w_cell.val[wm]! = s.gw.cell_c.val[idx]!
  cobl_len : s'.cobl.val.length = 131072
  cobl_bound : ∀ p < 131072, (s'.cobl.val[p]!).val < 2 ^ kk.val

/-- **`gw_sites` builds the site table** of the sites that a kept mask uses. -/
theorem gw_sites_full (s s' : Srch) (m kk : Std.Usize) (used : Std.U64)
    (hm : m.val ≤ 64) (hkk : kk.val ≤ 10)
    (hcobl_len : s.cobl.val.length = 131072)
    (hclean : ∀ p < 131072, s.cobl.val[p]! = 0#u16)
    (hncl0 : s.gw.w_ncl.val = 0)
    (hcell_rng : ∀ idx < m.val, 0 ≤ (s.gw.cell_c.val[idx]!).val ∧ (s.gw.cell_c.val[idx]!).val < 131072)
    (hnodup : ∀ i j, i < m.val → j < m.val → i ≠ j → s.gw.cell_c.val[i]! ≠ s.gw.cell_c.val[j]!)
    (hused : ∀ idx, used.bv.getLsbD idx = true ↔ ∃ j < kk.val, (s.gw.keep.val[j]!).bv.getLsbD idx = true)
    (hkeep_m : ∀ j < kk.val, ∀ idx, (s.gw.keep.val[j]!).bv.getLsbD idx = true → idx < m.val)
    (hok : u2rs.gw3.Search.gw_sites s m kk used = ok s') : SiteTable s s' m kk used := by
  unfold u2rs.gw3.Search.gw_sites at hok
  obtain ⟨⟨v, i, a, a1, a2, a3, a4, a5, a6, i1, map1⟩, hl0, hok⟩ := bind_eq_ok hok
  obtain ⟨a7, hl1, hok⟩ := bind_eq_ok hok
  have e := Aeneas.Std.Result.ok_injective hok
  subst e
  obtain ⟨hi_le, -, -, hv_len, -, -, hmap_fwd, hmap_bwd, hst, hvc_unt, hcov_lt⟩ :=
    gw_sites_loop0_spec_core s m kk used hm hkk hcobl_len hclean hncl0 hcell_rng
      (by unfold u2rs.gw3.WINF; decide) hnodup hl0
  have husedm : ∀ idx, used.bv.getLsbD idx = true → idx < m.val := by
    intro idx h
    obtain ⟨j, hj, hk⟩ := (hused idx).mp h
    exact hkeep_m j hj idx hk
  have h1 := loop1_iff s.gw.w_ob s.gw.keep kk map1 hkk (fun j hj idx hk => by
    have him := hkeep_m j hj idx hk
    have := (hmap_fwd idx him ((hused idx).mpr ⟨j, hj, hk⟩)).1
    exact ⟨by omega, by omega⟩) hl1
  have hcell : ∀ wm < i.val, ∃ idx < m.val, used.bv.getLsbD idx = true ∧ (map1.val[idx]!).val = wm ∧
      a3.val[wm]! = s.gw.cell_c.val[idx]! := by
    intro wm hwm
    obtain ⟨idx, a, b, c, d, -⟩ := hmap_bwd wm hwm
    exact ⟨idx, a, b, c, d⟩
  refine
    { frame := rfl, hm := hi_le, site := ?_, cov_lt := hcov_lt, listed := ?_, distinct := ?_, cell_rng := ?_,
      st := hst, ob := ?_, cobl_len := hv_len.trans hcobl_len, cobl_bound := ?_ }
  · intro wm hwm
    obtain ⟨idx, hidx, hu, -, hc, hx, hy, hz, hcov, hci⟩ := hmap_bwd wm hwm
    exact ⟨idx, hidx, hu, hc, hx, hy, hz, hcov, hci⟩
  · intro idx hidx hu
    obtain ⟨hlt, hc, -⟩ := hmap_fwd idx hidx hu
    exact ⟨_, hlt, hc⟩
  · intro x hx y hy hne h
    obtain ⟨ix, hix, -, hmx, hcx⟩ := hcell x hx
    obtain ⟨iy, hiy, -, hmy, hcy⟩ := hcell y hy
    change (a3.val[x]!).val.toNat = (a3.val[y]!).val.toNat at h
    rw [hcx, hcy] at h
    have hne' : ix ≠ iy := fun e => hne (by rw [← hmx, ← hmy, e])
    apply hnodup ix iy hix hiy hne'
    have a := hcell_rng ix hix
    have b := hcell_rng iy hiy
    exact IScalar.eq_of_val_eq (by omega)
  · intro wm hwm
    obtain ⟨idx, hidx, -, -, hc⟩ := hcell wm hwm
    change 0 ≤ (a3.val[wm]!).val ∧ (a3.val[wm]!).val < 131072
    rw [hc]; exact hcell_rng idx hidx
  · intro j hj w
    change (a7.val[j]!).bv.getLsbD w = true ↔ _
    rw [h1 j hj w]
    constructor
    · rintro ⟨idx, hk, hmw⟩
      obtain ⟨hlt, hc, -⟩ := hmap_fwd idx (hkeep_m j hj idx hk) ((hused idx).mpr ⟨j, hj, hk⟩)
      exact ⟨idx, hk, _, hlt, hmw, hc⟩
    · rintro ⟨idx, hk, wm, hwm, hww, hc⟩
      refine ⟨idx, hk, ?_⟩
      have him := hkeep_m j hj idx hk
      obtain ⟨hlt, hc', -⟩ := hmap_fwd idx him ((hused idx).mpr ⟨j, hj, hk⟩)
      -- the site of `idx` is unique, since the cells are distinct
      rw [← hww]
      by_contra hne
      obtain ⟨ix, hix, -, hmx, hcx⟩ := hcell _ hlt
      obtain ⟨iy, hiy, -, hmy, hcy⟩ := hcell wm hwm
      have e1 : s.gw.cell_c.val[ix]! = s.gw.cell_c.val[idx]! := by rw [← hcx, hc']
      have e2 : s.gw.cell_c.val[iy]! = s.gw.cell_c.val[idx]! := by
        rw [← hcy]; exact hc
      have f1 : ix = idx := by
        by_contra h; exact hnodup ix idx hix him h e1
      have f2 : iy = idx := by
        by_contra h; exact hnodup iy idx hiy him h e2
      exact hne (by rw [← hmy, f2])
  · intro p hp
    change (v.val[p]!).val < 2 ^ kk.val
    by_cases h : ∀ j < m.val, used.bv.getLsbD j = true → (s.gw.cell_c.val[j]!).val.toNat ≠ p
    · rw [hvc_unt p (by omega) h, hclean p hp]
      exact Nat.two_pow_pos _
    · push_neg at h
      obtain ⟨j, hj, hu, e⟩ := h
      obtain ⟨hlt, hc, -⟩ := hmap_fwd j hj hu
      obtain ⟨_, _, _, _, _, _, _, _, _, hci⟩ := hmap_bwd _ hlt
      rw [hc, e] at hci
      rw [hci]; exact hcov_lt _ hlt

end U2rs.WalkFinish
