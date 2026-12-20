import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks

/-! # (D3 part 1) Setup-phase array and frame specs for `gwalk3`

Under the Surface D partial-correctness convention ("the run returned `ok`", `SPRINT.md`), this file
proves exact specifications for the setup functions of `gwalk3` before `w_prep_bv` / `wc_prep`:
1. `find_cell_spec`, `ray_full_check_frame`, `gw_collect_spec`:
   * `gw_collect` never returns status `2` (dead) when every pending obligation has a site within
     `mdist hd s + mdist s tl ≤ r1` (`gap_obl_site` from D1).
   * When `status = 0`, records the exact site-table (`cell_c`) and obligation-mask (`msk`) invariant
     and preserves `CinfClean` (only `gw.cell_c`, `gw.msk`, and `st` change).
2. `gw_dominated_spec`, `keep_shift_spec`, `gw_insert_keep_spec`, `gw_dominate_spec`:
   * `gw_dominate` keeps at most `GWKU = 6` masks, every kept mask equals some input `msk[j]`
     (`j < k`), and preserves `CinfClean` (only `gw.keep`, `gw.ksz` change).
3. `gw_entry1_spec`, `gw_f2_has_spec`, `gw_f2_push_spec`, `gw_entry2_from_spec`, `gw_entry2_spec`,
   `pad_lanes_spec`, `gw_entries_spec`:
   * `gw_entries` returns `dead = false` whenever a valid entry-1 cell (`IsEntry1`, e.g. `q_{r1-1}`)
     exists, records it in `w_ex/y/z[0..w_ne)` (with `1000` padding in `[w_ne..16)`), and records
     every valid entry-2 cell (`IsEntry2`, e.g. `q_{r1-2}`) in `w_f2[0..w_ne2)` and `w_fx/y/z`.
4. `gwalk3_body_used_spec`, `CinfTracked`, `cinf_clear_restores_clean`, `gw_sites_spec`:
   * `gw_sites` records every cell whose low 7 `cinf` bits it modifies into `w_cl[0..w_ncl)` and
     never alters bit 7 of `cinf`, so clearing the low 7 bits along `w_cl` restores `CinfClean`
     (and restores `cinf` identically).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkTablesPrep

/-! ## 1. `= ok` extraction helpers, scalar lemmas, and frame predicates -/

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {r : β}
    (h : (x >>= f) = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | fail _ => cases h
  | div => cases h

theorem ok_of_spec {α : Type} {e : Result α} {P : α → Prop} {r : α}
    (hs : e ⦃ x => P x ⦄) (he : e = ok r) : P r := by
  rw [he] at hs
  simpa [WP.spec_ok] using hs

/-- Partial-correctness loop induction for Aeneas `loop` using a decreasing `Nat` measure. -/
theorem loop_ok_decr_nat {α β : Type} (body : α → Result (ControlFlow α β))
    (meas : α → Nat) (Inv : α → Prop) (Post : β → Prop)
    (hstep : ∀ x cf, Inv x → body x = ok cf →
      match cf with
      | .cont x' => Inv x' ∧ meas x' < meas x
      | .done y => Post y) :
    ∀ x y, Inv x → loop body x = ok y → Post y := by
  suffices H : ∀ n x y, meas x ≤ n → Inv x → loop body x = ok y → Post y from
    fun x y hI hok => H (meas x) x y (le_refl _) hI hok
  intro n
  induction n with
  | zero =>
    intro x y hm hI hok
    rw [Aeneas.Std.loop.eq_1] at hok
    obtain ⟨cf, hbody, hrest⟩ := bind_eq_ok hok
    have hs := hstep x cf hI hbody
    cases cf with
    | cont x' => exact absurd hs.2 (by omega)
    | done y' =>
      simp only [ok.injEq] at hrest
      subst hrest
      exact hs
  | succ n ih =>
    intro x y hm hI hok
    rw [Aeneas.Std.loop.eq_1] at hok
    obtain ⟨cf, hbody, hrest⟩ := bind_eq_ok hok
    have hs := hstep x cf hI hbody
    cases cf with
    | cont x' => exact ih x' y (by omega) hs.1 hrest
    | done y' =>
      simp only [ok.injEq] at hrest
      subst hrest
      exact hs

/-- Signed grid offset matching `u2rs.cfg.DELTA`. -/
def stepDelta : Nat → Int
  | 0 => 1
  | 1 => -1
  | 2 => 64
  | 3 => -64
  | 4 => 4096
  | _ => -4096

theorem cfg_DELTA_val (k : Nat) (hk : k < 6) :
    (u2rs.cfg.DELTA.val[k]!).val = stepDelta k := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem cfg_GWKU_val : u2rs.cfg.GWKU.val = 6 := by decide

theorem i32_hcast_usize_val (k : Std.I32) (h0 : 0 ≤ k.val) :
    (IScalar.hcast UScalarTy.Usize k).val = k.val.toNat := by
  have hs : lift (IScalar.hcast UScalarTy.Usize k) ⦃ r => r.val = k.val.toNat ⦄ := by
    step*
    omega
  exact ok_of_spec hs rfl

theorem usize_hcast_i32_val (m : Std.Usize) (hm : m.val < 2 ^ 31) :
    (UScalar.hcast IScalarTy.I32 m).val = (m.val : Int) := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits, Int.bmod]
  norm_num
  split_ifs <;> omega

theorem i32_cast_i16_val (x : Std.I32) (h1 : -32768 ≤ x.val) (h2 : x.val ≤ 32767) :
    (IScalar.cast IScalarTy.I16 x).val = x.val := by
  have hs : lift (IScalar.cast IScalarTy.I16 x) ⦃ r => r.val = x.val ⦄ := by
    first
    | (step*; all_goals first | scalar_tac | omega)
    | (simp only [lift, WP.spec_ok]; rw [IScalar.cast_val_eq];
       simp only [IScalarTy.numBits, Int.bmod]; norm_num; split_ifs <;> omega)
  exact ok_of_spec hs rfl

theorem i32_xor_one_val (x : Std.I32) (h0 : 0 ≤ x.val) (h6 : x.val < 6) :
    (x ^^^ 1#i32).val = ((x.val.toNat ^^^ 1 : Nat) : Int) := by
  rcases (show x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 by omega) with
    h | h | h | h | h | h
  · have hx : x = 0#i32 := IScalar.eq_of_val_eq h; subst hx; decide
  · have hx : x = 1#i32 := IScalar.eq_of_val_eq h; subst hx; decide
  · have hx : x = 2#i32 := IScalar.eq_of_val_eq h; subst hx; decide
  · have hx : x = 3#i32 := IScalar.eq_of_val_eq h; subst hx; decide
  · have hx : x = 4#i32 := IScalar.eq_of_val_eq h; subst hx; decide
  · have hx : x = 5#i32 := IScalar.eq_of_val_eq h; subst hx; decide

theorem nat_and_15 (n : Nat) : n &&& 15 = n % 16 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 4

theorem usize_and_15_val (z : Std.Usize) : (z &&& 15#usize).val = z.val % 16 := by
  have h1 : (z &&& 15#usize).val = z.val &&& (15#usize).val := by
    show (z &&& 15#usize).bv.toNat = z.bv.toNat &&& (15#usize).bv.toNat
    rw [UScalar.bv_and, BitVec.toNat_and]
  have h15 : (15#usize).val = 15 := by scalar_tac
  rw [h1, h15, nat_and_15]

theorem usize_shr_4_eq_ok (z r : Std.Usize) (hz : z.val < 32) (h : z >>> 4#i32 = ok r) :
    r.val = z.val / 16 := by
  have hs : z >>> 4#i32 ⦃ y => y.val = z.val / 16 ⦄ := by
    step*
    all_goals first | scalar_tac | (try rw [Nat.shiftRight_eq_div_pow]; omega)
  exact ok_of_spec hs h

theorem u8_and_128_eq_zero_iff (b : Std.U8) :
    (b &&& 128#u8) = 0#u8 ↔ (b.val &&& 128) = 0 := by
  have hval : (b &&& 128#u8).val = b.val &&& 128 := by
    show (b &&& 128#u8).bv.toNat = b.bv.toNat &&& (128#u8).bv.toNat
    rw [UScalar.bv_and, BitVec.toNat_and]
  constructor
  · intro h; rw [← hval, h]; rfl
  · intro h; apply UScalar.eq_of_val_eq; rw [hval]; exact h

theorem u8_and_128_val (b : Std.U8) : (b &&& 128#u8).val = b.val &&& 128 := by
  show (b &&& 128#u8).bv.toNat = b.bv.toNat &&& (128#u8).bv.toNat
  rw [UScalar.bv_and, BitVec.toNat_and]

theorem u8_and_127_val (b : Std.U8) : (b &&& 127#u8).val = b.val &&& 127 := by
  show (b &&& 127#u8).bv.toNat = b.bv.toNat &&& (127#u8).bv.toNat
  rw [UScalar.bv_and, BitVec.toNat_and]

/-- If `b0` has its low 7 bits clear and `b` has the same bit 7 as `b0`, then `b &&& 128#u8 = b0`. -/
theorem u8_clear_low7_eq {b0 b : Std.U8}
    (hclean : (b0.val &&& 127) = 0) (hbit7 : (b.val &&& 128) = (b0.val &&& 128)) :
    b &&& 128#u8 = b0 := by
  apply UScalar.eq_of_val_eq
  show (b &&& 128#u8).bv.toNat = b0.bv.toNat
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [UScalar.bv_and, BitVec.getLsbD_and]
  have h0_low : ∀ k < 7, b0.bv.getLsbD k = false := by
    intro k hk
    have ht : (b0.val &&& 127).testBit k = false := by rw [hclean]; simp
    rw [Nat.testBit_and] at ht
    have h127 : (127 : Nat).testBit k = true := by
      have : (127 : Nat) = 2 ^ 7 - 1 := by norm_num
      rw [this, Nat.testBit_two_pow_sub_one]
      simp [hk]
    rw [h127, Bool.and_true] at ht
    exact ht
  have hbit7_eq : b.bv.getLsbD 7 = b0.bv.getLsbD 7 := by
    have ht := congrArg (fun n => n.testBit 7) hbit7
    simp only [Nat.testBit_and] at ht
    have h128 : (128 : Nat).testBit 7 = true := by decide
    rw [h128, Bool.and_true, Bool.and_true] at ht
    exact ht
  by_cases hj7 : j < 7
  · have h128j : (128#u8).bv.getLsbD j = false := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h128j, Bool.and_false, h0_low j hj7]
  · have heq7 : j = 7 := by omega
    subst heq7
    have h128_7 : (128#u8).bv.getLsbD 7 = true := by decide
    rw [h128_7, Bool.and_true, hbit7_eq]

theorem u8_and_128_clean (b : Std.U8) : ((b &&& 128#u8).val &&& 127) = 0 := by
  rw [u8_and_128_val]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_cases hj : j < 8
  · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp +decide
  · have h127 : (127 : Nat).testBit j = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 127 < 2 ^ 8)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h127, Bool.and_false]

/-- Every neighbor `c - stepDelta k` (`k < 6`) of an `allowedR` cell lies in `[0, 131072)`. -/
theorem allowedR_nb_in_range {c : Nat} (halw : allowedR c = true) (k : Nat) (hk : k < 6) :
    0 ≤ (c : Int) - stepDelta k ∧ (c : Int) - stepDelta k < 131072 := by
  unfold allowedR at halw
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at halw
  try unfold L42.cx at halw
  try unfold L42.cy at halw
  try unfold L42.cz at halw
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [stepDelta]; omega)

/-- Specification hypothesis for `u2rs.cfg.mdist` (supplied by `Geometry.mdist_spec`). -/
def MdistSpec : Prop :=
  ∀ a b : Std.I32, 0 ≤ a.val → a.val < 131072 → 0 ≤ b.val → b.val < 131072 →
    u2rs.cfg.mdist a b ⦃ r => r.val = (L42.mdist a.val.toNat b.val.toNat : Int) ⦄

/-- Specification hypothesis for `u2rs.search.Search.lt` (supplied by `Basic`/`Update2`). -/
def LtSpec : Prop :=
  ∀ (s : Srch) (i : Std.I32), -60 ≤ i.val → i.val ≤ 61 →
    u2rs.search.Search.lt s i ⦃ r => r = s.lb.val[(60 + i.val).toNat]! ⦄

/-- `CinfClean s`: the low 7 scratch bits of every `s.cinf[p]` byte are zero. -/
def CinfClean (s : Srch) : Prop :=
  ∀ p < s.cinf.val.length, ((s.cinf.val[p]!).val &&& 127) = 0

/-- Frame of the `gwalk3` setup phases prior to `gw_sites`: every field outside `gw` and `st`
(including `cinf`, `occ`, `allowed`, `obs`, `pend`, `hd`, `tl`, `nh`, `nt`, `lb`, `pb`, `cnt`,
`aot_l`, `c`) is untouched. -/
structure GwPrepFrame (s s' : Srch) : Prop where
  c : s'.c = s.c
  allowed : s'.allowed = s.allowed
  occ : s'.occ = s.occ
  cinf : s'.cinf = s.cinf
  pb : s'.pb = s.pb
  lb : s'.lb = s.lb
  nh : s'.nh = s.nh
  nt : s'.nt = s.nt
  cnt : s'.cnt = s.cnt
  fa : s'.fa = s.fa
  la : s'.la = s.la
  obs : s'.obs = s.obs
  nobs : s'.nobs = s.nobs
  pend : s'.pend = s.pend
  npend : s'.npend = s.npend
  hd : s'.hd = s.hd
  tl : s'.tl = s.tl
  cdef : s'.cdef = s.cdef
  zr4 : s'.zr4 = s.zr4
  rayidx : s'.rayidx = s.rayidx
  nlo : s'.nlo = s.nlo
  nhi : s'.nhi = s.nhi
  aot_l : s'.aot_l = s.aot_l

theorem GwPrepFrame.refl (s : Srch) : GwPrepFrame s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl⟩

theorem GwPrepFrame.trans {s1 s2 s3 : Srch}
    (h12 : GwPrepFrame s1 s2) (h23 : GwPrepFrame s2 s3) : GwPrepFrame s1 s3 where
  c := h23.c.trans h12.c
  allowed := h23.allowed.trans h12.allowed
  occ := h23.occ.trans h12.occ
  cinf := h23.cinf.trans h12.cinf
  pb := h23.pb.trans h12.pb
  lb := h23.lb.trans h12.lb
  nh := h23.nh.trans h12.nh
  nt := h23.nt.trans h12.nt
  cnt := h23.cnt.trans h12.cnt
  fa := h23.fa.trans h12.fa
  la := h23.la.trans h12.la
  obs := h23.obs.trans h12.obs
  nobs := h23.nobs.trans h12.nobs
  pend := h23.pend.trans h12.pend
  npend := h23.npend.trans h12.npend
  hd := h23.hd.trans h12.hd
  tl := h23.tl.trans h12.tl
  cdef := h23.cdef.trans h12.cdef
  zr4 := h23.zr4.trans h12.zr4
  rayidx := h23.rayidx.trans h12.rayidx
  nlo := h23.nlo.trans h12.nlo
  nhi := h23.nhi.trans h12.nhi
  aot_l := h23.aot_l.trans h12.aot_l

theorem GwPrepFrame.cinfClean {s s' : Srch} (hF : GwPrepFrame s s') (hC : CinfClean s) :
    CinfClean s' := by
  unfold CinfClean; rw [hF.cinf]; exact hC

/-! ## 2. Goal 1: `find_cell`, `ray_full_check`, and `gw_collect` -/

theorem find_cell_loop_spec (cell : Array Std.I32 64#usize) (m : Std.Usize) (s : Std.I32)
    (hm : m.val ≤ 64) {f : Std.I32}
    (hok : u2rs.gw3.Search.find_cell_loop cell m s (-1)#i32 0#usize = ok f) :
    (f.val < 0 ↔ ∀ j < m.val, cell.val[j]! ≠ s) ∧
    (0 ≤ f.val → f.val.toNat < m.val ∧ cell.val[f.val.toNat]! = s) := by
  unfold u2rs.gw3.Search.find_cell_loop at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.find_cell_loop.body cell m s p.1 p.2)
    (fun p => m.val - p.2.val)
    (fun p => p.2.val ≤ m.val ∧
      (p.1.val < 0 ↔ ∀ j < p.2.val, cell.val[j]! ≠ s) ∧
      (0 ≤ p.1.val → p.1.val.toNat < p.2.val ∧ cell.val[p.1.val.toNat]! = s))
    (fun r => (r.val < 0 ↔ ∀ j < m.val, cell.val[j]! ≠ s) ∧
      (0 ≤ r.val → r.val.toNat < m.val ∧ cell.val[r.val.toNat]! = s))
    ?_ ((-1)#i32, 0#usize) f ?_ hok
  · rintro ⟨f1, i⟩ cf ⟨hle, hneg, hpos⟩ hbody
    unfold u2rs.gw3.Search.find_cell_loop.body at hbody
    by_cases hilt : i < m
    · simp only [hilt, ite_true] at hbody
      have hilt' : i.val < m.val := by scalar_tac
      by_cases hfl : f1 < 0#i32
      · simp only [hfl, ite_true] at hbody
        have hfl' : f1.val < 0 := by scalar_tac
        obtain ⟨i1, hi1, hbody⟩ := bind_eq_ok hbody
        obtain ⟨f2, hf2, hbody⟩ := bind_eq_ok hbody
        obtain ⟨i2, hi2, hbody⟩ := bind_eq_ok hbody
        simp only [ok.injEq] at hbody
        subst hbody
        have hi1_eq : i1 = cell.val[i.val]! := by
          have hs : Array.index_usize cell i ⦃ r => r = cell.val[i.val]'(by simp; omega) ⦄ := by step
          rw [ok_of_spec hs hi1, gb _ _ (by simp; omega)]
        have hi2_val : i2.val = i.val + 1 := by
          have hs : i + 1#usize ⦃ r => r.val = i.val + 1 ⦄ := by step
          exact ok_of_spec hs hi2
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · by_cases heq : i1 = s
          · simp only [heq, ite_true, ok.injEq] at hf2
            subst hf2
            have hf2v : (UScalar.hcast IScalarTy.I32 i).val = (i.val : Int) :=
              usize_hcast_i32_val i (by omega)
            constructor
            · intro hlt; omega
            · intro hall; exfalso; exact hall i.val (by omega) (hi1_eq ▸ heq)
          · simp only [heq, ite_false, ok.injEq] at hf2
            subst hf2
            constructor
            · intro _ j hj
              by_cases hji : j = i.val
              · subst hji; rw [← hi1_eq]; exact heq
              · exact hneg.mp hfl' j (by omega)
            · intro _; exact hfl'
        · by_cases heq : i1 = s
          · simp only [heq, ite_true, ok.injEq] at hf2
            subst hf2
            have hf2v : (UScalar.hcast IScalarTy.I32 i).val = (i.val : Int) :=
              usize_hcast_i32_val i (by omega)
            intro _
            refine ⟨by omega, ?_⟩
            rw [show (UScalar.hcast IScalarTy.I32 i).val.toNat = i.val by omega, ← hi1_eq]
            exact heq
          · simp only [heq, ite_false, ok.injEq] at hf2
            subst hf2
            intro hge; omega
      · simp only [hfl, ite_false, ok.injEq] at hbody
        subst hbody
        have hfge : 0 ≤ f1.val := by scalar_tac
        obtain ⟨hft, hcell⟩ := hpos hfge
        refine ⟨⟨fun hlt => absurd hlt (by omega), fun hall => absurd hcell (hall _ (by omega))⟩,
          fun _ => ⟨by omega, hcell⟩⟩
    · simp only [hilt, ite_false, ok.injEq] at hbody
      subst hbody
      have hieq : i.val = m.val := by scalar_tac
      rw [← hieq]
      exact ⟨hneg, hpos⟩
  · refine ⟨by simp, ⟨fun _ j hj => by simp at hj, fun _ => by decide⟩, fun h => by exfalso; scalar_tac⟩

theorem find_cell_spec (cell : Array Std.I32 64#usize) (m : Std.Usize) (s : Std.I32)
    (hm : m.val ≤ 64) {f : Std.I32}
    (hok : u2rs.gw3.Search.find_cell cell m s = ok f) :
    (f.val < 0 ↔ ∀ j < m.val, cell.val[j]! ≠ s) ∧
    (0 ≤ f.val → f.val.toNat < m.val ∧ cell.val[f.val.toNat]! = s) :=
  find_cell_loop_spec cell m s hm hok

theorem ray_full_check_loop0_frame (s : Srch) (li nn : Std.Usize) (r1 : Std.I32)
    (c2 : Array Std.I32 64#usize) (m2 : Std.Usize) (full2 : Bool) (a2 : Std.Usize)
    (ha2 : a2.val ≤ nn.val) {res : Srch × Bool}
    (hok : u2rs.gw3.Search.ray_full_check_loop0 s li nn r1 c2 m2 full2 a2 = ok res) :
    res.1 = s := by
  unfold u2rs.gw3.Search.ray_full_check_loop0 at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.ray_full_check_loop0.body s li nn r1 p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => nn.val - p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ nn.val)
    (fun r => r.1 = s)
    ?_ (c2, m2, full2, a2) res ha2 hok
  rintro ⟨c2', m2', full2', a2'⟩ cf hle hbody
  unfold u2rs.gw3.Search.ray_full_check_loop0.body at hbody
  by_cases ha : a2' < nn
  · simp only [ha, ite_true] at hbody
    have ha' : a2'.val < nn.val := by scalar_tac
    cases full2' with
    | true =>
      simp only [ite_true, ok.injEq] at hbody
      subst hbody; rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨a21, ha21, hbody⟩ := bind_eq_ok hbody
      have ha21v : a21.val = a2'.val + 1 := by
        have hs : a2' + 1#usize ⦃ r => r.val = a2'.val + 1 ⦄ := by step
        exact ok_of_spec hs ha21
      split at hbody
      · obtain ⟨⟨c21, m21, full21⟩, _, hbody⟩ := bind_eq_ok hbody
        simp only [ok.injEq] at hbody; subst hbody
        exact ⟨by omega, by omega⟩
      · simp only [ok.injEq] at hbody; subst hbody
        exact ⟨by omega, by omega⟩
  · simp only [ha, ite_false, ok.injEq] at hbody
    subst hbody; rfl

theorem ray_full_check_frame (s : Srch) (li nn : Std.Usize) (r1 : Std.I32) {s' : Srch}
    (hok : u2rs.gw3.Search.ray_full_check s li nn r1 = ok s') :
    GwPrepFrame s s' ∧ s'.gw = s.gw := by
  unfold u2rs.gw3.Search.ray_full_check at hok
  obtain ⟨⟨s1, full2⟩, hloop, hrest⟩ := bind_eq_ok hok
  have hs1 : s1 = s := ray_full_check_loop0_frame s li nn r1 _ 0#usize false 0#usize (by simp) hloop
  subst hs1
  cases full2 with
  | true =>
    simp only [ite_true, ok.injEq] at hrest
    subst hrest
    exact ⟨GwPrepFrame.refl s, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hrest
    obtain ⟨i, _, hrest⟩ := bind_eq_ok hrest
    simp only [ok.injEq] at hrest
    subst hrest
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem gw_collect_loop0_frame (s : Srch) (li nn : Std.Usize) {res : Srch × Bool}
    (hok : u2rs.gw3.Search.gw_collect_loop0 s li nn false 0#usize = ok res) :
    GwPrepFrame s res.1 ∧ res.1.gw = s.gw := by
  unfold u2rs.gw3.Search.gw_collect_loop0 at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_collect_loop0.body li nn p.1 p.2.1 p.2.2)
    (fun p => nn.val - p.2.2.val)
    (fun p => p.2.2.val ≤ nn.val ∧ GwPrepFrame s p.1 ∧ p.1.gw = s.gw)
    (fun r => GwPrepFrame s r.1 ∧ r.1.gw = s.gw)
    ?_ (s, false, 0#usize) res ⟨by simp, GwPrepFrame.refl s, rfl⟩ hok
  rintro ⟨s1, ray, a⟩ cf ⟨hle, hF, hgw⟩ hbody
  unfold u2rs.gw3.Search.gw_collect_loop0.body at hbody
  by_cases ha : a < nn
  · simp only [ha, ite_true] at hbody
    have ha' : a.val < nn.val := by scalar_tac
    cases ray with
    | true =>
      simp only [ite_true, ok.injEq] at hbody; subst hbody; exact ⟨hF, hgw⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨⟨st', ray1⟩, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨a2, ha2, hbody⟩ := bind_eq_ok hbody
      simp only [ok.injEq] at hbody; subst hbody
      have ha2v : a2.val = a.val + 1 := by
        have hs : a + 1#usize ⦃ r => r.val = a.val + 1 ⦄ := by step
        exact ok_of_spec hs ha2
      have hF' : GwPrepFrame s1 { s1 with st := st' } :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨⟨by omega, hF.trans hF', hgw⟩, by omega⟩
  · simp only [ha, ite_false, ok.injEq] at hbody; subst hbody; exact ⟨hF, hgw⟩

/-- Pack a `Search` state together with `(m, status, b)` into the 50-tuple returned by
`gw_collect_loop1_loop0`. -/
def packCollect (s : Srch) (m : Std.Usize) (status : Std.I32) (b : Std.U64) :=
  (s.c, s.allowed, s.occ, s.cinf, s.pb, s.lb, s.nh, s.nt, s.cnt, s.fa, s.la, s.obs, s.nobs,
   s.pend, s.npend, s.ws, s.nwit, s.tour_giveup, s.st, s.red, s.out, s.hd, s.tl, s.tst, s.zr4,
   s.rayidx, s.tk, s.crs, s.cmn, s.cmx, s.cdef, s.nlo, s.nhi, s.badl, s.runm, s.aot_l,
   s.occ_clean, s.dirs, s.pos, s.code, s.split_depth, s.replay_len, s.replay, s.collect_on,
   s.collected, s.gw, s.scr, m, status, b)

/-- Inner loop of `gw_collect`: collects reachable sites of obligation `oi` into `cell_c` and
sets their bits in `b`. -/
theorem gw_collect_loop1_loop0_spec (s : Srch) (r1 : Std.I32) (li nn m0 : Std.Usize)
    (raypend : Bool) (oi : Std.Usize)
    (hmd : MdistSpec)
    (hhd : 0 ≤ s.hd.val ∧ s.hd.val < 131072) (htl : 0 ≤ s.tl.val ∧ s.tl.val < 131072)
    (hm0 : m0.val ≤ 64) (hoi : oi.val < s.obs.val.length)
    (hcnt : (s.obs.val[oi.val]!).cnt.val ≤ 56)
    (hsite : ∀ u < (s.obs.val[oi.val]!).cnt.val,
      0 ≤ ((s.obs.val[oi.val]!).site.val[u]!).val ∧ ((s.obs.val[oi.val]!).site.val[u]!).val < 131072)
    {res}
    (hok : u2rs.gw3.Search.gw_collect_loop1_loop0 s r1 li nn m0 raypend 0#i32 oi 0#u64 0#usize = ok res) :
    let o := s.obs.val[oi.val]!
    ∃ s1 m1 st1 b1, res = packCollect s1 m1 st1 b1 ∧
      m0.val ≤ m1.val ∧ m1.val ≤ 64 ∧ (st1.val = 0 ∨ st1.val = 1) ∧
      GwPrepFrame s s1 ∧
      s1.gw = { s.gw with cell_c := s1.gw.cell_c } ∧
      (∀ j < m0.val, s1.gw.cell_c.val[j]! = s.gw.cell_c.val[j]!) ∧
      (st1.val = 0 →
        (∀ j, b1.bv.getLsbD j = true → j < m1.val ∧
          ∃ u < o.cnt.val, o.site.val[u]! = s1.gw.cell_c.val[j]! ∧
            (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
            (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val) ∧
        (∀ u < o.cnt.val,
          (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
          (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val →
          ∃ j < m1.val, s1.gw.cell_c.val[j]! = o.site.val[u]! ∧ b1.bv.getLsbD j = true)) := by
  intro o
  unfold u2rs.gw3.Search.gw_collect_loop1_loop0 at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_collect_loop1_loop0.body r1 li nn raypend oi
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun p => o.cnt.val - p.2.2.2.2.val)
    (fun p =>
      let s1 := p.1; let m1 := p.2.1; let st1 := p.2.2.1; let b1 := p.2.2.2.1; let u1 := p.2.2.2.2
      u1.val ≤ o.cnt.val ∧ m0.val ≤ m1.val ∧ m1.val ≤ 64 ∧ (st1.val = 0 ∨ st1.val = 1) ∧
      GwPrepFrame s s1 ∧ s1.gw = { s.gw with cell_c := s1.gw.cell_c } ∧
      (∀ j < m0.val, s1.gw.cell_c.val[j]! = s.gw.cell_c.val[j]!) ∧
      (st1.val = 0 →
        (∀ j, b1.bv.getLsbD j = true → j < m1.val ∧
          ∃ u < u1.val, o.site.val[u]! = s1.gw.cell_c.val[j]! ∧
            (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
            (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val) ∧
        (∀ u < u1.val,
          (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
          (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val →
          ∃ j < m1.val, s1.gw.cell_c.val[j]! = o.site.val[u]! ∧ b1.bv.getLsbD j = true)))
    (fun r => ∃ s1 m1 st1 b1, r = packCollect s1 m1 st1 b1 ∧
      m0.val ≤ m1.val ∧ m1.val ≤ 64 ∧ (st1.val = 0 ∨ st1.val = 1) ∧
      GwPrepFrame s s1 ∧ s1.gw = { s.gw with cell_c := s1.gw.cell_c } ∧
      (∀ j < m0.val, s1.gw.cell_c.val[j]! = s.gw.cell_c.val[j]!) ∧
      (st1.val = 0 →
        (∀ j, b1.bv.getLsbD j = true → j < m1.val ∧
          ∃ u < o.cnt.val, o.site.val[u]! = s1.gw.cell_c.val[j]! ∧
            (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
            (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val) ∧
        (∀ u < o.cnt.val,
          (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
          (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val →
          ∃ j < m1.val, s1.gw.cell_c.val[j]! = o.site.val[u]! ∧ b1.bv.getLsbD j = true)))
    ?_ (s, m0, 0#i32, 0#u64, 0#usize) res ?_ hok
  · rintro ⟨s1, m1, st1, b1, u1⟩ cf ⟨hu1, hm01, hm1, hst1, hF, hgw, hcc0, hinv⟩ hbody
    unfold u2rs.gw3.Search.gw_collect_loop1_loop0.body at hbody
    obtain ⟨o', ho', hbody⟩ := bind_eq_ok hbody
    have ho'_eq : o' = o := by
      have hoi1 : oi.val < s1.obs.val.length := by rw [hF.obs]; exact hoi
      have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice u2rs.search.Ob) s1.obs oi
          ⦃ r => r = s1.obs.val[oi.val]'hoi1 ⦄ := by
        step; all_goals simp only [alloc.vec.Vec.length]; omega
      rw [ok_of_spec hs ho', ← gb _ _ hoi1, hF.obs]
    subst ho'_eq
    by_cases hult : u1 < o.cnt
    · simp only [hult, ite_true] at hbody
      have hult' : u1.val < o.cnt.val := by scalar_tac
      by_cases hst0 : st1 = 0#i32
      · simp only [hst0, ite_true] at hbody
        have hst0v : st1.val = 0 := by rw [hst0]; rfl
        obtain ⟨hinv_b, hinv_c⟩ := hinv hst0v
        obtain ⟨s_site, hs_site, hbody⟩ := bind_eq_ok hbody
        obtain ⟨u2, hu2, hbody⟩ := bind_eq_ok hbody
        obtain ⟨d1, hd1, hbody⟩ := bind_eq_ok hbody
        obtain ⟨d2, hd2, hbody⟩ := bind_eq_ok hbody
        obtain ⟨d12, hd12, hbody⟩ := bind_eq_ok hbody
        have hs_eq : s_site = o.site.val[u1.val]! := by
          have hs : Array.index_usize o.site u1 ⦃ r => r = o.site.val[u1.val]'(by simp; omega) ⦄ := by step
          rw [ok_of_spec hs hs_site, ← gb _ _ (by simp; omega)]
        have hu2v : u2.val = u1.val + 1 := by
          have hs : u1 + 1#usize ⦃ r => r.val = u1.val + 1 ⦄ := by step
          exact ok_of_spec hs hu2
        have hsrng := hsite u1.val hult'
        rw [← hs_eq] at hsrng
        have hd1v : d1.val = (L42.mdist s.hd.val.toNat s_site.val.toNat : Int) := by
          have hs := hmd s1.hd s_site (by rw [hF.hd]; exact hhd.1) (by rw [hF.hd]; exact hhd.2)
            hsrng.1 hsrng.2
          rw [ok_of_spec hs hd1, hF.hd]
        have hd2v : d2.val = (L42.mdist s_site.val.toNat s.tl.val.toNat : Int) := by
          have hs := hmd s_site s1.tl hsrng.1 hsrng.2
            (by rw [hF.tl]; exact htl.1) (by rw [hF.tl]; exact htl.2)
          rw [ok_of_spec hs hd2, hF.tl]
        have hd12v : d12.val = d1.val + d2.val := by
          have hd1_b : 0 ≤ d1.val ∧ d1.val ≤ 200 := by
            rw [hd1v]; unfold L42.mdist; try unfold L42.cx L42.cy L42.cz; omega
          have hd2_b : 0 ≤ d2.val ∧ d2.val ≤ 200 := by
            rw [hd2v]; unfold L42.mdist; try unfold L42.cx L42.cy L42.cz; omega
          have hs : d1 + d2 ⦃ r => r.val = d1.val + d2.val ⦄ := by step
          exact ok_of_spec hs hd12
        by_cases hreach : d12 <= r1
        · simp only [hreach, ite_true] at hbody
          have hreach' : (L42.mdist s.hd.val.toNat s_site.val.toNat : Int) +
              (L42.mdist s_site.val.toNat s.tl.val.toNat : Int) ≤ r1.val := by
            have : d12.val ≤ r1.val := by clear hgw; scalar_tac
            omega
          obtain ⟨f, hf, hbody⟩ := bind_eq_ok hbody
          obtain ⟨hf_neg, hf_pos⟩ := find_cell_spec s1.gw.cell_c m1 s_site hm1 hf
          obtain ⟨⟨s2, m2, st2, f1⟩, hbranch, hbody⟩ := bind_eq_ok hbody
          by_cases hf0 : f < 0#i32
          · simp only [hf0, ite_true] at hbranch
            by_cases hm64 : m1 >= 64#usize
            · simp only [hm64, ite_true] at hbranch
              obtain ⟨i3, _, hbranch⟩ := bind_eq_ok hbranch
              obtain ⟨s_full, hs_full, hbranch⟩ := bind_eq_ok hbranch
              simp only [ok.injEq] at hbranch
              rcases hbranch with ⟨rfl, rfl, rfl, rfl⟩
              have hF_full : GwPrepFrame s1 s_full ∧ s_full.gw = s1.gw := by
                cases raypend with
                | true =>
                  simp only [ite_true] at hs_full
                  obtain ⟨hF1, hgw1⟩ := ray_full_check_frame _ li nn r1 hs_full
                  exact ⟨(GwPrepFrame.refl s1 |> fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).trans hF1, hgw1⟩
                | false =>
                  simp only [Bool.false_eq_true, ite_false, ok.injEq] at hs_full
                  subst hs_full
                  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
              simp only [show (1#i32 = 0#i32) = False by decide, ite_false, ok.injEq] at hbody
              subst hbody
              refine ⟨⟨by omega, hm01, hm1, Or.inr rfl, hF.trans hF_full.1, ?_, ?_, fun h => by exfalso; exact absurd h (by decide)⟩, by omega⟩
              · rw [hF_full.2]; exact hgw
              · intro j hj; rw [hF_full.2]; exact hcc0 j hj
            · simp only [hm64, ite_false] at hbranch
              have hm_lt : m1.val < 64 := by clear hgw; scalar_tac
              obtain ⟨a_cc, ha_cc, hbranch⟩ := bind_eq_ok hbranch
              simp only [lift, bind_ok] at hbranch
              obtain ⟨m2', hm2', hbranch⟩ := bind_eq_ok hbranch
              simp only [ok.injEq] at hbranch
              rcases hbranch with ⟨rfl, rfl, rfl, rfl⟩
              have hm2v : m2'.val = m1.val + 1 := by
                have hs : m1 + 1#usize ⦃ r => r.val = m1.val + 1 ⦄ := by step
                exact ok_of_spec hs hm2'
              have ha_eq : a_cc = s1.gw.cell_c.set m1 s_site := by
                have hs : Array.update s1.gw.cell_c m1 s_site ⦃ r => r = s1.gw.cell_c.set m1 s_site ⦄ := by step
                exact ok_of_spec hs ha_cc
              have ha_get : ∀ j, a_cc.val[j]! = if j = m1.val then s_site else s1.gw.cell_c.val[j]! := by
                intro j; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
              simp only [hst0, ite_true] at hbody
              obtain ⟨sh, hsh, hbody⟩ := bind_eq_ok hbody
              simp only [lift, bind_ok, ok.injEq] at hbody
              subst hbody
              have hf2v : (UScalar.hcast IScalarTy.I32 m1).val = (m1.val : Int) :=
                usize_hcast_i32_val m1 (by omega)
              have hsh_bv : sh.bv = 1#64 <<< m1.val := by
                have hs : 1#u64 <<< (UScalar.hcast IScalarTy.I32 m1) ⦃ r => r.bv = 1#64 <<< m1.val ⦄ := by
                  step as ⟨r, _, hrbv⟩
                  rw [hrbv, hf2v]; rfl
                exact ok_of_spec hs hsh
              have hF2 : GwPrepFrame s { s1 with gw := { s1.gw with cell_c := a_cc } } :=
                hF.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              have hgw2 : ({ s1 with gw := { s1.gw with cell_c := a_cc } } : Srch).gw =
                  { s.gw with cell_c := a_cc } := by
                dsimp only; rw [hgw]
              refine ⟨⟨by omega, by omega, by omega, Or.inl hst0v, hF2, hgw2,
                fun j hj => by dsimp only; rw [ha_get, if_neg (by omega)]; exact hcc0 j hj,
                fun _ => ⟨?_, ?_⟩⟩, by omega⟩
              · intro j hj
                rw [or_bit, hsh_bv, one_shl_bit m1.val j hm_lt, Bool.or_eq_true, decide_eq_true_eq] at hj
                rcases hj with hj | rfl
                · obtain ⟨hjm, u, hu, hcu, hmd_u⟩ := hinv_b j hj
                  refine ⟨by omega, u, by omega, ?_, hmd_u⟩
                  dsimp only; rw [ha_get, if_neg (by omega)]; exact hcu
                · refine ⟨by omega, u1.val, by omega, ?_, by rw [← hs_eq]; exact hreach'⟩
                  dsimp only; rw [ha_get, if_pos rfl, hs_eq]
              · intro u hu hmd_u
                by_cases hu_eq : u = u1.val
                · subst hu_eq
                  refine ⟨m1.val, by omega, ?_, ?_⟩
                  · dsimp only; rw [ha_get, if_pos rfl, hs_eq]
                  · rw [or_bit, hsh_bv, one_shl_bit m1.val m1.val hm_lt]; simp
                · obtain ⟨j, hjm, hcu, hjb⟩ := hinv_c u (by omega) hmd_u
                  refine ⟨j, by omega, ?_, ?_⟩
                  · dsimp only; rw [ha_get, if_neg (by omega)]; exact hcu
                  · rw [or_bit, hjb]; rfl
          · simp only [hf0, ite_false, ok.injEq] at hbranch
            rcases hbranch with ⟨rfl, rfl, rfl, rfl⟩
            have hfge : 0 ≤ f.val := by clear hgw; scalar_tac
            obtain ⟨hfm, hfcell⟩ := hf_pos hfge
            simp only [hst0, ite_true] at hbody
            obtain ⟨sh, hsh, hbody⟩ := bind_eq_ok hbody
            simp only [lift, bind_ok, ok.injEq] at hbody
            subst hbody
            have hsh_bv : sh.bv = 1#64 <<< f.val.toNat := by
              have hs : 1#u64 <<< f ⦃ r => r.bv = 1#64 <<< f.val.toNat ⦄ := by
                step as ⟨r, _, hrbv⟩
                exact hrbv
              exact ok_of_spec hs hsh
            refine ⟨⟨by omega, hm01, hm1, Or.inl hst0v, hF, hgw, hcc0, fun _ => ⟨?_, ?_⟩⟩, by omega⟩
            · intro j hj
              rw [or_bit, hsh_bv, one_shl_bit f.val.toNat j (by omega), Bool.or_eq_true,
                decide_eq_true_eq] at hj
              rcases hj with hj | rfl
              · obtain ⟨hjm, u, hu, hcu, hmd_u⟩ := hinv_b j hj
                exact ⟨hjm, u, by omega, hcu, hmd_u⟩
              · exact ⟨hfm, u1.val, by omega, by rw [← hs_eq, hfcell], by rw [← hs_eq]; exact hreach'⟩
            · intro u hu hmd_u
              by_cases hu_eq : u = u1.val
              · subst hu_eq
                refine ⟨f.val.toNat, hfm, by rw [← hs_eq]; exact hfcell, ?_⟩
                rw [or_bit, hsh_bv, one_shl_bit f.val.toNat f.val.toNat (by omega)]; simp
              · obtain ⟨j, hjm, hcu, hjb⟩ := hinv_c u (by omega) hmd_u
                exact ⟨j, hjm, hcu, by rw [or_bit, hjb]; rfl⟩
        · simp only [hreach, ite_false, ok.injEq] at hbody
          subst hbody
          have hnot_reach : ¬ ((L42.mdist s.hd.val.toNat s_site.val.toNat : Int) +
              (L42.mdist s_site.val.toNat s.tl.val.toNat : Int) ≤ r1.val) := by
            have : r1.val < d12.val := by clear hgw; scalar_tac
            omega
          refine ⟨⟨by omega, hm01, hm1, Or.inl hst0v, hF, hgw, hcc0, fun _ => ⟨?_, ?_⟩⟩, by omega⟩
          · intro j hj
            obtain ⟨hjm, u, hu, hcu, hmd_u⟩ := hinv_b j hj
            exact ⟨hjm, u, by omega, hcu, hmd_u⟩
          · intro u hu hmd_u
            by_cases hu_eq : u = u1.val
            · subst hu_eq; rw [← hs_eq] at hmd_u; exact absurd hmd_u hnot_reach
            · exact hinv_c u (by omega) hmd_u
      · simp only [hst0, ite_false, ok.injEq] at hbody
        subst hbody
        have hst1_ne : st1.val ≠ 0 := fun h0 => hst0 (IScalar.eq_of_val_eq h0)
        exact ⟨s1, m1, st1, b1, rfl, hm01, hm1, hst1, hF, hgw, hcc0, fun h0 => absurd h0 hst1_ne⟩
    · simp only [hult, ite_false, ok.injEq] at hbody
      subst hbody
      have hu_eq : u1.val = o.cnt.val := by clear hgw; scalar_tac
      rw [← hu_eq]
      exact ⟨s1, m1, st1, b1, rfl, hm01, hm1, hst1, hF, hgw, hcc0, hinv⟩
  · refine ⟨by simp, le_refl _, hm0, Or.inl rfl, GwPrepFrame.refl s, rfl, fun _ _ => rfl, fun _ => ⟨?_, ?_⟩⟩
    · intro j hj; exfalso; have : (0#u64).bv.getLsbD j = false := by simp; rw [this] at hj; cases hj
    · intro u hu; simp at hu

/-- Outer loop of `gw_collect` (`gw_collect_loop1`): under `gap_obl_site` (every pending obligation
has a reachable site with `mdist hd s + mdist s tl ≤ r1`), `status ≠ 2`, and when `status = 0`,
every reachable site of every obligation `a < nn` is present in `cell_c` with its bit set in `msk[a]`. -/
theorem gw_collect_loop1_spec (s : Srch) (r1 : Std.I32) (li nn : Std.Usize) (raypend : Bool)
    (hmd : MdistSpec)
    (hhd : 0 ≤ s.hd.val ∧ s.hd.val < 131072) (htl : 0 ≤ s.tl.val ∧ s.tl.val < 131072)
    (hli : li.val < s.pend.val.length) (hnn : nn.val ≤ 224)
    (hoi0 : ∀ a < nn.val, 0 ≤ ((s.pend.val[li.val]!).val[a]!).val)
    (hoi1 : ∀ a < nn.val, ((s.pend.val[li.val]!).val[a]!).val.toNat < s.obs.val.length)
    (hcnt : ∀ a < nn.val, (s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).cnt.val ≤ 56)
    (hsite : ∀ a < nn.val, ∀ u < (s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).cnt.val,
      0 ≤ ((s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).site.val[u]!).val ∧
      ((s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).site.val[u]!).val < 131072)
    (hgap_obl : ∀ a < nn.val,
      let o := s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!
      ∃ u < o.cnt.val,
        (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
        (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val)
    {res : Srch × Std.Usize × Std.Usize × Std.I32}
    (hok : u2rs.gw3.Search.gw_collect_loop1 s r1 li nn 0#usize 0#usize raypend 0#i32 0#usize = ok res) :
    let s2 := res.1; let m := res.2.1; let k := res.2.2.1; let status := res.2.2.2
    status.val ≠ 2 ∧ (status.val = 0 ∨ status.val = 1) ∧ m.val ≤ 64 ∧
    GwPrepFrame s s2 ∧
    s2.gw = { s.gw with cell_c := s2.gw.cell_c, msk := s2.gw.msk } ∧
    (status.val = 0 → k.val = nn.val ∧
      ∀ a < nn.val,
        let o := s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!
        (∀ j, (s2.gw.msk.val[a]!).bv.getLsbD j = true → j < m.val ∧
          ∃ u < o.cnt.val, o.site.val[u]! = s2.gw.cell_c.val[j]! ∧
            (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
            (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val) ∧
        (∀ u < o.cnt.val,
          (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
          (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val →
          ∃ j < m.val, s2.gw.cell_c.val[j]! = o.site.val[u]! ∧
            (s2.gw.msk.val[a]!).bv.getLsbD j = true)) := by
  unfold u2rs.gw3.Search.gw_collect_loop1 at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_collect_loop1.body r1 li nn raypend
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun p => nn.val - p.2.2.2.2.val)
    (fun p =>
      let s1 := p.1; let m1 := p.2.1; let k1 := p.2.2.1; let st1 := p.2.2.2.1; let a1 := p.2.2.2.2
      a1.val ≤ nn.val ∧ m1.val ≤ 64 ∧ (st1.val = 0 ∨ st1.val = 1) ∧
      GwPrepFrame s s1 ∧ s1.gw = { s.gw with cell_c := s1.gw.cell_c, msk := s1.gw.msk } ∧
      (st1.val = 0 → k1.val = a1.val ∧
        ∀ idx < a1.val,
          let o := s.obs.val[((s.pend.val[li.val]!).val[idx]!).val.toNat]!
          (∀ j, (s1.gw.msk.val[idx]!).bv.getLsbD j = true → j < m1.val ∧
            ∃ u < o.cnt.val, o.site.val[u]! = s1.gw.cell_c.val[j]! ∧
              (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
              (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val) ∧
          (∀ u < o.cnt.val,
            (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
            (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val →
            ∃ j < m1.val, s1.gw.cell_c.val[j]! = o.site.val[u]! ∧
              (s1.gw.msk.val[idx]!).bv.getLsbD j = true)))
    (fun r =>
      let s2 := r.1; let m := r.2.1; let k := r.2.2.1; let status := r.2.2.2
      status.val ≠ 2 ∧ (status.val = 0 ∨ status.val = 1) ∧ m.val ≤ 64 ∧
      GwPrepFrame s s2 ∧
      s2.gw = { s.gw with cell_c := s2.gw.cell_c, msk := s2.gw.msk } ∧
      (status.val = 0 → k.val = nn.val ∧
        ∀ a < nn.val,
          let o := s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!
          (∀ j, (s2.gw.msk.val[a]!).bv.getLsbD j = true → j < m.val ∧
            ∃ u < o.cnt.val, o.site.val[u]! = s2.gw.cell_c.val[j]! ∧
              (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
              (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val) ∧
          (∀ u < o.cnt.val,
            (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
            (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val →
            ∃ j < m.val, s2.gw.cell_c.val[j]! = o.site.val[u]! ∧
              (s2.gw.msk.val[a]!).bv.getLsbD j = true)))
    ?_ (s, 0#usize, 0#usize, 0#i32, 0#usize) res ?_ hok
  · rintro ⟨s1, m1, k1, st1, a1⟩ cf ⟨ha1, hm1, hst1, hF, hgw, hinv⟩ hbody
    unfold u2rs.gw3.Search.gw_collect_loop1.body at hbody
    by_cases halt : a1 < nn
    · simp only [halt, ite_true] at hbody
      have halt' : a1.val < nn.val := by scalar_tac
      by_cases hst0 : st1 = 0#i32
      · simp only [hst0, ite_true] at hbody
        have hst0v : st1.val = 0 := by rw [hst0]; rfl
        obtain ⟨hk1, hinv_prev⟩ := hinv hst0v
        obtain ⟨row, hrow, hbody⟩ := bind_eq_ok hbody
        obtain ⟨oi_i, hoi_i, hbody⟩ := bind_eq_ok hbody
        simp only [lift, bind_ok] at hbody
        have hrow_eq : row = s.pend.val[li.val]! := by
          have hli1 : li.val < s1.pend.val.length := by rw [hF.pend]; exact hli
          have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32 224#usize))
              s1.pend li ⦃ r => r = s1.pend.val[li.val]'hli1 ⦄ := by
            step; all_goals simp only [alloc.vec.Vec.length]; omega
          rw [ok_of_spec hs hrow, ← gb _ _ hli1, hF.pend]
        have hoi_iv : oi_i.val = ((s.pend.val[li.val]!).val[a1.val]!).val := by
          have hs : Array.index_usize row a1 ⦃ r => r = row.val[a1.val]'(by simp; omega) ⦄ := by step
          rw [ok_of_spec hs hoi_i, ← gb _ _ (by simp; omega), hrow_eq]
        have hoi_val : (IScalar.hcast UScalarTy.Usize oi_i).val =
            ((s.pend.val[li.val]!).val[a1.val]!).val.toNat := by
          rw [i32_hcast_usize_val oi_i (by rw [hoi_iv]; exact hoi0 a1.val halt'), hoi_iv]
        obtain ⟨inner_res, hinner, hbody⟩ := bind_eq_ok hbody
        have hspec_in := gw_collect_loop1_loop0_spec s1 r1 li nn m1 raypend
          (IScalar.hcast UScalarTy.Usize oi_i) hmd
          (by rw [hF.hd]; exact hhd) (by rw [hF.tl]; exact htl) hm1
          (by rw [hF.obs, hoi_val]; exact hoi1 a1.val halt')
          (by rw [hF.obs, hoi_val]; exact hcnt a1.val halt')
          (by rw [hF.obs, hoi_val]; exact hsite a1.val halt')
          (by rw [← hst0]; exact hinner)
        obtain ⟨s2, m2, st2, b2, hpack, hm12, hm2, hst2, hF12, hgw12, hcc_keep, hinner_post⟩ := hspec_in
        rw [hpack] at hbody
        dsimp only [packCollect] at hbody
        obtain ⟨⟨st_new, g_new, k2, st_out⟩, hupd, hbody⟩ := bind_eq_ok hbody
        obtain ⟨a2, ha2, hbody⟩ := bind_eq_ok hbody
        simp only [ok.injEq] at hbody
        subst hbody
        have ha2v : a2.val = a1.val + 1 := by
          have hs : a1 + 1#usize ⦃ r => r.val = a1.val + 1 ⦄ := by step
          exact ok_of_spec hs ha2
        by_cases hst2_0 : st2 = 0#i32
        · simp only [hst2_0, ite_true] at hupd
          have hst2v : st2.val = 0 := by rw [hst2_0]; rfl
          obtain ⟨hb2_sound, hb2_comp⟩ := hinner_post hst2v
          have hb2_ne : b2 ≠ 0#u64 := by
            obtain ⟨u0, hu0, hmd0⟩ := hgap_obl a1.val halt'
            have hmd0' : (L42.mdist s1.hd.val.toNat
                ((s1.obs.val[(IScalar.hcast UScalarTy.Usize oi_i).val]!).site.val[u0]!).val.toNat : Int) +
                (L42.mdist ((s1.obs.val[(IScalar.hcast UScalarTy.Usize oi_i).val]!).site.val[u0]!).val.toNat
                  s1.tl.val.toNat : Int) ≤ r1.val := by
              rw [hF.hd, hF.tl, hF.obs, hoi_val]; exact hmd0
            obtain ⟨j0, _, _, hj0b⟩ := hb2_comp u0 (by rw [hF.obs, hoi_val]; exact hu0) hmd0'
            intro h0
            rw [h0] at hj0b
            have : (0#u64).bv.getLsbD j0 = false := by simp
            rw [this] at hj0b; cases hj0b
          simp only [hb2_ne, ite_false] at hupd
          obtain ⟨a_msk, ha_msk, hupd⟩ := bind_eq_ok hupd
          obtain ⟨k2', hk2', hupd⟩ := bind_eq_ok hupd
          simp only [ok.injEq] at hupd
          rcases hupd with ⟨rfl, rfl, rfl, rfl⟩
          have ha_msk_eq : a_msk = s2.gw.msk.set k1 b2 := by
            have hs : Array.update s2.gw.msk k1 b2 ⦃ r => r = s2.gw.msk.set k1 b2 ⦄ := by step
            exact ok_of_spec hs ha_msk
          have hk2v : k2'.val = k1.val + 1 := by
            have hs : k1 + 1#usize ⦃ r => r.val = k1.val + 1 ⦄ := by step
            exact ok_of_spec hs hk2'
          have hF_out : GwPrepFrame s { s2 with gw := { s2.gw with msk := a_msk } } :=
            (hF.trans hF12).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hgw_out : ({ s2 with gw := { s2.gw with msk := a_msk } } : Srch).gw =
              { s.gw with cell_c := s2.gw.cell_c, msk := a_msk } := by
            dsimp only; rw [hgw12, hgw]
          have hmsk_get : ∀ idx, a_msk.val[idx]! = if idx = a1.val then b2 else s1.gw.msk.val[idx]! := by
            intro idx
            rw [ha_msk_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), hk1]
            by_cases hidx : idx = a1.val
            · rw [if_pos hidx]
            · rw [if_neg hidx, hgw12]
          refine ⟨⟨by omega, hm2, Or.inl hst2v, hF_out, hgw_out, fun _ => ⟨by omega, ?_⟩⟩, by omega⟩
          intro idx hidx
          by_cases hcur : idx = a1.val
          · subst hcur
            dsimp only
            rw [hmsk_get a1.val, if_pos rfl]
            constructor
            · intro j hj
              obtain ⟨hjm, u, hu, hcu, hmdu⟩ := hb2_sound j hj
              rw [hF.obs, hoi_val, hF.hd, hF.tl] at hu hcu hmdu
              exact ⟨hjm, u, hu, hcu, hmdu⟩
            · intro u hu hmdu
              have := hb2_comp u (by rw [hF.obs, hoi_val]; exact hu)
                (by rw [hF.hd, hF.tl, hF.obs, hoi_val]; exact hmdu)
              obtain ⟨j, hjm, hcu, hjb⟩ := this
              rw [hF.obs, hoi_val] at hcu
              exact ⟨j, hjm, hcu, hjb⟩
          · obtain ⟨hprev_s, hprev_c⟩ := hinv_prev idx (by omega)
            dsimp only
            rw [hmsk_get idx, if_neg hcur]
            constructor
            · intro j hj
              obtain ⟨hjm, u, hu, hcu, hmdu⟩ := hprev_s j hj
              exact ⟨by omega, u, hu, by rw [hcc_keep j hjm]; exact hcu, hmdu⟩
            · intro u hu hmdu
              obtain ⟨j, hjm, hcu, hjb⟩ := hprev_c u hu hmdu
              exact ⟨j, by omega, by rw [hcc_keep j hjm]; exact hcu, hjb⟩
        · simp only [hst2_0, ite_false, ok.injEq] at hupd
          rcases hupd with ⟨rfl, rfl, rfl, rfl⟩
          have hst2_ne : st2.val ≠ 0 := fun h0 => hst2_0 (IScalar.eq_of_val_eq h0)
          have hgw_out : s2.gw = { s.gw with cell_c := s2.gw.cell_c, msk := s2.gw.msk } := by
            rw [hgw12, hgw]
          exact ⟨⟨by omega, hm2, hst2, hF.trans hF12, hgw_out,
            fun h0 => absurd h0 hst2_ne⟩, by omega⟩
      · simp only [hst0, ite_false, ok.injEq] at hbody
        subst hbody
        have hst1_ne : st1.val ≠ 0 := fun h0 => hst0 (IScalar.eq_of_val_eq h0)
        exact ⟨by omega, hst1, hm1, hF, hgw, fun h0 => absurd h0 hst1_ne⟩
    · simp only [halt, ite_false, ok.injEq] at hbody
      subst hbody
      have ha_eq : a1.val = nn.val := by clear hgw; scalar_tac
      rw [← ha_eq]
      exact ⟨by omega, hst1, hm1, hF, hgw, hinv⟩
  · exact ⟨by simp, by simp, Or.inl rfl, GwPrepFrame.refl s, rfl, fun _ => ⟨rfl, fun _ h => by simp at h⟩⟩

/-- Goal 1 (`gw_collect_spec`): under `gap_obl_site`, `gw_collect` never returns status `2` (dead),
preserves `GwPrepFrame` (and hence `CinfClean`), and when `status = 0` records all reachable sites
of all `nn` pending obligations into `cell_c[0..m)` and `msk[0..k)`. -/
theorem gw_collect_spec (s : Srch) (r1 : Std.I32) (li nn : Std.Usize)
    (hmd : MdistSpec)
    (hhd : 0 ≤ s.hd.val ∧ s.hd.val < 131072) (htl : 0 ≤ s.tl.val ∧ s.tl.val < 131072)
    (hli : li.val < s.pend.val.length) (hnn : nn.val ≤ 224)
    (hoi0 : ∀ a < nn.val, 0 ≤ ((s.pend.val[li.val]!).val[a]!).val)
    (hoi1 : ∀ a < nn.val, ((s.pend.val[li.val]!).val[a]!).val.toNat < s.obs.val.length)
    (hcnt : ∀ a < nn.val, (s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).cnt.val ≤ 56)
    (hsite : ∀ a < nn.val, ∀ u < (s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).cnt.val,
      0 ≤ ((s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).site.val[u]!).val ∧
      ((s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).site.val[u]!).val < 131072)
    (hgap_obl : ∀ a < nn.val,
      let o := s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!
      ∃ u < o.cnt.val,
        (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
        (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val)
    {status : Std.I32} {m k : Std.Usize} {raypend : Bool} {s2 : Srch}
    (hok : u2rs.gw3.Search.gw_collect s r1 li nn = ok ((status, m, k, raypend), s2)) :
    status.val ≠ 2 ∧ (status.val = 0 ∨ status.val = 1) ∧ m.val ≤ 64 ∧
    GwPrepFrame s s2 ∧
    s2.gw = { s.gw with cell_c := s2.gw.cell_c, msk := s2.gw.msk } ∧
    (status.val = 0 → k.val = nn.val ∧
      ∀ a < nn.val,
        let o := s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!
        (∀ j, (s2.gw.msk.val[a]!).bv.getLsbD j = true → j < m.val ∧
          ∃ u < o.cnt.val, o.site.val[u]! = s2.gw.cell_c.val[j]! ∧
            (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
            (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val) ∧
        (∀ u < o.cnt.val,
          (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
          (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val →
          ∃ j < m.val, s2.gw.cell_c.val[j]! = o.site.val[u]! ∧
            (s2.gw.msk.val[a]!).bv.getLsbD j = true)) := by
  unfold u2rs.gw3.Search.gw_collect at hok
  obtain ⟨⟨s1, ray1⟩, hloop0, hok⟩ := bind_eq_ok hok
  obtain ⟨hF0, hgw0⟩ := gw_collect_loop0_frame s li nn hloop0
  obtain ⟨⟨s2', m', k', st'⟩, hloop1, hok⟩ := bind_eq_ok hok
  simp only [ok.injEq, Prod.mk.injEq] at hok
  rcases hok with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  have h1 := gw_collect_loop1_spec s1 r1 li nn ray1 hmd
    (by rw [hF0.hd]; exact hhd) (by rw [hF0.tl]; exact htl)
    (by rw [hF0.pend]; exact hli) hnn
    (by rw [hF0.pend]; exact hoi0) (by rw [hF0.pend, hF0.obs]; exact hoi1)
    (by rw [hF0.pend, hF0.obs]; exact hcnt) (by rw [hF0.pend, hF0.obs]; exact hsite)
    (by rw [hF0.pend, hF0.obs, hF0.hd, hF0.tl]; exact hgap_obl) hloop1
  obtain ⟨hne2, hst, hm, hF1, hgw1, hpost⟩ := h1
  refine ⟨hne2, hst, hm, hF0.trans hF1, by rw [hgw1, hgw0], fun h0 => ?_⟩
  obtain ⟨hk, hall⟩ := hpost h0
  refine ⟨hk, fun a ha => ?_⟩
  have h := hall a ha
  rw [hF0.pend, hF0.obs, hF0.hd, hF0.tl] at h
  exact h

/-! ## 3. Goal 2: `gw_dominated`, `keep_shift`, `gw_insert_keep`, `gw_dominate` -/

theorem gw_dominated_spec (s : Srch) (j k : Std.Usize) (hj : j.val < k.val) (hk : k.val ≤ 224)
    {dom : Bool} (hok : u2rs.gw3.Search.gw_dominated s j k = ok dom) :
    dom = true ↔ ∃ i < k.val, i ≠ j.val ∧
      (s.gw.msk.val[i]! &&& ~~~ s.gw.msk.val[j]!) = 0#u64 ∧
      (s.gw.msk.val[i]! ≠ s.gw.msk.val[j]! ∨ i < j.val) := by
  unfold u2rs.gw3.Search.gw_dominated at hok
  obtain ⟨b, hb, hloop⟩ := bind_eq_ok hok
  have hb_eq : b = s.gw.msk.val[j.val]! := by
    have hs : Array.index_usize s.gw.msk j ⦃ r => r = s.gw.msk.val[j.val]'(by simp; omega) ⦄ := by step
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
      simp only [ok.injEq] at hbody; subst hbody
      have hi2v : i2.val = i.val + 1 := by
        have hs : i + 1#usize ⦃ r => r.val = i.val + 1 ⦄ := by step
        exact ok_of_spec hs hi2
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
            have hs : Array.index_usize s.gw.msk i ⦃ r => r = s.gw.msk.val[i.val]'(by simp; omega) ⦄ := by step
            rw [ok_of_spec hs ha1, ← gb _ _ (by simp; omega)]
          subst ha1_eq
          by_cases hsub : (s.gw.msk.val[i.val]! &&& ~~~ s.gw.msk.val[j.val]!) = 0#u64
          · simp only [hsub, ite_true] at hd2
            by_cases hneq : s.gw.msk.val[i.val]! != s.gw.msk.val[j.val]!
            · simp only [hneq, ite_true, ok.injEq] at hd2; subst hd2
              exact ⟨fun _ => ⟨hne', hsub, Or.inl (bne_iff_ne.mp hneq)⟩, fun _ => rfl⟩
            · simp only [hneq, ite_false] at hd2
              have heq_m : s.gw.msk.val[i.val]! = s.gw.msk.val[j.val]! := by
                by_contra hc; exact hneq (bne_iff_ne.mpr hc)
              by_cases hij : i < j
              · simp only [hij, ite_true, ok.injEq] at hd2; subst hd2
                have hij' : i.val < j.val := by scalar_tac
                exact ⟨fun _ => ⟨hne', hsub, Or.inr hij'⟩, fun _ => rfl⟩
              · simp only [hij, ite_false, ok.injEq] at hd2; subst hd2
                have hij' : ¬ (i.val < j.val) := by scalar_tac
                exact ⟨fun h => by cases h, fun ⟨_, _, h⟩ => by rcases h with h | h; exact absurd heq_m h; exact absurd h hij'⟩
          · simp only [hsub, ite_false, ok.injEq] at hd2; subst hd2
            exact ⟨fun h => by cases h, fun ⟨_, h, _⟩ => absurd h hsub⟩
        · simp only [hne, ite_false, ok.injEq] at hd2; subst hd2
          have heq' : i.val = j.val := by
            have : i = j := by by_contra hc; exact hne (bne_iff_ne.mpr hc)
            rw [this]
          exact ⟨fun h => by cases h, fun ⟨h, _⟩ => absurd heq' h⟩
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hd2_iff]
      constructor
      · intro h; exact ⟨i.val, by omega, h⟩
      · rintro ⟨idx, hidx, hcond⟩
        by_cases hidx_eq : idx = i.val
        · subst hidx_eq; exact hcond
        · exact absurd hcond (hno_prev idx (by omega))
  · simp only [hilt, ite_false, ok.injEq] at hbody; subst hbody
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
    simp only [ok.injEq] at hok; subst hok
    have hiv : i.val = 0 := by
      have hs : b + 1#i32 ⦃ r => r.val = b.val + 1 ⦄ := by step
      have := ok_of_spec hs hi_eq; omega
    have hi1v : (IScalar.hcast UScalarTy.Usize i).val = 0 := by
      rw [i32_hcast_usize_val i (by omega), hiv]; rfl
    have ha_eq : a = s.gw.keep.set (IScalar.hcast UScalarTy.Usize i) x := by
      have hs : Array.update s.gw.keep (IScalar.hcast UScalarTy.Usize i) x
          ⦃ r => r = s.gw.keep.set (IScalar.hcast UScalarTy.Usize i) x ⦄ := by
        step; all_goals omega
      exact ok_of_spec hs ha
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
    · intro t ht
      dsimp only; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), hi1v]
      by_cases ht0 : t = 0
      · rw [if_pos ht0]; exact hx
      · rw [if_neg ht0]; exact hinv t ht (by omega)
    · intro t ht
      dsimp only; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), hi1v, if_neg (by omega)]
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
        have hi3_eq : i3 = s.gw.keep.val[b.val.toNat]! := by
          have hs : Array.index_usize s.gw.keep (IScalar.hcast UScalarTy.Usize b)
              ⦃ r => r = s.gw.keep.val[(IScalar.hcast UScalarTy.Usize b).val]'(by simp; omega) ⦄ := by
            step; all_goals omega
          rw [ok_of_spec hs hi3, ← gb _ _ (by simp; omega), hbv]
        have hi5v : i5.val = b.val.toNat + 1 := by
          have hs : (IScalar.hcast UScalarTy.Usize b) + 1#usize
              ⦃ r => r.val = (IScalar.hcast UScalarTy.Usize b).val + 1 ⦄ := by
            step; all_goals omega
          rw [ok_of_spec hs hi5, hbv]
        have hi10v : i10.val = b.val - 1 := by
          have hs : b - 1#i32 ⦃ r => r.val = b.val - 1 ⦄ := by step
          exact ok_of_spec hs hi10
        have ha_eq : a = s.gw.keep.set i5 i3 := by
          have hs : Array.update s.gw.keep i5 i3 ⦃ r => r = s.gw.keep.set i5 i3 ⦄ := by
            step; all_goals omega
          exact ok_of_spec hs ha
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
        simp only [lift, bind_ok] at hok
        obtain ⟨a, ha, hok⟩ := bind_eq_ok hok
        obtain ⟨a1, ha1, hok⟩ := bind_eq_ok hok
        simp only [ok.injEq] at hok; subst hok
        have hi2v : i2.val = b.val + 1 := by
          have hs : b + 1#i32 ⦃ r => r.val = b.val + 1 ⦄ := by step
          exact ok_of_spec hs hi2
        have hi3v : (IScalar.hcast UScalarTy.Usize i2).val = (b.val + 1).toNat := by
          rw [i32_hcast_usize_val i2 (by omega), hi2v]
        have ha_eq : a = s.gw.keep.set (IScalar.hcast UScalarTy.Usize i2) x := by
          have hs : Array.update s.gw.keep (IScalar.hcast UScalarTy.Usize i2) x
              ⦃ r => r = s.gw.keep.set (IScalar.hcast UScalarTy.Usize i2) x ⦄ := by
            step; all_goals omega
          exact ok_of_spec hs ha
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
        · intro t ht
          dsimp only; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), hi3v]
          by_cases hte : t = (b.val + 1).toNat
          · rw [if_pos hte]; exact hx
          · rw [if_neg hte]; exact hinv t ht hte
        · intro t ht
          dsimp only; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), hi3v,
            if_neg (by omega)]
    · simp only [hge, ite_false] at hok
      have hbm1 : b.val = -1 := by scalar_tac
      obtain ⟨i, hi_eq, hok⟩ := bind_eq_ok hok
      simp only [lift, bind_ok] at hok
      obtain ⟨a, ha, hok⟩ := bind_eq_ok hok
      obtain ⟨a1, ha1, hok⟩ := bind_eq_ok hok
      simp only [ok.injEq] at hok; subst hok
      have hiv : i.val = 0 := by
        have hs : b + 1#i32 ⦃ r => r.val = b.val + 1 ⦄ := by step
        have := ok_of_spec hs hi_eq; omega
      have hi1v : (IScalar.hcast UScalarTy.Usize i).val = 0 := by
        rw [i32_hcast_usize_val i (by omega), hiv]; rfl
      have ha_eq : a = s.gw.keep.set (IScalar.hcast UScalarTy.Usize i) x := by
        have hs : Array.update s.gw.keep (IScalar.hcast UScalarTy.Usize i) x
            ⦃ r => r = s.gw.keep.set (IScalar.hcast UScalarTy.Usize i) x ⦄ := by
          step; all_goals omega
        exact ok_of_spec hs ha
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
      · intro t ht
        dsimp only; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), hi1v]
        by_cases ht0 : t = 0
        · rw [if_pos ht0]; exact hx
        · rw [if_neg ht0]; exact hinv t ht (by omega)
      · intro t ht
        dsimp only; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), hi1v, if_neg (by omega)]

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
    have hs : Array.index_usize s.gw.keep a ⦃ r => r = s.gw.keep.val[a.val]'(by simp; omega) ⦄ := by step
    rw [ok_of_spec hs hx, ← gb _ _ (by simp; omega)]
  have hiv : (UScalar.hcast IScalarTy.I32 a).val = (a.val : Int) := usize_hcast_i32_val a (by omega)
  have hi1v : i1.val = (a.val : Int) - 1 := by
    have hs : (UScalar.hcast IScalarTy.I32 a) - 1#i32
        ⦃ r => r.val = (UScalar.hcast IScalarTy.I32 a).val - 1 ⦄ := by
      step; all_goals omega
    rw [ok_of_spec hs hi1, hiv]
  obtain ⟨hF, hgw, hP, _⟩ := keep_shift_spec P kk.val hkk (i1.val + 1).toNat s i1 x y
    (le_refl _) (by omega) (by omega) (by rw [hx_eq]; exact hinv a.val ha)
    (fun t ht _ => hinv t ht) hok
  exact ⟨hF, hgw, hP⟩

/-- Goal 2 (`gw_dominate_spec`): `gw_dominate` keeps at most `GWKU = 6` masks (`kk ≤ min k 6`),
every kept mask `keep[t]` (`t < kk`) equals some input mask `msk[j]` (`j < k`), and preserves
`GwPrepFrame` (and hence `CinfClean`). -/
theorem gw_dominate_spec (s : Srch) (k : Std.Usize) (hk : k.val ≤ 224)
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
    unfold u2rs.gw3.Search.gw_dominate_loop0.body at hbody
    by_cases hjlt : j < k
    · simp only [hjlt, ite_true] at hbody
      have hjlt' : j.val < k.val := by scalar_tac
      obtain ⟨b, hb, hbody⟩ := bind_eq_ok hbody
      obtain ⟨b1, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨⟨a, a1, kk1⟩, hbr, hbody⟩ := bind_eq_ok hbody
      obtain ⟨j1, hj1, hbody⟩ := bind_eq_ok hbody
      simp only [ok.injEq] at hbody; subst hbody
      have hb_eq : b = s.gw.msk.val[j.val]! := by
        have hs : Array.index_usize sc.gw.msk j ⦃ r => r = sc.gw.msk.val[j.val]'(by simp; omega) ⦄ := by step
        rw [ok_of_spec hs hb, ← gb _ _ (by simp; omega), hgw]
      have hj1v : j1.val = j.val + 1 := by
        have hs : j + 1#usize ⦃ r => r.val = j.val + 1 ⦄ := by step
        exact ok_of_spec hs hj1
      have hF' : GwPrepFrame s { sc with gw := { sc.gw with keep := a, ksz := a1 } } :=
        hF.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hgw' : ({ sc with gw := { sc.gw with keep := a, ksz := a1 } } : Srch).gw =
          { s.gw with keep := a, ksz := a1 } := by dsimp only; rw [hgw]
      cases b1 with
      | true =>
        simp only [ite_true, ok.injEq] at hbr
        rcases hbr with ⟨rfl, rfl, rfl⟩
        exact ⟨⟨by omega, by omega, hF', hgw', hinv⟩, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hbr
        obtain ⟨a2, ha2, hbr⟩ := bind_eq_ok hbr
        obtain ⟨_, _, hbr⟩ := bind_eq_ok hbr
        simp only [lift, bind_ok] at hbr
        obtain ⟨a3, _, hbr⟩ := bind_eq_ok hbr
        obtain ⟨kk2, hkk2, hbr⟩ := bind_eq_ok hbr
        simp only [ok.injEq] at hbr
        rcases hbr with ⟨rfl, rfl, rfl⟩
        have hkk2v : kk2.val = kkc.val + 1 := by
          have hs : kkc + 1#usize ⦃ r => r.val = kkc.val + 1 ⦄ := by step
          exact ok_of_spec hs hkk2
        have ha2_eq : a2 = sc.gw.keep.set kkc b := by
          have hs : Array.update sc.gw.keep kkc b ⦃ r => r = sc.gw.keep.set kkc b ⦄ := by step
          exact ok_of_spec hs ha2
        refine ⟨⟨by omega, by omega, hF', hgw', ?_⟩, by omega⟩
        intro t ht
        dsimp only; rw [ha2_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
        by_cases htk : t = kkc.val
        · rw [if_pos htk]; exact ⟨j.val, hjlt', hb_eq⟩
        · rw [if_neg htk]; exact hinv t (by omega)
    · simp only [hjlt, ite_false, ok.injEq] at hbody; subst hbody
      exact ⟨by omega, hF, hgw, hinv⟩
  obtain ⟨hkk0_le, hF1, hgw1, hP1⟩ := h0
  by_cases hgt : kk0 > u2rs.cfg.GWKU
  · simp only [hgt, ite_true] at hok
    have hgt' : 6 < kk0.val := by
      have : u2rs.cfg.GWKU.val < kk0.val := by clear hgw1; scalar_tac
      rw [cfg_GWKU_val] at this; exact this
    obtain ⟨s2, hloop1, hok⟩ := bind_eq_ok hok
    simp only [ok.injEq] at hok
    rcases hok with ⟨rfl, rfl⟩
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
        ?_ (s1, 1#usize) s2 ⟨by omega, GwPrepFrame.refl s1, rfl, hP1⟩ hloop1
      rintro ⟨sc, a⟩ cf ⟨hale, hFc, hgwc, hPc⟩ hbody
      unfold u2rs.gw3.Search.gw_dominate_loop1.body at hbody
      by_cases halt : a < kk0
      · simp only [halt, ite_true] at hbody
        have halt' : a.val < kk0.val := by clear hgwc; scalar_tac
        obtain ⟨sc1, hins, hbody⟩ := bind_eq_ok hbody
        obtain ⟨a1, ha1, hbody⟩ := bind_eq_ok hbody
        simp only [ok.injEq] at hbody; subst hbody
        have ha1v : a1.val = a.val + 1 := by
          have hs : a + 1#usize ⦃ r => r.val = a.val + 1 ⦄ := by step
          exact ok_of_spec hs ha1
        obtain ⟨hFi, hgwi, hPi⟩ := gw_insert_keep_spec P sc a kk0 halt' (by omega) hPc hins
        exact ⟨⟨by omega, hFc.trans hFi, by rw [hgwi, hgwc], hPi⟩, by omega⟩
      · simp only [halt, ite_false, ok.injEq] at hbody; subst hbody
        exact ⟨hFc, hgwc, hPc⟩
    obtain ⟨hF2, hgw2, hP2⟩ := h1
    refine ⟨by rw [cfg_GWKU_val]; omega, by rw [cfg_GWKU_val], hF1.trans hF2, by rw [hgw2, hgw1],
      fun t ht => hP2 t (by rw [cfg_GWKU_val] at ht; omega)⟩
  · simp only [hgt, ite_false, ok.injEq] at hok
    rcases hok with ⟨rfl, rfl⟩
    have hle6 : kk0.val ≤ 6 := by
      have : kk0.val ≤ u2rs.cfg.GWKU.val := by clear hgw1; scalar_tac
      rw [cfg_GWKU_val] at this; exact this
    exact ⟨hkk0_le, hle6, hF1, hgw1, hP1⟩

/-! ## 4. Goal 3: `gw_entry1`, `gw_f2_has`, `gw_f2_push`, `gw_entry2_from`, `gw_entry2`, `pad_lanes`, `gw_entries` -/

/-- Valid entry-1 cell `c = tl - DELTA[kq]` accepted by `gw_entry1`. -/
def IsEntry1 (s : Srch) (t1 : Std.I32) (kq : Nat) (c : Std.I32) : Prop :=
  kq < 6 ∧
  ¬ (0 ≤ t1.val ∧ (kq : Int) = (t1 ^^^ 1#i32).val) ∧
  c.val = s.tl.val - stepDelta kq ∧
  0 ≤ c.val ∧ c.val < 131072 ∧
  (c = s.hd ∨ ((s.cinf.val[c.val.toNat]!).val &&& 128) = 0)

/-- Valid entry-2 cell `c2 = c - DELTA[k2]` accepted by `gw_entry2` / `gw_entry2_from`. -/
def IsEntry2 (s : Srch) (t0 t1 : Std.I32) (i k2 : Nat) (c c2 : Std.I32) : Prop :=
  IsEntry1 s t1 i c ∧ c ≠ s.hd ∧
  k2 < 6 ∧ k2 ≠ i ^^^ 1 ∧
  ¬ (0 ≤ t0.val ∧ (k2 : Int) = (t0 ^^^ 1#i32).val) ∧
  c2.val = c.val - stepDelta k2 ∧
  0 ≤ c2.val ∧ c2.val < 131072 ∧
  c2 ≠ s.tl ∧
  (c2 = s.hd ∨ ((s.cinf.val[c2.val.toNat]!).val &&& 128) = 0)

theorem gw_entry1_loop0_spec (s : Srch) (t1 : Std.I32)
    (hcinf : s.cinf.val.length = 131072)
    (htl_nb : ∀ k < 6, 0 ≤ s.tl.val - stepDelta k ∧ s.tl.val - stepDelta k < 131072)
    {z : Std.Usize} {ax ay az : Array Std.I16 16#usize}
    (hok : u2rs.gw3.Search.gw_entry1_loop0 s.cinf s.hd s.tl 0#usize
      s.gw.w_ex s.gw.w_ey s.gw.w_ez t1 0#i32 = ok (z, ax, ay, az)) :
    z.val ≤ 6 ∧
    (∀ d c, IsEntry1 s t1 d c → ∃ idx < z.val,
      (ax.val[idx]!).val = L42.cx c.val.toNat ∧
      (ay.val[idx]!).val = L42.cy c.val.toNat ∧
      (az.val[idx]!).val = L42.cz c.val.toNat) := by
  unfold u2rs.gw3.Search.gw_entry1_loop0 at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_entry1_loop0.body s.cinf s.hd s.tl t1
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun p => (6 - p.2.2.2.2.val).toNat)
    (fun p =>
      let n := p.1; let ex := p.2.1; let ey := p.2.2.1; let ez := p.2.2.2.1; let kq := p.2.2.2.2
      0 ≤ kq.val ∧ kq.val ≤ 6 ∧ n.val ≤ kq.val.toNat ∧
      (∀ d c, d < kq.val.toNat → IsEntry1 s t1 d c → ∃ idx < n.val,
        (ex.val[idx]!).val = L42.cx c.val.toNat ∧
        (ey.val[idx]!).val = L42.cy c.val.toNat ∧
        (ez.val[idx]!).val = L42.cz c.val.toNat))
    (fun r => r.1.val ≤ 6 ∧
      ∀ d c, IsEntry1 s t1 d c → ∃ idx < r.1.val,
        (r.2.1.val[idx]!).val = L42.cx c.val.toNat ∧
        (r.2.2.1.val[idx]!).val = L42.cy c.val.toNat ∧
        (r.2.2.2.val[idx]!).val = L42.cz c.val.toNat)
    ?_ (0#usize, s.gw.w_ex, s.gw.w_ey, s.gw.w_ez, 0#i32) (z, ax, ay, az)
    ⟨by decide, by decide, by simp, fun _ _ h => by simp at h⟩ hok
  rintro ⟨n, ex, ey, ez, kq⟩ cf ⟨hk0, hk6, hnle, hinv⟩ hbody
  unfold u2rs.gw3.Search.gw_entry1_loop0.body at hbody
  by_cases hlt : kq < 6#i32
  · simp only [hlt, ite_true] at hbody
    have hkq_lt : kq.val < 6 := by scalar_tac
    obtain ⟨⟨n1, ex1, ey1, ez1⟩, hbr, hbody⟩ := bind_eq_ok hbody
    obtain ⟨kq1, hkq1, hbody⟩ := bind_eq_ok hbody
    simp only [ok.injEq] at hbody; subst hbody
    have hkq1v : kq1.val = kq.val + 1 := by
      have hs : kq + 1#i32 ⦃ r => r.val = kq.val + 1 ⦄ := by step
      exact ok_of_spec hs hkq1
    -- Helper proving the push branch records `(cx c, cy c, cz c)` at slot `n`
    have hpush : ∀ (c : Std.I32), 0 ≤ c.val → c.val < 131072 →
        ∀ (res_p : Std.Usize × Array Std.I16 16#usize × Array Std.I16 16#usize × Array Std.I16 16#usize),
        (do
          let i6 ← u2rs.cfg.cx c
          let i7 ← lift (IScalar.cast .I16 i6)
          let a6 ← Array.update ex n i7
          let i8 ← u2rs.cfg.cy c
          let i9 ← lift (IScalar.cast .I16 i8)
          let a7 ← Array.update ey n i9
          let i10 ← u2rs.cfg.cz c
          let i11 ← lift (IScalar.cast .I16 i10)
          let a8 ← Array.update ez n i11
          let i12 ← n + 1#usize
          ok (i12, a6, a7, a8)) = ok res_p →
        res_p.1.val = n.val + 1 ∧
        (∀ idx < n.val, res_p.2.1.val[idx]! = ex.val[idx]! ∧
          res_p.2.2.1.val[idx]! = ey.val[idx]! ∧ res_p.2.2.2.val[idx]! = ez.val[idx]!) ∧
        (res_p.2.1.val[n.val]!).val = L42.cx c.val.toNat ∧
        (res_p.2.2.1.val[n.val]!).val = L42.cy c.val.toNat ∧
        (res_p.2.2.2.val[n.val]!).val = L42.cz c.val.toNat := by
      intro c hc0 hc1 res_p hp
      obtain ⟨ix, hix, hp⟩ := bind_eq_ok hp
      simp only [lift, bind_ok] at hp
      obtain ⟨a6, ha6, hp⟩ := bind_eq_ok hp
      obtain ⟨iy, hiy, hp⟩ := bind_eq_ok hp
      simp only [lift, bind_ok] at hp
      obtain ⟨a7, ha7, hp⟩ := bind_eq_ok hp
      obtain ⟨iz, hiz, hp⟩ := bind_eq_ok hp
      simp only [lift, bind_ok] at hp
      obtain ⟨a8, ha8, hp⟩ := bind_eq_ok hp
      obtain ⟨n', hn', hp⟩ := bind_eq_ok hp
      simp only [ok.injEq] at hp; subst hp
      have hixv : ix.val = L42.cx c.val.toNat := ok_of_spec (Geometry.cx_spec c hc0) hix
      have hiyv : iy.val = L42.cy c.val.toNat := ok_of_spec (Geometry.cy_spec c hc0) hiy
      have hizv : iz.val = L42.cz c.val.toNat := ok_of_spec (Geometry.cz_spec c hc0 hc1) hiz
      have hix_b : -32768 ≤ ix.val ∧ ix.val ≤ 32767 := by rw [hixv]; try unfold L42.cx; omega
      have hiy_b : -32768 ≤ iy.val ∧ iy.val ≤ 32767 := by rw [hiyv]; try unfold L42.cy; omega
      have hiz_b : -32768 ≤ iz.val ∧ iz.val ≤ 32767 := by rw [hizv]; try unfold L42.cz; omega
      have ha6e : a6 = ex.set n (IScalar.cast .I16 ix) :=
        ok_of_spec (by step : Array.update ex n _ ⦃ r => r = ex.set n _ ⦄) ha6
      have ha7e : a7 = ey.set n (IScalar.cast .I16 iy) :=
        ok_of_spec (by step : Array.update ey n _ ⦃ r => r = ey.set n _ ⦄) ha7
      have ha8e : a8 = ez.set n (IScalar.cast .I16 iz) :=
        ok_of_spec (by step : Array.update ez n _ ⦃ r => r = ez.set n _ ⦄) ha8
      have hn'v : n'.val = n.val + 1 := ok_of_spec (by step : n + 1#usize ⦃ r => r.val = n.val + 1 ⦄) hn'
      refine ⟨hn'v, fun idx hidx => ?_, ?_, ?_, ?_⟩
      · rw [ha6e, ha7e, ha8e, Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
          gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact ⟨rfl, rfl, rfl⟩
      · rw [ha6e, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), if_pos rfl,
          i32_cast_i16_val ix hix_b.1 hix_b.2, hixv]
      · rw [ha7e, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), if_pos rfl,
          i32_cast_i16_val iy hiy_b.1 hiy_b.2, hiyv]
      · rw [ha8e, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), if_pos rfl,
          i32_cast_i16_val iz hiz_b.1 hiz_b.2, hizv]
    -- Helper handling the common `c = tl - DELTA[kq]` block once `!(t1 >= 0 && kq == t1^1)`
    have hcheck : (¬ (0 ≤ t1.val ∧ kq.val = (t1 ^^^ 1#i32).val)) →
        (do
          let i4 ← lift (IScalar.hcast .Usize kq)
          let i5 ← Array.index_usize u2rs.cfg.DELTA i4
          let c ← s.tl - i5
          if c = s.hd then
            let i6 ← u2rs.cfg.cx c
            let i7 ← lift (IScalar.cast .I16 i6)
            let a6 ← Array.update ex n i7
            let i8 ← u2rs.cfg.cy c
            let i9 ← lift (IScalar.cast .I16 i8)
            let a7 ← Array.update ey n i9
            let i10 ← u2rs.cfg.cz c
            let i11 ← lift (IScalar.cast .I16 i10)
            let a8 ← Array.update ez n i11
            let i12 ← n + 1#usize
            ok (i12, a6, a7, a8)
          else
            let i6 ← lift (IScalar.hcast .Usize c)
            let i7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) s.cinf i6
            let i8 ← lift (i7 &&& 128#u8)
            if i8 = 0#u8 then
              let i9 ← u2rs.cfg.cx c
              let i10 ← lift (IScalar.cast .I16 i9)
              let a6 ← Array.update ex n i10
              let i11 ← u2rs.cfg.cy c
              let i12 ← lift (IScalar.cast .I16 i11)
              let a7 ← Array.update ey n i12
              let i13 ← u2rs.cfg.cz c
              let i14 ← lift (IScalar.cast .I16 i13)
              let a8 ← Array.update ez n i14
              let i15 ← n + 1#usize
              ok (i15, a6, a7, a8)
            else ok (n, ex, ey, ez)) = ok (n1, ex1, ey1, ez1) →
        n1.val ≤ kq1.val.toNat ∧
        (∀ d c, d < kq1.val.toNat → IsEntry1 s t1 d c → ∃ idx < n1.val,
          (ex1.val[idx]!).val = L42.cx c.val.toNat ∧
          (ey1.val[idx]!).val = L42.cy c.val.toNat ∧
          (ez1.val[idx]!).val = L42.cz c.val.toNat) := by
      intro hnt1 hdo
      simp only [lift, bind_ok] at hdo
      have hku : (IScalar.hcast UScalarTy.Usize kq).val = kq.val.toNat := i32_hcast_usize_val kq hk0
      obtain ⟨dv, hdv, hdo⟩ := bind_eq_ok hdo
      obtain ⟨c, hc, hdo⟩ := bind_eq_ok hdo
      have hdv_val : dv.val = stepDelta kq.val.toNat := by
        have hs : Array.index_usize u2rs.cfg.DELTA (IScalar.hcast .Usize kq)
            ⦃ r => r = u2rs.cfg.DELTA.val[(IScalar.hcast .Usize kq).val]'(by simp; omega) ⦄ := by
          step; all_goals omega
        rw [ok_of_spec hs hdv, ← gb _ _ (by simp; omega), hku]
        exact cfg_DELTA_val kq.val.toNat (by omega)
      have hnb := htl_nb kq.val.toNat (by omega)
      have hcv : c.val = s.tl.val - stepDelta kq.val.toNat := by
        have hs : s.tl - dv ⦃ r => r.val = s.tl.val - dv.val ⦄ := by
          step; all_goals (rw [hdv_val]; omega)
        rw [ok_of_spec hs hc, hdv_val]
      have hc_rng : 0 ≤ c.val ∧ c.val < 131072 := by rw [hcv]; exact hnb
      by_cases hchd : c = s.hd
      · simp only [hchd, ite_true] at hdo
        obtain ⟨hn1v, hkeep, hcx, hcy, hcz⟩ := hpush c hc_rng.1 hc_rng.2 (n1, ex1, ey1, ez1) hdo
        refine ⟨by omega, fun d c' hd hE => ?_⟩
        by_cases hdk : d = kq.val.toNat
        · subst hdk
          have hcc' : c' = c := IScalar.eq_of_val_eq (by rw [hE.2.2.1, hcv])
          subst hcc'
          exact ⟨n.val, by omega, hcx, hcy, hcz⟩
        · obtain ⟨idx, hidx, h1, h2, h3⟩ := hinv d c' (by omega) hE
          obtain ⟨k1, k2, k3⟩ := hkeep idx hidx
          exact ⟨idx, by omega, by rw [k1]; exact h1, by rw [k2]; exact h2, by rw [k3]; exact h3⟩
      · simp only [hchd, ite_false] at hdo
        obtain ⟨b8, hb8, hdo⟩ := bind_eq_ok hdo
        have hcu : (IScalar.hcast UScalarTy.Usize c).val = c.val.toNat := i32_hcast_usize_val c hc_rng.1
        have hb8_eq : b8 = s.cinf.val[c.val.toNat]! := by
          have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) s.cinf
              (IScalar.hcast .Usize c) ⦃ r => r = s.cinf.val[(IScalar.hcast .Usize c).val]'(by omega) ⦄ := by
            step; all_goals simp only [alloc.vec.Vec.length]; omega
          rw [ok_of_spec hs hb8, ← gb _ _ (by omega), hcu]
        by_cases hfr : (b8 &&& 128#u8) = 0#u8
        · simp only [hfr, ite_true] at hdo
          obtain ⟨hn1v, hkeep, hcx, hcy, hcz⟩ := hpush c hc_rng.1 hc_rng.2 (n1, ex1, ey1, ez1) hdo
          refine ⟨by omega, fun d c' hd hE => ?_⟩
          by_cases hdk : d = kq.val.toNat
          · subst hdk
            have hcc' : c' = c := IScalar.eq_of_val_eq (by rw [hE.2.2.1, hcv])
            subst hcc'
            exact ⟨n.val, by omega, hcx, hcy, hcz⟩
          · obtain ⟨idx, hidx, h1, h2, h3⟩ := hinv d c' (by omega) hE
            obtain ⟨k1, k2, k3⟩ := hkeep idx hidx
            exact ⟨idx, by omega, by rw [k1]; exact h1, by rw [k2]; exact h2, by rw [k3]; exact h3⟩
        · simp only [hfr, ite_false, ok.injEq] at hdo
          rcases hdo with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨by omega, fun d c' hd hE => ?_⟩
          by_cases hdk : d = kq.val.toNat
          · subst hdk
            exfalso
            have hcc' : c' = c := IScalar.eq_of_val_eq (by rw [hE.2.2.1, hcv])
            subst hcc'
            rcases hE.2.2.2.2.2 with h1 | h2
            · exact hchd h1
            · apply hfr
              rw [hb8_eq, u8_and_128_eq_zero_iff]
              exact h2
          · exact hinv d c' (by omega) hE
    by_cases ht1_ge : t1 >= 0#i32
    · simp only [ht1_ge, ite_true, lift, bind_ok] at hbr
      have ht1_0 : 0 ≤ t1.val := by scalar_tac
      by_cases hkq_eq : kq = t1 ^^^ 1#i32
      · simp only [hkq_eq, ite_true, ok.injEq] at hbr
        rcases hbr with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨⟨by omega, by omega, by omega, fun d c' hd hE => ?_⟩, by omega⟩
        by_cases hdk : d = kq.val.toNat
        · subst hdk
          exfalso
          apply hE.2.1
          exact ⟨ht1_0, by rw [← hkq_eq]; omega⟩
        · exact hinv d c' (by omega) hE
      · simp only [hkq_eq, ite_false] at hbr
        have hnt1 : ¬ (0 ≤ t1.val ∧ kq.val = (t1 ^^^ 1#i32).val) := fun ⟨_, he⟩ =>
          hkq_eq (IScalar.eq_of_val_eq he)
        obtain ⟨hn1, hinv1⟩ := hcheck hnt1 hbr
        exact ⟨⟨by omega, by omega, hn1, hinv1⟩, by omega⟩
    · simp only [ht1_ge, ite_false] at hbr
      have ht1_neg : t1.val < 0 := by scalar_tac
      obtain ⟨hn1, hinv1⟩ := hcheck (fun ⟨h0, _⟩ => by omega) hbr
      exact ⟨⟨by omega, by omega, hn1, hinv1⟩, by omega⟩
  · simp only [hlt, ite_false, ok.injEq] at hbody
    rcases hbody with ⟨rfl, rfl, rfl, rfl⟩
    have hkq6 : kq.val = 6 := by scalar_tac
    refine ⟨by omega, fun d c hE => hinv d c (by have := hE.1; omega) hE⟩

theorem gw_entry1_loop1_spec (ax ay az : Array Std.I16 16#usize) (z : Std.Usize) (hz : z.val ≤ 16)
    {ax1 ay1 az1 : Array Std.I16 16#usize}
    (hok : u2rs.gw3.Search.gw_entry1_loop1 ax ay az z = ok (ax1, ay1, az1)) :
    (∀ idx < z.val, ax1.val[idx]! = ax.val[idx]! ∧ ay1.val[idx]! = ay.val[idx]! ∧
      az1.val[idx]! = az.val[idx]!) ∧
    (∀ idx, z.val ≤ idx → idx < 16 → (ax1.val[idx]!).val = 1000 ∧
      (ay1.val[idx]!).val = 1000 ∧ (az1.val[idx]!).val = 1000) := by
  unfold u2rs.gw3.Search.gw_entry1_loop1 at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_entry1_loop1.body p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => 16 - p.2.2.2.val)
    (fun p => z.val ≤ p.2.2.2.val ∧ p.2.2.2.val ≤ 16 ∧
      (∀ idx < z.val, p.1.val[idx]! = ax.val[idx]! ∧ p.2.1.val[idx]! = ay.val[idx]! ∧
        p.2.2.1.val[idx]! = az.val[idx]!) ∧
      (∀ idx, z.val ≤ idx → idx < p.2.2.2.val → (p.1.val[idx]!).val = 1000 ∧
        (p.2.1.val[idx]!).val = 1000 ∧ (p.2.2.1.val[idx]!).val = 1000))
    (fun r =>
      (∀ idx < z.val, r.1.val[idx]! = ax.val[idx]! ∧ r.2.1.val[idx]! = ay.val[idx]! ∧
        r.2.2.val[idx]! = az.val[idx]!) ∧
      (∀ idx, z.val ≤ idx → idx < 16 → (r.1.val[idx]!).val = 1000 ∧
        (r.2.1.val[idx]!).val = 1000 ∧ (r.2.2.val[idx]!).val = 1000))
    ?_ (ax, ay, az, z) (ax1, ay1, az1) ⟨le_refl _, hz, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h1 h2 => by omega⟩ hok
  rintro ⟨ex, ey, ez, i⟩ cf ⟨hzi, hi16, hkeep, hpad⟩ hbody
  unfold u2rs.gw3.Search.gw_entry1_loop1.body at hbody
  by_cases hlt : i < 16#usize
  · simp only [hlt, ite_true] at hbody
    have hi_lt : i.val < 16 := by scalar_tac
    obtain ⟨a3, ha3, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a4, ha4, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a5, ha5, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i1, hi1, hbody⟩ := bind_eq_ok hbody
    simp only [ok.injEq] at hbody; subst hbody
    have ha3e : a3 = ex.set i 1000#i16 := ok_of_spec (by step : Array.update ex i _ ⦃ r => r = ex.set i _ ⦄) ha3
    have ha4e : a4 = ey.set i 1000#i16 := ok_of_spec (by step : Array.update ey i _ ⦃ r => r = ey.set i _ ⦄) ha4
    have ha5e : a5 = ez.set i 1000#i16 := ok_of_spec (by step : Array.update ez i _ ⦃ r => r = ez.set i _ ⦄) ha5
    have hi1v : i1.val = i.val + 1 := ok_of_spec (by step : i + 1#usize ⦃ r => r.val = i.val + 1 ⦄) hi1
    refine ⟨⟨by omega, by omega, fun idx hidx => ?_, fun idx h1 h2 => ?_⟩, by omega⟩
    · rw [ha3e, ha4e, ha5e, Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
        gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact hkeep idx hidx
    · rw [ha3e, ha4e, ha5e, Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
        gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega)]
      by_cases hidx : idx = i.val
      · rw [if_pos hidx, if_pos hidx, if_pos hidx]; exact ⟨by decide, by decide, by decide⟩
      · rw [if_neg hidx, if_neg hidx, if_neg hidx]; exact hpad idx h1 (by omega)
  · simp only [hlt, ite_false, ok.injEq] at hbody; subst hbody
    have hi_eq : i.val = 16 := by scalar_tac
    rw [← hi_eq]; exact ⟨hkeep, hpad⟩

theorem gw_entry1_spec (s : Srch) (t1 : Std.I32)
    (hcinf : s.cinf.val.length = 131072)
    (htl_nb : ∀ k < 6, 0 ≤ s.tl.val - stepDelta k ∧ s.tl.val - stepDelta k < 131072)
    {s1 : Srch} (hok : u2rs.gw3.Search.gw_entry1 s t1 = ok s1) :
    GwPrepFrame s s1 ∧
    s1.gw = { s.gw with w_ne := s1.gw.w_ne, w_ex := s1.gw.w_ex, w_ey := s1.gw.w_ey, w_ez := s1.gw.w_ez } ∧
    s1.gw.w_ne.val ≤ 6 ∧
    (∀ d c, IsEntry1 s t1 d c → ∃ idx < s1.gw.w_ne.val,
      (s1.gw.w_ex.val[idx]!).val = L42.cx c.val.toNat ∧
      (s1.gw.w_ey.val[idx]!).val = L42.cy c.val.toNat ∧
      (s1.gw.w_ez.val[idx]!).val = L42.cz c.val.toNat) ∧
    (∀ idx, s1.gw.w_ne.val ≤ idx → idx < 16 → (s1.gw.w_ex.val[idx]!).val = 1000 ∧
      (s1.gw.w_ey.val[idx]!).val = 1000 ∧ (s1.gw.w_ez.val[idx]!).val = 1000) := by
  unfold u2rs.gw3.Search.gw_entry1 at hok
  obtain ⟨⟨z, a, a1, a2⟩, h0, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨a3, a4, a5⟩, h1, hok⟩ := bind_eq_ok hok
  simp only [ok.injEq] at hok; subst hok
  obtain ⟨hz6, hent⟩ := gw_entry1_loop0_spec s t1 hcinf htl_nb h0
  obtain ⟨hkeep, hpad⟩ := gw_entry1_loop1_spec a a1 a2 z (by omega) h1
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hz6, fun d c hE => ?_, hpad⟩
  obtain ⟨idx, hidx, hx, hy, hz⟩ := hent d c hE
  obtain ⟨k1, k2, k3⟩ := hkeep idx hidx
  exact ⟨idx, hidx, by rw [k1]; exact hx, by rw [k2]; exact hy, by rw [k3]; exact hz⟩

theorem gw_f2_has_spec (s : Srch) (c2 : Std.I32) (hne : s.gw.w_ne2.val ≤ 30) {dup : Bool}
    (hok : u2rs.gw3.Search.gw_f2_has s c2 = ok dup) :
    dup = true ↔ ∃ z < s.gw.w_ne2.val, s.gw.w_f2.val[z]! = c2 := by
  unfold u2rs.gw3.Search.gw_f2_has u2rs.gw3.Search.gw_f2_has_loop at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_f2_has_loop.body s c2 p.1 p.2)
    (fun p => s.gw.w_ne2.val - p.2.val)
    (fun p => p.2.val ≤ s.gw.w_ne2.val ∧ (p.1 = true ↔ ∃ z < p.2.val, s.gw.w_f2.val[z]! = c2))
    (fun r => r = true ↔ ∃ z < s.gw.w_ne2.val, s.gw.w_f2.val[z]! = c2)
    ?_ (false, 0#usize) dup ⟨by simp, by simp⟩ hok
  rintro ⟨d1, z⟩ cf ⟨hzle, hinv⟩ hbody
  unfold u2rs.gw3.Search.gw_f2_has_loop.body at hbody
  by_cases hzlt : z < s.gw.w_ne2
  · simp only [hzlt, ite_true] at hbody
    have hzlt' : z.val < s.gw.w_ne2.val := by scalar_tac
    cases d1 with
    | true =>
      simp only [ite_true, ok.injEq] at hbody; subst hbody
      exact ⟨fun _ => let ⟨i, hi, he⟩ := hinv.mp rfl; ⟨i, by omega, he⟩, fun _ => rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hbody
      obtain ⟨i, hi, hbody⟩ := bind_eq_ok hbody
      obtain ⟨d2, hd2, hbody⟩ := bind_eq_ok hbody
      obtain ⟨z1, hz1, hbody⟩ := bind_eq_ok hbody
      simp only [ok.injEq] at hbody; subst hbody
      have hi_eq : i = s.gw.w_f2.val[z.val]! := by
        have hs : Array.index_usize s.gw.w_f2 z ⦃ r => r = s.gw.w_f2.val[z.val]'(by simp; omega) ⦄ := by step
        rw [ok_of_spec hs hi, ← gb _ _ (by simp; omega)]
      have hz1v : z1.val = z.val + 1 := ok_of_spec (by step : z + 1#usize ⦃ r => r.val = z.val + 1 ⦄) hz1
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      by_cases he : i = c2
      · simp only [he, ite_true, ok.injEq] at hd2; subst hd2
        exact ⟨fun _ => ⟨z.val, by omega, by rw [← hi_eq]; exact he⟩, fun _ => rfl⟩
      · simp only [he, ite_false, ok.injEq] at hd2; subst hd2
        constructor
        · intro h; cases h
        · rintro ⟨idx, hidx, hfeq⟩
          by_cases hiz : idx = z.val
          · subst hiz; exact absurd (hi_eq.trans hfeq) he
          · exact hinv.mpr ⟨idx, by omega, hfeq⟩
  · simp only [hzlt, ite_false, ok.injEq] at hbody; subst hbody
    have hzeq : z.val = s.gw.w_ne2.val := by scalar_tac
    rw [← hzeq]; exact hinv

/-- Lane invariant of `w_f2` / `w_fx` / `w_fy` / `w_fz`: every entry `z < w_ne2` holds a cell
`c = w_f2[z]` in `[0, 131072)` whose coordinates are stored in `(w_fx, w_fy, w_fz)[z / 16][z % 16]`. -/
def F2Inv (s : Srch) : Prop :=
  s.gw.w_ne2.val ≤ 30 ∧
  ∀ z < s.gw.w_ne2.val,
    let c := s.gw.w_f2.val[z]!
    0 ≤ c.val ∧ c.val < 131072 ∧
    ((s.gw.w_fx.val[z / 16]!).val[z % 16]!).val = L42.cx c.val.toNat ∧
    ((s.gw.w_fy.val[z / 16]!).val[z % 16]!).val = L42.cy c.val.toNat ∧
    ((s.gw.w_fz.val[z / 16]!).val[z % 16]!).val = L42.cz c.val.toNat

theorem gw_f2_push_spec (s : Srch) (c2 : Std.I32) (hc2 : 0 ≤ c2.val ∧ c2.val < 131072)
    (hinv : F2Inv s) {s' : Srch}
    (hok : u2rs.gw3.Search.gw_f2_push s c2 = ok s') :
    GwPrepFrame s s' ∧
    s'.gw = { s.gw with w_ne2 := s'.gw.w_ne2, w_fx := s'.gw.w_fx, w_fy := s'.gw.w_fy,
              w_fz := s'.gw.w_fz, w_f2 := s'.gw.w_f2 } ∧
    s'.gw.w_ne2.val = s.gw.w_ne2.val + 1 ∧
    F2Inv s' ∧
    (∀ z < s.gw.w_ne2.val, s'.gw.w_f2.val[z]! = s.gw.w_f2.val[z]!) ∧
    s'.gw.w_f2.val[s.gw.w_ne2.val]! = c2 := by
  unfold u2rs.gw3.Search.gw_f2_push at hok
  obtain ⟨hne30, hf2⟩ := hinv
  obtain ⟨a, ha, hok⟩ := bind_eq_ok hok
  obtain ⟨ix, hix, hok⟩ := bind_eq_ok hok
  obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
  simp only [lift, bind_ok] at hok
  obtain ⟨⟨a1, fb1⟩, hfb1, hok⟩ := bind_eq_ok hok
  obtain ⟨a2, ha2, hok⟩ := bind_eq_ok hok
  obtain ⟨iy, hiy, hok⟩ := bind_eq_ok hok
  simp only [lift, bind_ok] at hok
  obtain ⟨⟨a3, fb2⟩, hfb2, hok⟩ := bind_eq_ok hok
  obtain ⟨a4, ha4, hok⟩ := bind_eq_ok hok
  obtain ⟨iz, hiz, hok⟩ := bind_eq_ok hok
  simp only [lift, bind_ok] at hok
  obtain ⟨⟨a5, fb3⟩, hfb3, hok⟩ := bind_eq_ok hok
  obtain ⟨a6, ha6, hok⟩ := bind_eq_ok hok
  obtain ⟨i10, hi10, hok⟩ := bind_eq_ok hok
  simp only [ok.injEq] at hok; subst hok
  -- Extract `w_ne2 < 30` from the fact that `Array.update s.gw.w_f2 s.gw.w_ne2 c2 = ok a`
  have hne_lt : s.gw.w_ne2.val < 30 := by
    by_contra hge
    have hspec : Array.update s.gw.w_f2 s.gw.w_ne2 c2 = fail .panic := by
      simp [Array.update, hge]; omega
    rw [hspec] at ha; cases ha
  have ha_eq : a = s.gw.w_f2.set s.gw.w_ne2 c2 :=
    ok_of_spec (by step : Array.update s.gw.w_f2 s.gw.w_ne2 c2 ⦃ r => r = s.gw.w_f2.set s.gw.w_ne2 c2 ⦄) ha
  have hi1v : i1.val = s.gw.w_ne2.val / 16 := usize_shr_4_eq_ok s.gw.w_ne2 i1 (by omega) hi1
  have hi2v : (s.gw.w_ne2 &&& 15#usize).val = s.gw.w_ne2.val % 16 := usize_and_15_val s.gw.w_ne2
  have hixv : ix.val = L42.cx c2.val.toNat := ok_of_spec (Geometry.cx_spec c2 hc2.1) hix
  have hiyv : iy.val = L42.cy c2.val.toNat := ok_of_spec (Geometry.cy_spec c2 hc2.1) hiy
  have hizv : iz.val = L42.cz c2.val.toNat := ok_of_spec (Geometry.cz_spec c2 hc2.1 hc2.2) hiz
  have hix_b : -32768 ≤ ix.val ∧ ix.val ≤ 32767 := by rw [hixv]; try unfold L42.cx; omega
  have hiy_b : -32768 ≤ iy.val ∧ iy.val ≤ 32767 := by rw [hiyv]; try unfold L42.cy; omega
  have hiz_b : -32768 ≤ iz.val ∧ iz.val ≤ 32767 := by rw [hizv]; try unfold L42.cz; omega
  have hfb1p : a1 = s.gw.w_fx.val[i1.val]! ∧ fb1 a2 = s.gw.w_fx.set i1 a2 := by
    have hs : Array.index_mut_usize s.gw.w_fx i1 ⦃ p => p.1 = s.gw.w_fx.val[i1.val]'(by simp; omega) ∧ p.2 a2 = s.gw.w_fx.set i1 a2 ⦄ := by
      step; all_goals simp; omega
    obtain ⟨h1, h2⟩ := ok_of_spec hs hfb1
    exact ⟨by rw [h1, ← gb _ _ (by simp; omega)], h2⟩
  have hfb2p : a3 = s.gw.w_fy.val[i1.val]! ∧ fb2 a4 = s.gw.w_fy.set i1 a4 := by
    have hs : Array.index_mut_usize s.gw.w_fy i1 ⦃ p => p.1 = s.gw.w_fy.val[i1.val]'(by simp; omega) ∧ p.2 a4 = s.gw.w_fy.set i1 a4 ⦄ := by
      step; all_goals simp; omega
    obtain ⟨h1, h2⟩ := ok_of_spec hs hfb2
    exact ⟨by rw [h1, ← gb _ _ (by simp; omega)], h2⟩
  have hfb3p : a5 = s.gw.w_fz.val[i1.val]! ∧ fb3 a6 = s.gw.w_fz.set i1 a6 := by
    have hs : Array.index_mut_usize s.gw.w_fz i1 ⦃ p => p.1 = s.gw.w_fz.val[i1.val]'(by simp; omega) ∧ p.2 a6 = s.gw.w_fz.set i1 a6 ⦄ := by
      step; all_goals simp; omega
    obtain ⟨h1, h2⟩ := ok_of_spec hs hfb3
    exact ⟨by rw [h1, ← gb _ _ (by simp; omega)], h2⟩
  have ha2e : a2 = a1.set (s.gw.w_ne2 &&& 15#usize) (IScalar.cast .I16 ix) :=
    ok_of_spec (by step; all_goals omega : Array.update a1 _ _ ⦃ r => r = a1.set _ _ ⦄) ha2
  have ha4e : a4 = a3.set (s.gw.w_ne2 &&& 15#usize) (IScalar.cast .I16 iy) :=
    ok_of_spec (by step; all_goals omega : Array.update a3 _ _ ⦃ r => r = a3.set _ _ ⦄) ha4
  have ha6e : a6 = a5.set (s.gw.w_ne2 &&& 15#usize) (IScalar.cast .I16 iz) :=
    ok_of_spec (by step; all_goals omega : Array.update a5 _ _ ⦃ r => r = a5.set _ _ ⦄) ha6
  have hi10v : i10.val = s.gw.w_ne2.val + 1 :=
    ok_of_spec (by step : s.gw.w_ne2 + 1#usize ⦃ r => r.val = s.gw.w_ne2.val + 1 ⦄) hi10
  have ha_get : ∀ z, a.val[z]! = if z = s.gw.w_ne2.val then c2 else s.gw.w_f2.val[z]! := by
    intro z; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hi10v, ⟨by omega, fun z hz => ?_⟩,
    fun z hz => by dsimp only; rw [ha_get, if_neg (by omega)],
    by dsimp only; rw [ha_get, if_pos rfl]⟩
  dsimp only
  rw [ha_get, hfb1p.2, hfb2p.2, hfb3p.2, Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
    gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), hi1v]
  by_cases hzn : z = s.gw.w_ne2.val
  · subst hzn
    rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, ha2e, ha4e, ha6e,
      Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
      gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega),
      hi2v, if_pos rfl, if_pos rfl, if_pos rfl,
      i32_cast_i16_val ix hix_b.1 hix_b.2, i32_cast_i16_val iy hiy_b.1 hiy_b.2,
      i32_cast_i16_val iz hiz_b.1 hiz_b.2]
    exact ⟨hc2.1, hc2.2, hixv, hiyv, hizv⟩
  · rw [if_neg hzn]
    obtain ⟨h0, h1, hx, hy, hz'⟩ := hf2 z (by omega)
    by_cases hdiv : z / 16 = s.gw.w_ne2.val / 16
    · have hmod : z % 16 ≠ s.gw.w_ne2.val % 16 := by omega
      rw [if_pos hdiv, if_pos hdiv, if_pos hdiv, ha2e, ha4e, ha6e,
        Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
        gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega),
        hi2v, if_neg hmod, if_neg hmod, if_neg hmod, hfb1p.1, hfb2p.1, hfb3p.1, hi1v, ← hdiv]
      exact ⟨h0, h1, hx, hy, hz'⟩
    · rw [if_neg hdiv, if_neg hdiv, if_neg hdiv]
      exact ⟨h0, h1, hx, hy, hz'⟩

theorem gw_entry2_from_spec (s : Srch) (i c t0 : Std.I32)
    (hi : 0 ≤ i.val ∧ i.val < 6) (hcinf : s.cinf.val.length = 131072)
    (hc_nb : ∀ k < 6, 0 ≤ c.val - stepDelta k ∧ c.val - stepDelta k < 131072)
    (hinv : F2Inv s) {s' : Srch}
    (hok : u2rs.gw3.Search.gw_entry2_from s i c t0 = ok s') :
    GwPrepFrame s s' ∧
    s'.gw = { s.gw with w_ne2 := s'.gw.w_ne2, w_fx := s'.gw.w_fx, w_fy := s'.gw.w_fy,
              w_fz := s'.gw.w_fz, w_f2 := s'.gw.w_f2 } ∧
    s.gw.w_ne2.val ≤ s'.gw.w_ne2.val ∧
    F2Inv s' ∧
    (∀ z < s.gw.w_ne2.val, s'.gw.w_f2.val[z]! = s.gw.w_f2.val[z]!) ∧
    (∀ k2 c2, k2 < 6 → k2 ≠ i.val.toNat ^^^ 1 →
      ¬ (0 ≤ t0.val ∧ (k2 : Int) = (t0 ^^^ 1#i32).val) →
      c2.val = c.val - stepDelta k2 → c2 ≠ s.tl →
      (c2 = s.hd ∨ ((s.cinf.val[c2.val.toNat]!).val &&& 128) = 0) →
      ∃ z < s'.gw.w_ne2.val, s'.gw.w_f2.val[z]! = c2) := by
  unfold u2rs.gw3.Search.gw_entry2_from u2rs.gw3.Search.gw_entry2_from_loop at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_entry2_from_loop.body i c t0 p.1 p.2)
    (fun p => (6 - p.2.val).toNat)
    (fun p =>
      let sc := p.1; let k2 := p.2
      0 ≤ k2.val ∧ k2.val ≤ 6 ∧ GwPrepFrame s sc ∧
      sc.gw = { s.gw with w_ne2 := sc.gw.w_ne2, w_fx := sc.gw.w_fx, w_fy := sc.gw.w_fy,
                w_fz := sc.gw.w_fz, w_f2 := sc.gw.w_f2 } ∧
      s.gw.w_ne2.val ≤ sc.gw.w_ne2.val ∧ F2Inv sc ∧
      (∀ z < s.gw.w_ne2.val, sc.gw.w_f2.val[z]! = s.gw.w_f2.val[z]!) ∧
      (∀ d c2, d < k2.val.toNat → d ≠ i.val.toNat ^^^ 1 →
        ¬ (0 ≤ t0.val ∧ (d : Int) = (t0 ^^^ 1#i32).val) →
        c2.val = c.val - stepDelta d → c2 ≠ s.tl →
        (c2 = s.hd ∨ ((s.cinf.val[c2.val.toNat]!).val &&& 128) = 0) →
        ∃ z < sc.gw.w_ne2.val, sc.gw.w_f2.val[z]! = c2))
    (fun r =>
      GwPrepFrame s r ∧
      r.gw = { s.gw with w_ne2 := r.gw.w_ne2, w_fx := r.gw.w_fx, w_fy := r.gw.w_fy,
               w_fz := r.gw.w_fz, w_f2 := r.gw.w_f2 } ∧
      s.gw.w_ne2.val ≤ r.gw.w_ne2.val ∧ F2Inv r ∧
      (∀ z < s.gw.w_ne2.val, r.gw.w_f2.val[z]! = s.gw.w_f2.val[z]!) ∧
      (∀ k2 c2, k2 < 6 → k2 ≠ i.val.toNat ^^^ 1 →
        ¬ (0 ≤ t0.val ∧ (k2 : Int) = (t0 ^^^ 1#i32).val) →
        c2.val = c.val - stepDelta k2 → c2 ≠ s.tl →
        (c2 = s.hd ∨ ((s.cinf.val[c2.val.toNat]!).val &&& 128) = 0) →
        ∃ z < r.gw.w_ne2.val, r.gw.w_f2.val[z]! = c2))
    ?_ (s, 0#i32) s'
    ⟨by decide, by decide, GwPrepFrame.refl s, rfl, le_refl _, hinv, fun _ _ => rfl, fun _ _ h => by simp at h⟩ hok
  rintro ⟨sc, k2⟩ cf ⟨hk0, hk6, hF, hgw, hnele, hF2, hkeep0, hcov⟩ hbody
  unfold u2rs.gw3.Search.gw_entry2_from_loop.body at hbody
  by_cases hlt : k2 < 6#i32
  · simp only [hlt, ite_true, lift, bind_ok] at hbody
    have hk2_lt : k2.val < 6 := by clear hgw; scalar_tac
    obtain ⟨sc1, hbr, hbody⟩ := bind_eq_ok hbody
    obtain ⟨k21, hk21, hbody⟩ := bind_eq_ok hbody
    simp only [ok.injEq] at hbody; subst hbody
    have hk21v : k21.val = k2.val + 1 := ok_of_spec (by step : k2 + 1#i32 ⦃ r => r.val = k2.val + 1 ⦄) hk21
    -- Common inner block for pushing `c2 = c - DELTA[k2]`
    have hinner : k2.val.toNat ≠ i.val.toNat ^^^ 1 →
        ¬ (0 ≤ t0.val ∧ k2.val = (t0 ^^^ 1#i32).val) →
        (do
          let i3 ← lift (IScalar.hcast .Usize k2)
          let i4 ← Array.index_usize u2rs.cfg.DELTA i3
          let c2 ← c - i4
          if c2 = sc.tl then ok sc
          else if c2 != sc.hd then
            let i5 ← lift (IScalar.hcast .Usize c2)
            let i6 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) sc.cinf i5
            let i7 ← lift (i6 &&& 128#u8)
            if i7 != 0#u8 then ok sc
            else
              let b ← u2rs.gw3.Search.gw_f2_has sc c2
              if b then ok sc else u2rs.gw3.Search.gw_f2_push sc c2
          else
            let b ← u2rs.gw3.Search.gw_f2_has sc c2
            if b then ok sc else u2rs.gw3.Search.gw_f2_push sc c2) = ok sc1 →
        GwPrepFrame s sc1 ∧
        sc1.gw = { s.gw with w_ne2 := sc1.gw.w_ne2, w_fx := sc1.gw.w_fx, w_fy := sc1.gw.w_fy,
                   w_fz := sc1.gw.w_fz, w_f2 := sc1.gw.w_f2 } ∧
        s.gw.w_ne2.val ≤ sc1.gw.w_ne2.val ∧ F2Inv sc1 ∧
        (∀ z < s.gw.w_ne2.val, sc1.gw.w_f2.val[z]! = s.gw.w_f2.val[z]!) ∧
        (∀ d c2, d < k21.val.toNat → d ≠ i.val.toNat ^^^ 1 →
          ¬ (0 ≤ t0.val ∧ (d : Int) = (t0 ^^^ 1#i32).val) →
          c2.val = c.val - stepDelta d → c2 ≠ s.tl →
          (c2 = s.hd ∨ ((s.cinf.val[c2.val.toNat]!).val &&& 128) = 0) →
          ∃ z < sc1.gw.w_ne2.val, sc1.gw.w_f2.val[z]! = c2) := by
      intro hki hnt0 hdo
      simp only [lift, bind_ok] at hdo
      have hku : (IScalar.hcast UScalarTy.Usize k2).val = k2.val.toNat := i32_hcast_usize_val k2 hk0
      obtain ⟨dv, hdv, hdo⟩ := bind_eq_ok hdo
      obtain ⟨c2, hc2, hdo⟩ := bind_eq_ok hdo
      have hdv_val : dv.val = stepDelta k2.val.toNat := by
        have hs : Array.index_usize u2rs.cfg.DELTA (IScalar.hcast .Usize k2)
            ⦃ r => r = u2rs.cfg.DELTA.val[(IScalar.hcast .Usize k2).val]'(by simp; omega) ⦄ := by
          step; all_goals omega
        rw [ok_of_spec hs hdv, ← gb _ _ (by simp; omega), hku]
        exact cfg_DELTA_val k2.val.toNat (by omega)
      have hc2v : c2.val = c.val - stepDelta k2.val.toNat := by
        have hnb := hc_nb k2.val.toNat (by omega)
        have hs : c - dv ⦃ r => r.val = c.val - dv.val ⦄ := by
          step; all_goals (rw [hdv_val]; omega)
        rw [ok_of_spec hs hc2, hdv_val]
      have hc2_rng : 0 ≤ c2.val ∧ c2.val < 131072 := by rw [hc2v]; exact hc_nb k2.val.toNat (by omega)
      -- Common `has / push` tail
      have hhas_push : (do let b ← u2rs.gw3.Search.gw_f2_has sc c2; if b then ok sc else u2rs.gw3.Search.gw_f2_push sc c2) = ok sc1 →
          GwPrepFrame s sc1 ∧
          sc1.gw = { s.gw with w_ne2 := sc1.gw.w_ne2, w_fx := sc1.gw.w_fx, w_fy := sc1.gw.w_fy,
                     w_fz := sc1.gw.w_fz, w_f2 := sc1.gw.w_f2 } ∧
          s.gw.w_ne2.val ≤ sc1.gw.w_ne2.val ∧ F2Inv sc1 ∧
          (∀ z < s.gw.w_ne2.val, sc1.gw.w_f2.val[z]! = s.gw.w_f2.val[z]!) ∧
          (∀ d c2', d < k21.val.toNat → d ≠ i.val.toNat ^^^ 1 →
            ¬ (0 ≤ t0.val ∧ (d : Int) = (t0 ^^^ 1#i32).val) →
            c2'.val = c.val - stepDelta d → c2' ≠ s.tl →
            (c2' = s.hd ∨ ((s.cinf.val[c2'.val.toNat]!).val &&& 128) = 0) →
            ∃ z < sc1.gw.w_ne2.val, sc1.gw.w_f2.val[z]! = c2') := by
        intro hhp
        obtain ⟨b, hb, hhp⟩ := bind_eq_ok hhp
        have hb_iff := gw_f2_has_spec sc c2 hF2.1 hb
        cases b with
        | true =>
          simp only [ite_true, ok.injEq] at hhp; subst hhp
          obtain ⟨z0, hz0, hz0_eq⟩ := hb_iff.mp rfl
          refine ⟨hF, hgw, hnele, hF2, hkeep0, fun d c2' hd h1 h2 h3 h4 h5 => ?_⟩
          by_cases hdk : d = k2.val.toNat
          · subst hdk
            have hce : c2' = c2 := IScalar.eq_of_val_eq (by rw [h3, hc2v])
            subst hce; exact ⟨z0, hz0, hz0_eq⟩
          · exact hcov d c2' (by omega) h1 h2 h3 h4 h5
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hhp
          obtain ⟨hFp, hgwp, hnep, hF2p, hkeepp, hnewp⟩ := gw_f2_push_spec sc c2 hc2_rng hF2 hhp
          refine ⟨hF.trans hFp, by rw [hgwp, hgw], by omega, hF2p,
            fun z hz => (hkeepp z (by omega)).trans (hkeep0 z hz),
            fun d c2' hd h1 h2 h3 h4 h5 => ?_⟩
          by_cases hdk : d = k2.val.toNat
          · subst hdk
            have hce : c2' = c2 := IScalar.eq_of_val_eq (by rw [h3, hc2v])
            subst hce; exact ⟨sc.gw.w_ne2.val, by omega, hnewp⟩
          · obtain ⟨z, hz, hze⟩ := hcov d c2' (by omega) h1 h2 h3 h4 h5
            exact ⟨z, by omega, (hkeepp z hz).trans hze⟩
      by_cases htl_eq : c2 = sc.tl
      · simp only [htl_eq, ite_true, ok.injEq] at hdo; subst hdo
        refine ⟨hF, hgw, hnele, hF2, hkeep0, fun d c2' hd h1 h2 h3 h4 h5 => ?_⟩
        by_cases hdk : d = k2.val.toNat
        · subst hdk
          have hce : c2' = c2 := IScalar.eq_of_val_eq (by rw [h3, hc2v])
          subst hce; rw [hF.tl] at htl_eq; exact absurd htl_eq h4
        · exact hcov d c2' (by omega) h1 h2 h3 h4 h5
      · simp only [htl_eq, ite_false] at hdo
        by_cases hhd_ne : c2 != sc.hd
        · simp only [hhd_ne, ite_true] at hdo
          obtain ⟨b8, hb8, hdo⟩ := bind_eq_ok hdo
          have hc2u : (IScalar.hcast UScalarTy.Usize c2).val = c2.val.toNat := i32_hcast_usize_val c2 hc2_rng.1
          have hb8_eq : b8 = s.cinf.val[c2.val.toNat]! := by
            have hcl : sc.cinf.val.length = 131072 := by rw [hF.cinf]; exact hcinf
            have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) sc.cinf
                (IScalar.hcast .Usize c2) ⦃ r => r = sc.cinf.val[(IScalar.hcast .Usize c2).val]'(by omega) ⦄ := by
              step; all_goals simp only [alloc.vec.Vec.length]; omega
            rw [ok_of_spec hs hb8, ← gb _ _ (by omega), hc2u, hF.cinf]
          by_cases hblk : (b8 &&& 128#u8) != 0#u8
          · simp only [hblk, ite_true, ok.injEq] at hdo; subst hdo
            refine ⟨hF, hgw, hnele, hF2, hkeep0, fun d c2' hd h1 h2 h3 h4 h5 => ?_⟩
            by_cases hdk : d = k2.val.toNat
            · subst hdk
              exfalso
              have hce : c2' = c2 := IScalar.eq_of_val_eq (by rw [h3, hc2v])
              subst hce
              rcases h5 with h5a | h5b
              · rw [← hF.hd] at h5a; exact (bne_iff_ne.mp hhd_ne) h5a
              · apply (bne_iff_ne.mp hblk)
                rw [hb8_eq, u8_and_128_eq_zero_iff]
                exact h5b
            · exact hcov d c2' (by omega) h1 h2 h3 h4 h5
          · simp only [hblk, ite_false] at hdo
            exact hhas_push hdo
        · simp only [hhd_ne, ite_false] at hdo
          exact hhas_push hdo
    by_cases hne_i : k2 != i ^^^ 1#i32
    · simp only [hne_i, ite_true] at hbr
      have hki : k2.val.toNat ≠ i.val.toNat ^^^ 1 := by
        intro heq
        apply bne_iff_ne.mp hne_i
        apply IScalar.eq_of_val_eq
        rw [i32_xor_one_val i hi.1 hi.2]
        omega
      by_cases ht0_ge : t0 >= 0#i32
      · simp only [ht0_ge, ite_true, lift, bind_ok] at hbr
        have ht0_0 : 0 ≤ t0.val := by clear hgw; scalar_tac
        by_cases hk2_t0 : k2 = t0 ^^^ 1#i32
        · simp only [hk2_t0, ite_true, ok.injEq] at hbr; subst hbr
          refine ⟨⟨by omega, by omega, hF, hgw, hnele, hF2, hkeep0, fun d c2' hd h1 h2 h3 h4 h5 => ?_⟩, by omega⟩
          by_cases hdk : d = k2.val.toNat
          · subst hdk; exfalso; exact h2 ⟨ht0_0, by rw [← hk2_t0]; omega⟩
          · exact hcov d c2' (by omega) h1 h2 h3 h4 h5
        · simp only [hk2_t0, ite_false] at hbr
          have hnt0 : ¬ (0 ≤ t0.val ∧ k2.val = (t0 ^^^ 1#i32).val) := fun ⟨_, he⟩ =>
            hk2_t0 (IScalar.eq_of_val_eq he)
          obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hinner hki hnt0 hbr
          exact ⟨⟨by omega, by omega, r1, r2, r3, r4, r5, r6⟩, by omega⟩
      · simp only [ht0_ge, ite_false] at hbr
        have ht0_neg : t0.val < 0 := by clear hgw; scalar_tac
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hinner hki (fun ⟨h0, _⟩ => by omega) hbr
        exact ⟨⟨by omega, by omega, r1, r2, r3, r4, r5, r6⟩, by omega⟩
    · simp only [hne_i, ite_false, ok.injEq] at hbr; subst hbr
      have heq_i : k2 = i ^^^ 1#i32 := by by_contra hc; exact hne_i (bne_iff_ne.mpr hc)
      have hk2_i : k2.val.toNat = i.val.toNat ^^^ 1 := by
        have := congrArg IScalar.val heq_i
        rw [i32_xor_one_val i hi.1 hi.2] at this
        omega
      refine ⟨⟨by omega, by omega, hF, hgw, hnele, hF2, hkeep0, fun d c2' hd h1 h2 h3 h4 h5 => ?_⟩, by omega⟩
      by_cases hdk : d = k2.val.toNat
      · subst hdk; exact absurd hk2_i h1
      · exact hcov d c2' (by omega) h1 h2 h3 h4 h5
  · simp only [hlt, ite_false, ok.injEq] at hbody; subst hbody
    have hk2_6 : k2.val = 6 := by clear hgw; scalar_tac
    exact ⟨hF, hgw, hnele, hF2, hkeep0, fun d c2 hd => hcov d c2 (by omega)⟩

theorem gw_entry2_spec (s : Srch) (t0 t1 : Std.I32)
    (hcinf : s.cinf.val.length = 131072)
    (htl_nb : ∀ k < 6, 0 ≤ s.tl.val - stepDelta k ∧ s.tl.val - stepDelta k < 131072)
    (hfree_nb : ∀ c : Std.I32, 0 ≤ c.val → c.val < 131072 →
      ((s.cinf.val[c.val.toNat]!).val &&& 128) = 0 →
      ∀ k < 6, 0 ≤ c.val - stepDelta k ∧ c.val - stepDelta k < 131072)
    (hinv : F2Inv s) {s' : Srch}
    (hok : u2rs.gw3.Search.gw_entry2 s t0 t1 = ok s') :
    GwPrepFrame s s' ∧
    s'.gw = { s.gw with w_ne2 := s'.gw.w_ne2, w_fx := s'.gw.w_fx, w_fy := s'.gw.w_fy,
              w_fz := s'.gw.w_fz, w_f2 := s'.gw.w_f2 } ∧
    F2Inv s' ∧
    (∀ i k2 c c2, IsEntry2 s t0 t1 i k2 c c2 →
      ∃ z < s'.gw.w_ne2.val, s'.gw.w_f2.val[z]! = c2) := by
  unfold u2rs.gw3.Search.gw_entry2 u2rs.gw3.Search.gw_entry2_loop at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_entry2_loop.body t0 t1 p.1 p.2)
    (fun p => (6 - p.2.val).toNat)
    (fun p =>
      let sc := p.1; let i := p.2
      0 ≤ i.val ∧ i.val ≤ 6 ∧ GwPrepFrame s sc ∧
      sc.gw = { s.gw with w_ne2 := sc.gw.w_ne2, w_fx := sc.gw.w_fx, w_fy := sc.gw.w_fy,
                w_fz := sc.gw.w_fz, w_f2 := sc.gw.w_f2 } ∧
      F2Inv sc ∧
      (∀ d k2 c c2, d < i.val.toNat → IsEntry2 s t0 t1 d k2 c c2 →
        ∃ z < sc.gw.w_ne2.val, sc.gw.w_f2.val[z]! = c2))
    (fun r =>
      GwPrepFrame s r ∧
      r.gw = { s.gw with w_ne2 := r.gw.w_ne2, w_fx := r.gw.w_fx, w_fy := r.gw.w_fy,
               w_fz := r.gw.w_fz, w_f2 := r.gw.w_f2 } ∧
      F2Inv r ∧
      (∀ i k2 c c2, IsEntry2 s t0 t1 i k2 c c2 →
        ∃ z < r.gw.w_ne2.val, r.gw.w_f2.val[z]! = c2))
    ?_ (s, 0#i32) s'
    ⟨by decide, by decide, GwPrepFrame.refl s, rfl, hinv, fun _ _ _ _ h => by simp at h⟩ hok
  rintro ⟨sc, i⟩ cf ⟨hi0, hi6, hF, hgw, hF2, hcov⟩ hbody
  unfold u2rs.gw3.Search.gw_entry2_loop.body at hbody
  by_cases hlt : i < 6#i32
  · simp only [hlt, ite_true] at hbody
    have hi_lt : i.val < 6 := by clear hgw; scalar_tac
    obtain ⟨sc1, hbr, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i1, hi1, hbody⟩ := bind_eq_ok hbody
    simp only [ok.injEq] at hbody; subst hbody
    have hi1v : i1.val = i.val + 1 := ok_of_spec (by step : i + 1#i32 ⦃ r => r.val = i.val + 1 ⦄) hi1
    have hcheck : ¬ (0 ≤ t1.val ∧ i.val = (t1 ^^^ 1#i32).val) →
        (do
          let i2 ← lift (IScalar.hcast .Usize i)
          let i3 ← Array.index_usize u2rs.cfg.DELTA i2
          let c ← sc.tl - i3
          if c = sc.hd then
            if c != sc.hd then u2rs.gw3.Search.gw_entry2_from sc i c t0 else ok sc
          else
            let i4 ← lift (IScalar.hcast .Usize c)
            let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) sc.cinf i4
            let i6 ← lift (i5 &&& 128#u8)
            if i6 = 0#u8 then
              if c != sc.hd then u2rs.gw3.Search.gw_entry2_from sc i c t0 else ok sc
            else ok sc) = ok sc1 →
        GwPrepFrame s sc1 ∧
        sc1.gw = { s.gw with w_ne2 := sc1.gw.w_ne2, w_fx := sc1.gw.w_fx, w_fy := sc1.gw.w_fy,
                   w_fz := sc1.gw.w_fz, w_f2 := sc1.gw.w_f2 } ∧
        F2Inv sc1 ∧
        (∀ d k2 c c2, d < i1.val.toNat → IsEntry2 s t0 t1 d k2 c c2 →
          ∃ z < sc1.gw.w_ne2.val, sc1.gw.w_f2.val[z]! = c2) := by
      intro hnt1 hdo
      simp only [lift, bind_ok] at hdo
      have hiu : (IScalar.hcast UScalarTy.Usize i).val = i.val.toNat := i32_hcast_usize_val i hi0
      obtain ⟨dv, hdv, hdo⟩ := bind_eq_ok hdo
      obtain ⟨c, hc, hdo⟩ := bind_eq_ok hdo
      have hdv_val : dv.val = stepDelta i.val.toNat := by
        have hs : Array.index_usize u2rs.cfg.DELTA (IScalar.hcast .Usize i)
            ⦃ r => r = u2rs.cfg.DELTA.val[(IScalar.hcast .Usize i).val]'(by simp; omega) ⦄ := by
          step; all_goals omega
        rw [ok_of_spec hs hdv, ← gb _ _ (by simp; omega), hiu]
        exact cfg_DELTA_val i.val.toNat (by omega)
      have hcv : c.val = s.tl.val - stepDelta i.val.toNat := by
        have hnb := htl_nb i.val.toNat (by omega)
        have hs : sc.tl - dv ⦃ r => r.val = sc.tl.val - dv.val ⦄ := by
          step; all_goals (rw [hF.tl, hdv_val]; omega)
        rw [ok_of_spec hs hc, hF.tl, hdv_val]
      have hc_rng : 0 ≤ c.val ∧ c.val < 131072 := by rw [hcv]; exact htl_nb i.val.toNat (by omega)
      by_cases hchd : c = sc.hd
      · simp only [hchd, ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false, ok.injEq] at hdo
        subst hdo
        refine ⟨hF, hgw, hF2, fun d k2 c' c2' hd hE2 => ?_⟩
        by_cases hdi : d = i.val.toNat
        · subst hdi
          have hcc' : c' = c := IScalar.eq_of_val_eq (by rw [hE2.1.2.2.1, hcv])
          subst hcc'; rw [hF.hd] at hchd; exact absurd hchd hE2.2.1
        · exact hcov d k2 c' c2' (by omega) hE2
      · simp only [hchd, ite_false] at hdo
        obtain ⟨b8, hb8, hdo⟩ := bind_eq_ok hdo
        have hcu : (IScalar.hcast UScalarTy.Usize c).val = c.val.toNat := i32_hcast_usize_val c hc_rng.1
        have hb8_eq : b8 = s.cinf.val[c.val.toNat]! := by
          have hcl : sc.cinf.val.length = 131072 := by rw [hF.cinf]; exact hcinf
          have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) sc.cinf
              (IScalar.hcast .Usize c) ⦃ r => r = sc.cinf.val[(IScalar.hcast .Usize c).val]'(by omega) ⦄ := by
            step; all_goals simp only [alloc.vec.Vec.length]; omega
          rw [ok_of_spec hs hb8, ← gb _ _ (by omega), hcu, hF.cinf]
        by_cases hfr : (b8 &&& 128#u8) = 0#u8
        · have hne_b : (c != sc.hd) = true := bne_iff_ne.mpr hchd
          simp only [hfr, ite_true, hne_b] at hdo
          have hfr_val : ((s.cinf.val[c.val.toNat]!).val &&& 128) = 0 := by
            rw [← hb8_eq, ← u8_and_128_eq_zero_iff]; exact hfr
          have hc_nb := hfree_nb c hc_rng.1 hc_rng.2 hfr_val
          obtain ⟨hF1, hgw1, hne1, hF21, hkeep1, hfrom⟩ :=
            gw_entry2_from_spec sc i c t0 ⟨hi0, hi_lt⟩ (by rw [hF.cinf]; exact hcinf) hc_nb hF2 hdo
          refine ⟨hF.trans hF1, by rw [hgw1, hgw], hF21, fun d k2 c' c2' hd hE2 => ?_⟩
          by_cases hdi : d = i.val.toNat
          · subst hdi
            have hcc' : c' = c := IScalar.eq_of_val_eq (by rw [hE2.1.2.2.1, hcv])
            subst hcc'
            exact hfrom k2 c2' hE2.2.2.1 hE2.2.2.2.1 hE2.2.2.2.2.1 hE2.2.2.2.2.2.1
              (by rw [hF.tl]; exact hE2.2.2.2.2.2.2.2.2.1)
              (by rw [hF.hd, hF.cinf]; exact hE2.2.2.2.2.2.2.2.2.2)
          · obtain ⟨z, hz, hze⟩ := hcov d k2 c' c2' (by omega) hE2
            exact ⟨z, by omega, (hkeep1 z hz).trans hze⟩
        · simp only [hfr, ite_false, ok.injEq] at hdo; subst hdo
          refine ⟨hF, hgw, hF2, fun d k2 c' c2' hd hE2 => ?_⟩
          by_cases hdi : d = i.val.toNat
          · subst hdi
            exfalso
            have hcc' : c' = c := IScalar.eq_of_val_eq (by rw [hE2.1.2.2.1, hcv])
            subst hcc'
            rcases hE2.1.2.2.2.2.2 with h1 | h2
            · exact hE2.2.1 h1
            · apply hfr; rw [hb8_eq, u8_and_128_eq_zero_iff]; exact h2
          · exact hcov d k2 c' c2' (by omega) hE2
    by_cases ht1_ge : t1 >= 0#i32
    · simp only [ht1_ge, ite_true, lift, bind_ok] at hbr
      have ht1_0 : 0 ≤ t1.val := by clear hgw; scalar_tac
      by_cases hi_t1 : i = t1 ^^^ 1#i32
      · simp only [hi_t1, ite_true, ok.injEq] at hbr; subst hbr
        refine ⟨⟨by omega, by omega, hF, hgw, hF2, fun d k2 c' c2' hd hE2 => ?_⟩, by omega⟩
        by_cases hdi : d = i.val.toNat
        · subst hdi; exfalso; exact hE2.1.2.1 ⟨ht1_0, by rw [← hi_t1]; omega⟩
        · exact hcov d k2 c' c2' (by omega) hE2
      · simp only [hi_t1, ite_false] at hbr
        have hnt1 : ¬ (0 ≤ t1.val ∧ i.val = (t1 ^^^ 1#i32).val) := fun ⟨_, he⟩ =>
          hi_t1 (IScalar.eq_of_val_eq he)
        obtain ⟨r1, r2, r3, r4⟩ := hcheck hnt1 hbr
        exact ⟨⟨by omega, by omega, r1, r2, r3, r4⟩, by omega⟩
    · simp only [ht1_ge, ite_false] at hbr
      have ht1_neg : t1.val < 0 := by clear hgw; scalar_tac
      obtain ⟨r1, r2, r3, r4⟩ := hcheck (fun ⟨h0, _⟩ => by omega) hbr
      exact ⟨⟨by omega, by omega, r1, r2, r3, r4⟩, by omega⟩
  · simp only [hlt, ite_false, ok.injEq] at hbody; subst hbody
    have hi_6 : i.val = 6 := by clear hgw; scalar_tac
    exact ⟨hF, hgw, hF2, fun d k2 c c2 hE2 => hcov d k2 c c2 (by have := hE2.1.1; omega) hE2⟩

theorem pad_lanes_spec :
    ∀ n (s : Srch) (z : Std.Usize) (x0 y0 z0 : Std.I16) {s' : Srch},
      32 - z.val ≤ n → z.val ≤ 32 →
      u2rs.gw3.Search.pad_lanes s z x0 y0 z0 = ok s' →
      GwPrepFrame s s' ∧
      s'.gw = { s.gw with w_fx := s'.gw.w_fx, w_fy := s'.gw.w_fy, w_fz := s'.gw.w_fz } ∧
      (∀ t < z.val,
        (s'.gw.w_fx.val[t / 16]!).val[t % 16]! = (s.gw.w_fx.val[t / 16]!).val[t % 16]! ∧
        (s'.gw.w_fy.val[t / 16]!).val[t % 16]! = (s.gw.w_fy.val[t / 16]!).val[t % 16]! ∧
        (s'.gw.w_fz.val[t / 16]!).val[t % 16]! = (s.gw.w_fz.val[t / 16]!).val[t % 16]!) ∧
      (∀ t, z.val ≤ t → t < 32 →
        (s'.gw.w_fx.val[t / 16]!).val[t % 16]! = x0 ∧
        (s'.gw.w_fy.val[t / 16]!).val[t % 16]! = y0 ∧
        (s'.gw.w_fz.val[t / 16]!).val[t % 16]! = z0) := by
  intro n
  induction n with
  | zero =>
    intro s z x0 y0 z0 s' hn hz hok
    have hz32 : z.val = 32 := by omega
    rw [u2rs.gw3.Search.pad_lanes] at hok
    have hge : ¬ (z < 32#usize) := by scalar_tac
    simp only [hge, ite_false, ok.injEq] at hok; subst hok
    exact ⟨GwPrepFrame.refl s, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h1 h2 => by omega⟩
  | succ n ih =>
    intro s z x0 y0 z0 s' hn hz hok
    rw [u2rs.gw3.Search.pad_lanes] at hok
    by_cases hlt : z < 32#usize
    · simp only [hlt, ite_true] at hok
      have hzlt : z.val < 32 := by scalar_tac
      obtain ⟨i, hi, hok⟩ := bind_eq_ok hok
      simp only [lift, bind_ok] at hok
      obtain ⟨⟨a, fb1⟩, hfb1, hok⟩ := bind_eq_ok hok
      obtain ⟨a1, ha1, hok⟩ := bind_eq_ok hok
      obtain ⟨⟨a2, fb2⟩, hfb2, hok⟩ := bind_eq_ok hok
      obtain ⟨a3, ha3, hok⟩ := bind_eq_ok hok
      obtain ⟨⟨a4, fb3⟩, hfb3, hok⟩ := bind_eq_ok hok
      obtain ⟨a5, ha5, hok⟩ := bind_eq_ok hok
      obtain ⟨i4, hi4, hok⟩ := bind_eq_ok hok
      have hiv : i.val = z.val / 16 := usize_shr_4_eq_ok z i hzlt hi
      have hmod : (z &&& 15#usize).val = z.val % 16 := usize_and_15_val z
      have hi4v : i4.val = z.val + 1 := ok_of_spec (by step : z + 1#usize ⦃ r => r.val = z.val + 1 ⦄) hi4
      have hfb1p : a = s.gw.w_fx.val[i.val]! ∧ fb1 a1 = s.gw.w_fx.set i a1 := by
        have hs : Array.index_mut_usize s.gw.w_fx i ⦃ p => p.1 = s.gw.w_fx.val[i.val]'(by simp; omega) ∧ p.2 a1 = s.gw.w_fx.set i a1 ⦄ := by
          step; all_goals simp; omega
        obtain ⟨h1, h2⟩ := ok_of_spec hs hfb1
        exact ⟨by rw [h1, ← gb _ _ (by simp; omega)], h2⟩
      have hfb2p : a2 = s.gw.w_fy.val[i.val]! ∧ fb2 a3 = s.gw.w_fy.set i a3 := by
        have hs : Array.index_mut_usize s.gw.w_fy i ⦃ p => p.1 = s.gw.w_fy.val[i.val]'(by simp; omega) ∧ p.2 a3 = s.gw.w_fy.set i a3 ⦄ := by
          step; all_goals simp; omega
        obtain ⟨h1, h2⟩ := ok_of_spec hs hfb2
        exact ⟨by rw [h1, ← gb _ _ (by simp; omega)], h2⟩
      have hfb3p : a4 = s.gw.w_fz.val[i.val]! ∧ fb3 a5 = s.gw.w_fz.set i a5 := by
        have hs : Array.index_mut_usize s.gw.w_fz i ⦃ p => p.1 = s.gw.w_fz.val[i.val]'(by simp; omega) ∧ p.2 a5 = s.gw.w_fz.set i a5 ⦄ := by
          step; all_goals simp; omega
        obtain ⟨h1, h2⟩ := ok_of_spec hs hfb3
        exact ⟨by rw [h1, ← gb _ _ (by simp; omega)], h2⟩
      have ha1e : a1 = a.set (z &&& 15#usize) x0 :=
        ok_of_spec (by step; all_goals omega : Array.update a _ _ ⦃ r => r = a.set _ _ ⦄) ha1
      have ha3e : a3 = a2.set (z &&& 15#usize) y0 :=
        ok_of_spec (by step; all_goals omega : Array.update a2 _ _ ⦃ r => r = a2.set _ _ ⦄) ha3
      have ha5e : a5 = a4.set (z &&& 15#usize) z0 :=
        ok_of_spec (by step; all_goals omega : Array.update a4 _ _ ⦃ r => r = a4.set _ _ ⦄) ha5
      let s1 : Srch := { s with gw := { s.gw with w_fx := fb1 a1, w_fy := fb2 a3, w_fz := fb3 a5 } }
      obtain ⟨hF1, hgw1, hkeep1, hpad1⟩ := ih s1 i4 x0 y0 z0 (by omega) (by omega) hok
      have hF0 : GwPrepFrame s s1 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hs1_cell : ∀ t < 32,
          ((s1.gw.w_fx.val[t / 16]!).val[t % 16]! = if t = z.val then x0 else (s.gw.w_fx.val[t / 16]!).val[t % 16]!) ∧
          ((s1.gw.w_fy.val[t / 16]!).val[t % 16]! = if t = z.val then y0 else (s.gw.w_fy.val[t / 16]!).val[t % 16]!) ∧
          ((s1.gw.w_fz.val[t / 16]!).val[t % 16]! = if t = z.val then z0 else (s.gw.w_fz.val[t / 16]!).val[t % 16]!) := by
        intro t ht
        dsimp only [s1]
        rw [hfb1p.2, hfb2p.2, hfb3p.2, Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
          gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), hiv]
        by_cases htz : t = z.val
        · subst htz
          rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, ha1e, ha3e, ha5e,
            Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
            gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega),
            hmod, if_pos rfl, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, rfl⟩
        · rw [if_neg htz]
          by_cases hdiv : t / 16 = z.val / 16
          · have hneq : t % 16 ≠ z.val % 16 := by omega
            rw [if_pos hdiv, if_pos hdiv, if_pos hdiv, ha1e, ha3e, ha5e,
              Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
              gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega),
              hmod, if_neg hneq, if_neg hneq, if_neg hneq, hfb1p.1, hfb2p.1, hfb3p.1, hiv, ← hdiv]
            exact ⟨rfl, rfl, rfl⟩
          · rw [if_neg hdiv, if_neg hdiv, if_neg hdiv]; exact ⟨rfl, rfl, rfl⟩
      refine ⟨hF0.trans hF1, by rw [hgw1], fun t ht => ?_, fun t h1 h2 => ?_⟩
      · obtain ⟨k1, k2, k3⟩ := hkeep1 t (by omega)
        obtain ⟨c1, c2, c3⟩ := hs1_cell t (by omega)
        rw [k1, k2, k3, c1, c2, c3, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact ⟨rfl, rfl, rfl⟩
      · by_cases htz : t = z.val
        · subst htz
          obtain ⟨k1, k2, k3⟩ := hkeep1 z.val (by omega)
          obtain ⟨c1, c2, c3⟩ := hs1_cell z.val hzlt
          rw [k1, k2, k3, c1, c2, c3, if_pos rfl, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, rfl⟩
        · exact hpad1 t (by omega) h2
    · simp only [hlt, ite_false, ok.injEq] at hok; subst hok
      have hz32 : z.val = 32 := by scalar_tac
      exact ⟨GwPrepFrame.refl s, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h1 h2 => by omega⟩

/-- Goal 3 (`gw_entries_spec`): whenever a valid entry-1 cell exists (e.g. `q_{r1-1}` from D1),
`gw_entries` returns `dead = false`, populates `w_ex/y/z[0..w_ne)` (with `1000` padding),
populates `w_f2[0..w_ne2)` and `w_fx/y/z` (with lane-0 padding up to 32) containing every valid
entry-2 cell (e.g. `q_{r1-2}` when `r1 ≥ 2`), and preserves `GwPrepFrame` (and hence `CinfClean`). -/
theorem gw_entries_spec (s : Srch)
    (hlt_spec : LtSpec)
    (hnt : 0 ≤ s.nt.val ∧ s.nt.val ≤ 48)
    (hcinf : s.cinf.val.length = 131072)
    (htl_nb : ∀ k < 6, 0 ≤ s.tl.val - stepDelta k ∧ s.tl.val - stepDelta k < 131072)
    (hfree_nb : ∀ c : Std.I32, 0 ≤ c.val → c.val < 131072 →
      ((s.cinf.val[c.val.toNat]!).val &&& 128) = 0 →
      ∀ k < 6, 0 ≤ c.val - stepDelta k ∧ c.val - stepDelta k < 131072)
    (h_ent1 : ∀ t1 : Std.I32,
      t1.val = (if 2 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val + 1).toNat]!).val else -1) →
      ∃ d c, IsEntry1 s t1 d c)
    {dead : Bool} {s' : Srch}
    (hok : u2rs.gw3.Search.gw_entries s = ok (dead, s')) :
    dead = false ∧
    GwPrepFrame s s' ∧
    1 ≤ s'.gw.w_ne.val ∧ s'.gw.w_ne.val ≤ 6 ∧
    s'.gw.w_ne2.val ≤ 30 ∧
    (∃ t0 t1 : Std.I32,
      t1.val = (if 2 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val + 1).toNat]!).val else -1) ∧
      t0.val = (if 1 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val).toNat]!).val else -1) ∧
      (∀ d c, IsEntry1 s t1 d c → ∃ idx < s'.gw.w_ne.val,
        (s'.gw.w_ex.val[idx]!).val = L42.cx c.val.toNat ∧
        (s'.gw.w_ey.val[idx]!).val = L42.cy c.val.toNat ∧
        (s'.gw.w_ez.val[idx]!).val = L42.cz c.val.toNat) ∧
      (∀ idx, s'.gw.w_ne.val ≤ idx → idx < 16 → (s'.gw.w_ex.val[idx]!).val = 1000 ∧
        (s'.gw.w_ey.val[idx]!).val = 1000 ∧ (s'.gw.w_ez.val[idx]!).val = 1000) ∧
      (∀ i k2 c c2, IsEntry2 s t0 t1 i k2 c c2 →
        ∃ z < s'.gw.w_ne2.val, s'.gw.w_f2.val[z]! = c2 ∧
          ((s'.gw.w_fx.val[z / 16]!).val[z % 16]!).val = L42.cx c2.val.toNat ∧
          ((s'.gw.w_fy.val[z / 16]!).val[z % 16]!).val = L42.cy c2.val.toNat ∧
          ((s'.gw.w_fz.val[z / 16]!).val[z % 16]!).val = L42.cz c2.val.toNat) ∧
      (0 < s'.gw.w_ne2.val → ∀ z, s'.gw.w_ne2.val ≤ z → z < 32 →
        (s'.gw.w_fx.val[z / 16]!).val[z % 16]! = (s'.gw.w_fx.val[0]!).val[0]! ∧
        (s'.gw.w_fy.val[z / 16]!).val[z % 16]! = (s'.gw.w_fy.val[0]!).val[0]! ∧
        (s'.gw.w_fz.val[z / 16]!).val[z % 16]! = (s'.gw.w_fz.val[0]!).val[0]!)) := by
  unfold u2rs.gw3.Search.gw_entries at hok
  obtain ⟨t1, ht1, hok⟩ := bind_eq_ok hok
  have ht1_val : t1.val = (if 2 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val + 1).toNat]!).val else -1) := by
    by_cases hnt2 : s.nt >= 2#i32
    · simp only [hnt2, ite_true] at ht1
      have h2 : 2 ≤ s.nt.val := by scalar_tac
      obtain ⟨i, hi, ht1⟩ := bind_eq_ok ht1
      obtain ⟨i1, hi1, ht1⟩ := bind_eq_ok ht1
      have hiv : i.val = -s.nt.val := ok_of_spec (by step : -. s.nt ⦃ r => r.val = -s.nt.val ⦄) hi
      have hi1v : i1.val = -s.nt.val + 1 := by
        have hs : i + 1#i32 ⦃ r => r.val = i.val + 1 ⦄ := by step
        rw [ok_of_spec hs hi1, hiv]
      have hlt := ok_of_spec (hlt_spec s i1 (by omega) (by omega)) ht1
      rw [if_pos h2, hlt, show (60 + i1.val).toNat = (60 - s.nt.val + 1).toNat by omega]
    · simp only [hnt2, ite_false, ok.injEq] at ht1; subst ht1
      have hlt2 : ¬ (2 ≤ s.nt.val) := by scalar_tac
      rw [if_neg hlt2]; decide
  obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
  obtain ⟨hF1, hgw1, hne1_6, hent1, hpad1⟩ := gw_entry1_spec s t1 hcinf htl_nb hs1
  obtain ⟨d0, c0, hE0⟩ := h_ent1 t1 ht1_val
  obtain ⟨idx0, hidx0, -⟩ := hent1 d0 c0 hE0
  have hne1_pos : 1 ≤ s1.gw.w_ne.val := by omega
  have hne1_nz : ¬ (s1.gw.w_ne = 0#usize) := fun h0 => by
    have : s1.gw.w_ne.val = 0 := by rw [h0]; rfl
    omega
  simp only [hne1_nz, ite_false] at hok
  obtain ⟨t0, ht0, hok⟩ := bind_eq_ok hok
  have ht0_val : t0.val = (if 1 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val).toNat]!).val else -1) := by
    by_cases hnt1 : s1.nt >= 1#i32
    · simp only [hnt1, ite_true] at ht0
      have h1 : 1 ≤ s.nt.val := by rw [← hF1.nt]; scalar_tac
      obtain ⟨i, hi, ht0⟩ := bind_eq_ok ht0
      have hiv : i.val = -s.nt.val := by
        have hs : -. s1.nt ⦃ r => r.val = -s1.nt.val ⦄ := by step; all_goals (rw [hF1.nt]; omega)
        rw [ok_of_spec hs hi, hF1.nt]
      have hlt := ok_of_spec (hlt_spec s1 i (by omega) (by omega)) ht0
      rw [if_pos h1, hlt, hF1.lb, show (60 + i.val).toNat = (60 - s.nt.val).toNat by omega]
    · simp only [hnt1, ite_false, ok.injEq] at ht0; subst ht0
      have hlt1 : ¬ (1 ≤ s.nt.val) := by rw [← hF1.nt]; scalar_tac
      rw [if_neg hlt1]; decide
  obtain ⟨s2, hs2, hok⟩ := bind_eq_ok hok
  let s1' : Srch := { s1 with gw := { s1.gw with w_ne2 := 0#usize } }
  have hF1' : GwPrepFrame s s1' :=
    hF1.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hinv0 : F2Inv s1' := ⟨by decide, fun _ h => by simp [s1'] at h⟩
  obtain ⟨hF2, hgw2, hF2_2, hent2⟩ := gw_entry2_spec s1' t0 t1
    (by rw [hF1'.cinf]; exact hcinf) (by rw [hF1'.tl]; exact htl_nb)
    (by rw [hF1'.cinf]; exact hfree_nb) hinv0 hs2
  have hF12 : GwPrepFrame s s2 := hF1'.trans hF2
  have hne_eq2 : s2.gw.w_ne = s1.gw.w_ne ∧ s2.gw.w_ex = s1.gw.w_ex ∧
      s2.gw.w_ey = s1.gw.w_ey ∧ s2.gw.w_ez = s1.gw.w_ez := by
    rw [hgw2]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hE2_lift : ∀ i k2 c c2, IsEntry2 s t0 t1 i k2 c c2 → IsEntry2 s1' t0 t1 i k2 c c2 := by
    intro i k2 c c2 hE
    unfold IsEntry2 IsEntry1 at hE ⊢
    rw [hF1'.hd, hF1'.tl, hF1'.cinf]; exact hE
  by_cases hne2_pos : s2.gw.w_ne2 > 0#usize
  · simp only [hne2_pos, ite_true] at hok
    have hne2_gt : 0 < s2.gw.w_ne2.val := by clear hgw1 hgw2; scalar_tac
    obtain ⟨a, ha, hok⟩ := bind_eq_ok hok
    obtain ⟨x0, hx0, hok⟩ := bind_eq_ok hok
    obtain ⟨a1, ha1, hok⟩ := bind_eq_ok hok
    obtain ⟨y0, hy0, hok⟩ := bind_eq_ok hok
    obtain ⟨a2, ha2, hok⟩ := bind_eq_ok hok
    obtain ⟨z0, hz0, hok⟩ := bind_eq_ok hok
    obtain ⟨s3, hpad, hok⟩ := bind_eq_ok hok
    simp only [ok.injEq] at hok
    rcases hok with ⟨rfl, rfl⟩
    have hx0e : x0 = (s2.gw.w_fx.val[0]!).val[0]! := by
      have hae : a = s2.gw.w_fx.val[0]! := by
        have hs : Array.index_usize s2.gw.w_fx 0#usize ⦃ r => r = s2.gw.w_fx.val[0]'(by simp) ⦄ := by step
        rw [ok_of_spec hs ha, ← gb _ _ (by simp)]
      have hs : Array.index_usize a 0#usize ⦃ r => r = a.val[0]'(by simp) ⦄ := by step
      rw [ok_of_spec hs hx0, ← gb _ _ (by simp), hae]
    have hy0e : y0 = (s2.gw.w_fy.val[0]!).val[0]! := by
      have hae : a1 = s2.gw.w_fy.val[0]! := by
        have hs : Array.index_usize s2.gw.w_fy 0#usize ⦃ r => r = s2.gw.w_fy.val[0]'(by simp) ⦄ := by step
        rw [ok_of_spec hs ha1, ← gb _ _ (by simp)]
      have hs : Array.index_usize a1 0#usize ⦃ r => r = a1.val[0]'(by simp) ⦄ := by step
      rw [ok_of_spec hs hy0, ← gb _ _ (by simp), hae]
    have hz0e : z0 = (s2.gw.w_fz.val[0]!).val[0]! := by
      have hae : a2 = s2.gw.w_fz.val[0]! := by
        have hs : Array.index_usize s2.gw.w_fz 0#usize ⦃ r => r = s2.gw.w_fz.val[0]'(by simp) ⦄ := by step
        rw [ok_of_spec hs ha2, ← gb _ _ (by simp)]
      have hs : Array.index_usize a2 0#usize ⦃ r => r = a2.val[0]'(by simp) ⦄ := by step
      rw [ok_of_spec hs hz0, ← gb _ _ (by simp), hae]
    obtain ⟨hF3, hgw3, hkeep3, hpad3⟩ := pad_lanes_spec (32 - s2.gw.w_ne2.val) s2 s2.gw.w_ne2 x0 y0 z0
      (le_refl _) (by have := hF2_2.1; omega) hpad
    have hne_eq3 : s3.gw.w_ne = s1.gw.w_ne ∧ s3.gw.w_ex = s1.gw.w_ex ∧
        s3.gw.w_ey = s1.gw.w_ey ∧ s3.gw.w_ez = s1.gw.w_ez ∧
        s3.gw.w_ne2 = s2.gw.w_ne2 ∧ s3.gw.w_f2 = s2.gw.w_f2 := by
      rw [hgw3]; exact ⟨hne_eq2.1, hne_eq2.2.1, hne_eq2.2.2.1, hne_eq2.2.2.2, rfl, rfl⟩
    refine ⟨rfl, hF12.trans hF3, by rw [hne_eq3.1]; exact hne1_pos,
      by rw [hne_eq3.1]; exact hne1_6, by rw [hne_eq3.2.2.2.2.1]; exact hF2_2.1,
      t0, t1, ht1_val, ht0_val, ?_, ?_, ?_, ?_⟩
    · rw [hne_eq3.1, hne_eq3.2.1, hne_eq3.2.2.1, hne_eq3.2.2.2.1]; exact hent1
    · rw [hne_eq3.1, hne_eq3.2.1, hne_eq3.2.2.1, hne_eq3.2.2.2.1]; exact hpad1
    · intro i k2 c c2 hE2
      obtain ⟨z, hz, hzf2⟩ := hent2 i k2 c c2 (hE2_lift i k2 c c2 hE2)
      obtain ⟨_, _, hfx, hfy, hfz⟩ := hF2_2.2 z hz
      obtain ⟨k1, k2', k3⟩ := hkeep3 z hz
      refine ⟨z, by rw [hne_eq3.2.2.2.2.1]; exact hz, by rw [hne_eq3.2.2.2.2.2]; exact hzf2,
        by rw [k1, hfx, hzf2], by rw [k2', hfy, hzf2], by rw [k3, hfz, hzf2]⟩
    · intro _ z hz1 hz2
      rw [hne_eq3.2.2.2.2.1] at hz1
      obtain ⟨p1, p2, p3⟩ := hpad3 z hz1 hz2
      obtain ⟨k01, k02, k03⟩ := hkeep3 0 hne2_gt
      simp only [Nat.zero_div, Nat.zero_mod] at k01 k02 k03
      rw [p1, p2, p3, k01, k02, k03, hx0e, hy0e, hz0e]
      exact ⟨rfl, rfl, rfl⟩
  · simp only [hne2_pos, ite_false, ok.injEq] at hok
    rcases hok with ⟨rfl, rfl⟩
    have hne2_0 : s2.gw.w_ne2.val = 0 := by clear hgw1 hgw2; scalar_tac
    refine ⟨rfl, hF12, by rw [hne_eq2.1]; exact hne1_pos,
      by rw [hne_eq2.1]; exact hne1_6, hF2_2.1,
      t0, t1, ht1_val, ht0_val, ?_, ?_, ?_, fun h => by omega⟩
    · rw [hne_eq2.1, hne_eq2.2.1, hne_eq2.2.2.1, hne_eq2.2.2.2]; exact hent1
    · rw [hne_eq2.1, hne_eq2.2.1, hne_eq2.2.2.1, hne_eq2.2.2.2]; exact hpad1
    · intro i k2 c c2 hE2
      obtain ⟨z, hz, _⟩ := hent2 i k2 c c2 (hE2_lift i k2 c c2 hE2)
      omega

/-! ## 5. Goal 4: `used` mask loop, `CinfTracked` restoration, and `gw_sites` -/

/-- The `used` bitmask built by `gwalk3_body_loop0` is the bitwise OR of `keep[0..kk)`. -/
theorem gwalk3_body_loop0_spec (keep : Array Std.U64 224#usize) (kk : Std.Usize) (hkk : kk.val ≤ 224)
    {used : Std.U64}
    (hok : u2rs.gw3.Search.gwalk3_body_loop0 keep kk 0#u64 0#usize = ok used) :
    ∀ i, used.bv.getLsbD i = true ↔ ∃ j < kk.val, (keep.val[j]!).bv.getLsbD i = true := by
  unfold u2rs.gw3.Search.gwalk3_body_loop0 at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gwalk3_body_loop0.body keep kk p.1 p.2)
    (fun p => kk.val - p.2.val)
    (fun p => p.2.val ≤ kk.val ∧
      ∀ i, p.1.bv.getLsbD i = true ↔ ∃ j < p.2.val, (keep.val[j]!).bv.getLsbD i = true)
    (fun r => ∀ i, r.bv.getLsbD i = true ↔ ∃ j < kk.val, (keep.val[j]!).bv.getLsbD i = true)
    ?_ (0#u64, 0#usize) used ⟨by simp, fun i => by simp⟩ hok
  rintro ⟨u, j⟩ cf ⟨hjle, hinv⟩ hbody
  unfold u2rs.gw3.Search.gwalk3_body_loop0.body at hbody
  by_cases hjlt : j < kk
  · simp only [hjlt, ite_true] at hbody
    have hjlt' : j.val < kk.val := by scalar_tac
    obtain ⟨m, hm, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨j1, hj1, hbody⟩ := bind_eq_ok hbody
    simp only [ok.injEq] at hbody; subst hbody
    have hm_eq : m = keep.val[j.val]! := by
      have hs : Array.index_usize keep j ⦃ r => r = keep.val[j.val]'(by simp; omega) ⦄ := by step
      rw [ok_of_spec hs hm, ← gb _ _ (by simp; omega)]
    have hj1v : j1.val = j.val + 1 := ok_of_spec (by step : j + 1#usize ⦃ r => r.val = j.val + 1 ⦄) hj1
    refine ⟨⟨by omega, fun i => ?_⟩, by omega⟩
    rw [or_bit, Bool.or_eq_true, hinv i, hm_eq]
    constructor
    · rintro (⟨t, ht, htb⟩ | hjb)
      · exact ⟨t, by omega, htb⟩
      · exact ⟨j.val, by omega, hjb⟩
    · rintro ⟨t, ht, htb⟩
      by_cases htj : t = j.val
      · subst htj; exact Or.inr htb
      · exact Or.inl ⟨t, by omega, htb⟩
  · simp only [hjlt, ite_false, ok.injEq] at hbody; subst hbody
    have hjeq : j.val = kk.val := by scalar_tac
    rw [← hjeq]; exact hinv

/-- `CinfTracked cinf0 s`: relative to a clean baseline `cinf0`, every cell `p` where `s.cinf[p]`
differs from `cinf0[p]` has the same bit 7 as `cinf0[p]` AND is recorded in `s.gw.w_cl[0..w_ncl)`. -/
def CinfTracked (cinf0 : alloc.vec.Vec Std.U8) (s : Srch) : Prop :=
  s.cinf.val.length = cinf0.val.length ∧
  s.gw.w_ncl.val ≤ 64 ∧
  (∀ p < cinf0.val.length, ((s.cinf.val[p]!).val &&& 128) = ((cinf0.val[p]!).val &&& 128)) ∧
  (∀ p < cinf0.val.length, s.cinf.val[p]! ≠ cinf0.val[p]! →
    ∃ t < s.gw.w_ncl.val, (s.gw.w_cl.val[t]!).val = (p : Int))

/-- Clearing the low 7 bits (`cinf[c] &= 0x80`) of every cell in `w_cl[0..w_ncl)` restores `cinf`
identically to the clean baseline `cinf0` (and thus restores `CinfClean`). -/
theorem cinf_clear_restores_clean {cinf0 cinf1 : alloc.vec.Vec Std.U8} {s : Srch}
    (hclean0 : ∀ p < cinf0.val.length, ((cinf0.val[p]!).val &&& 127) = 0)
    (htrack : CinfTracked cinf0 s)
    (hlen : cinf1.val.length = s.cinf.val.length)
    (hcleared : ∀ t < s.gw.w_ncl.val,
      let p := (s.gw.w_cl.val[t]!).val.toNat
      p < cinf0.val.length → cinf1.val[p]! = s.cinf.val[p]! &&& 128#u8)
    (hother : ∀ p < cinf0.val.length,
      (∀ t < s.gw.w_ncl.val, (s.gw.w_cl.val[t]!).val ≠ (p : Int)) →
      cinf1.val[p]! = s.cinf.val[p]!) :
    cinf1 = cinf0 := by
  obtain ⟨hslen, _, hbit7, hrec⟩ := htrack
  apply alloc.vec.Vec.ext
  apply list_ext_bang (by omega)
  intro p hp
  have hp0 : p < cinf0.val.length := by omega
  by_cases hhit : ∃ t < s.gw.w_ncl.val, (s.gw.w_cl.val[t]!).val = (p : Int)
  · obtain ⟨t, ht, htp⟩ := hhit
    have hcl := hcleared t ht (by omega)
    rw [show (s.gw.w_cl.val[t]!).val.toNat = p by omega] at hcl
    rw [hcl]
    exact u8_clear_low7_eq (hclean0 p hp0) (hbit7 p hp0)
  · have hall : ∀ t < s.gw.w_ncl.val, (s.gw.w_cl.val[t]!).val ≠ (p : Int) := fun t ht heq =>
      hhit ⟨t, ht, heq⟩
    rw [hother p hp0 hall]
    by_contra hne
    exact hhit (hrec p hp0 hne)

/-- Postcondition interface for `gw_sites_loop0` (whose body lies in `Funs.lean` lines < 5655):
records every active site `i < m` (`used[i] = 1`) into `w_cell`, `w_x/y/z`, `w_st`, `w_cov`,
`map`, updates `cinf[s] |= c`, and appends every modified cell `s` to `w_cl[w_ncl]`. -/
def GwSitesLoop0Spec (s : Srch) (m kk : Std.Usize) (used : Std.U64) : Prop :=
  ∀ {v i a a1 a2 a3 a4 a5 a6 i1 map1},
    u2rs.gw3.Search.gw_sites_loop0 s.c s.allowed s.occ s.cinf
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
      s.gw.keep s.gw.ksz s.scr m kk used (Array.repeat 64#usize 0#usize) 0#usize =
      ok (v, i, a, a1, a2, a3, a4, a5, a6, i1, map1) →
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
      ((v.val[(a3.val[wm]!).val.toNat]!).val &&& 127) = (a5.val[wm]!).val)

/-- Postcondition interface for `gw_sites_loop1` (remapping `keep[j]` through `map1` into `w_ob[j]`). -/
def GwSitesLoop1Spec (w_ob : Array Std.U64 6#usize) (keep : Array Std.U64 224#usize)
    (kk : Std.Usize) (map1 : Array Std.Usize 64#usize) (m wm : Std.Usize) (used : Std.U64) : Prop :=
  ∀ {a7},
    u2rs.gw3.Search.gw_sites_loop1 w_ob keep kk map1 0#usize = ok a7 →
    ∀ j < kk.val, ∀ idx < m.val, (keep.val[j]!).bv.getLsbD idx = true →
      used.bv.getLsbD idx = true → (a7.val[j]!).bv.getLsbD (map1.val[idx]!).val = true

/-- Goal 4 (`gw_sites_spec`): `gw_sites` changes ONLY `cinf` (low 7 bits, tracked in `w_cl`) and
the site-table fields of `gw`, preserves `CinfTracked`, and builds `w_cell`, `w_x/y/z`, `w_cov`,
and `w_ob` consistently with `cell_c` and `keep`. -/
theorem gw_sites_spec (s : Srch) (cinf0 : alloc.vec.Vec Std.U8) (m kk : Std.Usize) (used : Std.U64)
    (htrack0 : CinfTracked cinf0 s)
    (hloop0 : GwSitesLoop0Spec s m kk used)
    (hloop1 : ∀ map1 wm, GwSitesLoop1Spec s.gw.w_ob s.gw.keep kk map1 m wm used)
    {s' : Srch}
    (hok : u2rs.gw3.Search.gw_sites s m kk used = ok s') :
    s'.c = s.c ∧ s'.allowed = s.allowed ∧ s'.occ = s.occ ∧ s'.pb = s.pb ∧ s'.lb = s.lb ∧
    s'.nh = s.nh ∧ s'.nt = s.nt ∧ s'.cnt = s.cnt ∧ s'.fa = s.fa ∧ s'.la = s.la ∧
    s'.obs = s.obs ∧ s'.nobs = s.nobs ∧ s'.pend = s.pend ∧ s'.npend = s.npend ∧
    s'.hd = s.hd ∧ s'.tl = s.tl ∧ s'.cdef = s.cdef ∧ s'.zr4 = s.zr4 ∧ s'.rayidx = s.rayidx ∧
    s'.nlo = s.nlo ∧ s'.nhi = s.nhi ∧ s'.aot_l = s.aot_l ∧
    s'.gw.w_ne = s.gw.w_ne ∧ s'.gw.w_ex = s.gw.w_ex ∧ s'.gw.w_ey = s.gw.w_ey ∧
    s'.gw.w_ez = s.gw.w_ez ∧ s'.gw.w_ne2 = s.gw.w_ne2 ∧ s'.gw.w_fx = s.gw.w_fx ∧
    s'.gw.w_fy = s.gw.w_fy ∧ s'.gw.w_fz = s.gw.w_fz ∧ s'.gw.w_f2 = s.gw.w_f2 ∧
