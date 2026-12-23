import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkTablesPrep

scoped instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Std.Array.repeat 3#usize 0#i32, Std.Array.repeat 3#usize 0#u64, Std.Array.repeat 56#usize 0#i32⟩⟩

/-! ## 1. `= ok` extraction helpers, scalar lemmas, and frame predicates -/

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {r : β}
    (h : (x >>= f) = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  have hm := congrArg Result.match h
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k =>
    have h1 : (vis e k >>= f).match = MatchResult.vis e (fun x => k x >>= f) := by
      simp [bind_vis, Result.match.vis]
    rw [h1, Result.match.ok] at hm; cases hm
  | div =>
    have h1 : (div >>= f).match = MatchResult.div := by
      simp [bind_div, Result.match.div]
    rw [h1, Result.match.ok] at hm; cases hm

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
  unfold u2rs.cfg.DELTA stepDelta
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem cfg_GWKU_val : u2rs.cfg.GWKU.val = 6 := by unfold u2rs.cfg.GWKU; rfl

theorem i32_hcast_usize_val (k : Std.I32) (h0 : 0 ≤ k.val) :
    (IScalar.hcast UScalarTy.Usize k).val = k.val.toNat := by
  have hs : lift (IScalar.hcast UScalarTy.Usize k) ⦃ r => r.val = k.val.toNat ⦄ := by
    step*
    omega
  simpa only [lift, WP.spec_ok] using hs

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
  simpa only [lift, WP.spec_ok] using hs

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
    all_goals first
      | scalar_tac
      | (rcases System.Platform.numBits_eq with hnb | hnb <;> simp [hnb])
      | (try rw [Nat.shiftRight_eq_div_pow]; omega)
  rw [h] at hs
  simpa [WP.spec_ok] using hs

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
  · have heq7 : j = 7 := by simp [UScalarTy.numBits] at hj; omega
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

end U2rs.WalkTablesPrep
