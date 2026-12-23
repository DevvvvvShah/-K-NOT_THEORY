import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkHK
import U2rs.Proofs.WalkLeg

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkTables

scoped instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Std.Array.repeat 3#usize 0#i32, Std.Array.repeat 3#usize 0#u64, Std.Array.repeat 56#usize 0#i32⟩⟩

/-! ## 1. `= ok` primitives, partial loop induction, `packSearch`, and scalar/bit helpers -/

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

/-- Admissibility of partial-correctness predicates `∀ y, r = ok y → Q y` in the flat `Result` CCPO. -/
theorem admissible_result_ok {β : Type} (Q : β → Prop) :
    Lean.Order.admissible (fun r : Result β => ∀ y, r = ok y → Q y) := by
  intro c hc hP y hy
  unfold Result at *
  exact hP _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hc hy) y rfl

/-- Partial-correctness loop invariant rule for `Aeneas.Std.loop` (works for both bounded loops
and wrapping hash-table probe loops such as `w_hc_loop`). -/
theorem loop_ok_inv {α β : Type} (body : α → Result (ControlFlow α β))
    (Inv : α → Prop) (Post : β → Prop)
    (hstep : ∀ x cf, Inv x → body x = ok cf →
      match cf with
      | .cont x' => Inv x'
      | .done y => Post y) :
    ∀ x y, Inv x → loop body x = ok y → Post y := by
  have hmain : ∀ x y, loop body x = ok y → Inv x → Post y := by
    refine Aeneas.Std.loop.fixpoint_induct body
      (fun f => ∀ x y, f x = ok y → Inv x → Post y) ?_ ?_
    · exact Lean.Order.admissible_pi_apply
        (fun x r => ∀ y, r = ok y → Inv x → Post y)
        (fun x => admissible_result_ok (fun y => Inv x → Post y))
    · intro f ih x y hok hI
      obtain ⟨cf, hbody, hrest⟩ := bind_eq_ok hok
      have hs := hstep x cf hI hbody
      cases cf with
      | cont x' => exact ih x' y hrest hs
      | done y' =>
        simp only [ok.injEq] at hrest
        subst hrest
        exact hs
  exact fun x y hI hok => hmain x y hok hI

/-- Axis coordinate selector on packed cell indices (`cx`, `cy`, `cz`). -/
def axCoord : Nat → (Nat → Int)
  | 0 => L42.cx
  | 1 => L42.cy
  | _ => L42.cz

theorem mdist_eq_abs_coords {p q : Nat} (hp : p < 131072) (hq : q < 131072) :
    (L42.mdist p q : Int) =
      |L42.cx p - L42.cx q| + |L42.cy p - L42.cy q| + |L42.cz p - L42.cz q| := by
  rw [L42.SP.mdist_eq]
  unfold L42.absd
  try unfold L42.cx L42.cy L42.cz
  simp only [Int.abs_eq_natAbs]
  split <;> split <;> split <;> omega

theorem ordI16_min_val (a b : Std.I16) :
    (core.cmp.impls.OrdI16.min a b).val = min a.val b.val := by
  unfold core.cmp.impls.OrdI16.min
  try unfold IScalar.min
  split
  · first
    | (have h : a.val ≤ b.val := (by scalar_tac); omega)
    | (have h : b.val ≤ a.val := (by scalar_tac); omega)
  · first
    | (have h : b.val ≤ a.val := (by scalar_tac); omega)
    | (have h : a.val ≤ b.val := (by scalar_tac); omega)

theorem i16_abs_eq_ok {x y : Std.I16} (h : core.num.I16.abs x = ok y) : y.val = |x.val| := by
  by_cases hb : IScalar.inBounds .I16 (x.val.natAbs : Int)
  · obtain ⟨y', hy', hval⟩ := (StdSpecs.i16_abs_spec x).1 hb
    rw [hy', ok.injEq] at h
    subst h
    exact hval
  · rw [(StdSpecs.i16_abs_spec x).2 hb] at h
    simp at h

theorem i32_abs_eq_ok {x y : Std.I32} (h : core.num.I32.abs x = ok y) : y.val = |x.val| := by
  by_cases hb : IScalar.inBounds .I32 (x.val.natAbs : Int)
  · obtain ⟨y', hy', hval⟩ := (StdSpecs.i32_abs_spec x).1 hb
    rw [hy', ok.injEq] at h
    subst h
    exact hval
  · rw [(StdSpecs.i32_abs_spec x).2 hb] at h
    simp at h

theorem i16_cast_i32_val (x : Std.I16) : (IScalar.cast IScalarTy.I32 x).val = x.val := by
  have hb := IScalar.hBounds x
  simp only [IScalarTy.numBits, Nat.reduceSub, Int.reducePow] at hb
  have hs : lift (IScalar.cast IScalarTy.I32 x) ⦃ r => r.val = x.val ⦄ := by
    first
    | (step*; all_goals first | scalar_tac | omega)
    | (simp only [lift, WP.spec_ok]; rw [IScalar.cast_val_eq];
       simp only [IScalarTy.numBits, Int.bmod]; norm_num; split_ifs <;> omega)
  rw [lift] at hs
  simpa [WP.spec_ok] using hs

theorem i32_cast_i16_val (x : Std.I32) (h1 : -32768 ≤ x.val) (h2 : x.val ≤ 32767) :
    (IScalar.cast IScalarTy.I16 x).val = x.val := by
  have hs : lift (IScalar.cast IScalarTy.I16 x) ⦃ r => r.val = x.val ⦄ := by
    first
    | (step*; all_goals first | scalar_tac | omega)
    | (simp only [lift, WP.spec_ok]; rw [IScalar.cast_val_eq];
       simp only [IScalarTy.numBits, Int.bmod]; norm_num; split_ifs <;> omega)
  rw [lift] at hs
  simpa [WP.spec_ok] using hs

theorem u8_cast_usize_val (x : Std.U8) : (UScalar.cast UScalarTy.Usize x).val = x.val := by
  have hs : lift (UScalar.cast UScalarTy.Usize x) ⦃ r => r.val = x.val ⦄ := by
    step*; all_goals omega
  rw [lift] at hs
  simpa [WP.spec_ok] using hs

theorem u16_cast_usize_val (x : Std.U16) : (UScalar.cast UScalarTy.Usize x).val = x.val := by
  have hs : lift (UScalar.cast UScalarTy.Usize x) ⦃ r => r.val = x.val ⦄ := by
    step*; all_goals omega
  rw [lift] at hs
  simpa [WP.spec_ok] using hs

theorem u32_cast_usize_val (x : Std.U32) : (UScalar.cast UScalarTy.Usize x).val = x.val := by
  have hs : lift (UScalar.cast UScalarTy.Usize x) ⦃ r => r.val = x.val ⦄ := by
    step*; all_goals omega
  rw [lift] at hs
  simpa [WP.spec_ok] using hs

theorem u32_cast_u64_val (x : Std.U32) : (UScalar.cast UScalarTy.U64 x).val = x.val := by
  have hs : lift (UScalar.cast UScalarTy.U64 x) ⦃ r => r.val = x.val ⦄ := by
    step*; all_goals omega
  rw [lift] at hs
  simpa [WP.spec_ok] using hs

theorem u64_hcast_i32_val (x : Std.U64) (hx : x.val < 2 ^ 31) :
    (UScalar.hcast IScalarTy.I32 x).val = (x.val : Int) := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits, Int.bmod]
  norm_num
  split_ifs <;> omega

theorem u32_hcast_i32_val (x : Std.U32) (hx : x.val < 2 ^ 31) :
    (UScalar.hcast IScalarTy.I32 x).val = (x.val : Int) := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits, Int.bmod]
  norm_num
  split_ifs <;> omega

theorem i32_hcast_u32_val (x : Std.I32) (h0 : 0 ≤ x.val) :
    (IScalar.hcast UScalarTy.U32 x).val = x.val.toNat := by
  rw [IScalar.hcast_val_eq]
  norm_num [UScalarTy.numBits]
  rw [Int.emod_eq_of_lt h0 (by have := IScalar.hBounds x; simp [IScalarTy.numBits] at this; omega)]

theorem i32_hcast_u64_val (x : Std.I32) (h0 : 0 ≤ x.val) :
    (IScalar.hcast UScalarTy.U64 x).val = x.val.toNat := by
  rw [IScalar.hcast_val_eq]
  norm_num [UScalarTy.numBits]
  rw [Int.emod_eq_of_lt h0 (by have := IScalar.hBounds x; simp [IScalarTy.numBits] at this; omega)]

theorem usize_and_15_val (z : Std.Usize) : (z &&& 15#usize).val = z.val % 16 := by
  have h1 : (z &&& 15#usize).val = z.val &&& (15#usize).val := by
    show (z &&& 15#usize).bv.toNat = z.bv.toNat &&& (15#usize).bv.toNat
    rw [UScalar.bv_and, BitVec.toNat_and]
  have h15 : (15#usize).val = 15 := by scalar_tac
  rw [h1, h15]; simpa using Nat.and_two_pow_sub_one_eq_mod z.val 4

theorem usize_and_63_val (z : Std.Usize) : (z &&& 63#usize).val = z.val % 64 := by
  have h1 : (z &&& 63#usize).val = z.val &&& (63#usize).val := by
    show (z &&& 63#usize).bv.toNat = z.bv.toNat &&& (63#usize).bv.toNat
    rw [UScalar.bv_and, BitVec.toNat_and]
  have h63 : (63#usize).val = 63 := by scalar_tac
  rw [h1, h63]; simpa using Nat.and_two_pow_sub_one_eq_mod z.val 6

theorem u32_and_31_val (x : Std.U32) : (x &&& 31#u32).val = x.val % 32 := by
  have h1 : (x &&& 31#u32).val = x.val &&& (31#u32).val := by
    show (x &&& 31#u32).bv.toNat = x.bv.toNat &&& (31#u32).bv.toNat
    rw [UScalar.bv_and, BitVec.toNat_and]
  have h31 : (31#u32).val = 31 := by scalar_tac
  rw [h1, h31]; simpa using Nat.and_two_pow_sub_one_eq_mod x.val 5

theorem usize_shr_4_eq_ok (z r : Std.Usize) (hz : z.val < 64) (h : z >>> 4#i32 = ok r) :
    r.val = z.val / 16 := by
  have hs : z >>> 4#i32 ⦃ y => y.val = z.val / 16 ⦄ := by
    have hbits : (4#i32).val.toNat < UScalarTy.Usize.numBits := by
      cases System.Platform.numBits_eq with
      | inl h => simp [UScalarTy.numBits, h]
      | inr h => simp [UScalarTy.numBits, h]
    step*
    all_goals first
      | scalar_tac
      | (try rw [Nat.shiftRight_eq_div_pow]; omega)
      | (cases System.Platform.numBits_eq with
         | inl h => rw [h]; scalar_tac
         | inr h => rw [h]; scalar_tac)
  exact ok_of_spec (P := fun y : Std.Usize => y.val = z.val / 16) hs h

theorem u32_shr_eq_ok (x r : Std.U32) (k : Std.I32) (hk : 0 ≤ k.val ∧ k.val < 32)
    (h : x >>> k = ok r) : r.val = x.val / 2 ^ k.val.toNat := by
  have hs : x >>> k ⦃ y => y.val = x.val / 2 ^ k.val.toNat ⦄ := by
    step*; all_goals first | scalar_tac | (try rw [Nat.shiftRight_eq_div_pow]; omega)
  exact ok_of_spec (P := fun y : Std.U32 => y.val = x.val / 2 ^ k.val.toNat) hs h

theorem u64_shr_eq_ok (x r : Std.U64) (k : Std.I32) (hk : 0 ≤ k.val ∧ k.val < 64)
    (h : x >>> k = ok r) : r.val = x.val / 2 ^ k.val.toNat := by
  have hs : x >>> k ⦃ y => y.val = x.val / 2 ^ k.val.toNat ⦄ := by
    step*; all_goals first | scalar_tac | (try rw [Nat.shiftRight_eq_div_pow]; omega)
  exact ok_of_spec (P := fun y : Std.U64 => y.val = x.val / 2 ^ k.val.toNat) hs h

theorem usize_and_not_eq_rest (a b : Std.Usize) (ha : a.val < 1024) :
    (a &&& ~~~ b).val = U2rs.WalkHK.rest a.val b.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [U2rs.WalkHK.testBit_rest]
  have hlt_bits : 64 ≤ UScalarTy.Usize.numBits ∨ UScalarTy.Usize.numBits = 32 := by
    cases System.Platform.numBits_eq with
    | inl h => right; simpa [UScalarTy.numBits] using h
    | inr h => left; simp only [UScalarTy.numBits]; omega
  have hnb : 10 ≤ UScalarTy.Usize.numBits := by omega
  by_cases hk : k < UScalarTy.Usize.numBits
  · show (a &&& ~~~ b).bv.getLsbD k = (a.val.testBit k && !b.val.testBit k)
    rw [UScalar.bv_and, BitVec.getLsbD_and]
    have hnot : (~~~ b).bv.getLsbD k = !b.bv.getLsbD k := by
      have : (~~~ b).bv = ~~~ b.bv := rfl
      have hk' : k < System.Platform.numBits := by simpa [UScalarTy.numBits] using hk
      simp [this, BitVec.getLsbD_not, hk']
    rw [hnot]
    rfl
  · have ha_f : a.val.testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by omega : a.val < 2 ^ 10)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have hl_f : (a &&& ~~~ b).val.testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (a &&& ~~~ b).bv.isLt
        (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [ha_f, hl_f]; rfl

theorem u32_and_not_eq_rest (a b : Std.U32) (ha : a.val < 64) :
    (a &&& ~~~ b).val = U2rs.WalkHK.rest a.val b.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [U2rs.WalkHK.testBit_rest]
  by_cases hk : k < 32
  · show (a &&& ~~~ b).bv.getLsbD k = (a.val.testBit k && !b.val.testBit k)
    rw [UScalar.bv_and, BitVec.getLsbD_and]
    have hnot : (~~~ b).bv.getLsbD k = !b.bv.getLsbD k := by
      have : (~~~ b).bv = ~~~ b.bv := rfl
      rw [this, BitVec.getLsbD_not, decide_eq_true hk, Bool.true_and]
    rw [hnot]; rfl
  · have ha_f : a.val.testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by omega : a.val < 2 ^ 6)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have hnb : UScalarTy.U32.numBits = 32 := rfl
    have hl_f : (a &&& ~~~ b).val.testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (a &&& ~~~ b).bv.isLt
        (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [ha_f, hl_f]; rfl

theorem u32_and_not_eq_rest10 (a b : Std.U32) (ha : a.val < 1024) :
    (a &&& ~~~ b).val = U2rs.WalkHK.rest a.val b.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [U2rs.WalkHK.testBit_rest]
  by_cases hk : k < 32
  · show (a &&& ~~~ b).bv.getLsbD k = (a.val.testBit k && !b.val.testBit k)
    rw [UScalar.bv_and, BitVec.getLsbD_and]
    have hnot : (~~~ b).bv.getLsbD k = !b.bv.getLsbD k := by
      have : (~~~ b).bv = ~~~ b.bv := rfl
      rw [this, BitVec.getLsbD_not, decide_eq_true hk, Bool.true_and]
    rw [hnot]; rfl
  · have ha_f : a.val.testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by omega : a.val < 2 ^ 10)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have hnb : UScalarTy.U32.numBits = 32 := rfl
    have hl_f : (a &&& ~~~ b).val.testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (a &&& ~~~ b).bv.isLt
        (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [ha_f, hl_f]; rfl

/-- Clearing the lowest set bit (`b &&& (b - 1)`) strictly decreases `b.val` and preserves every
set bit strictly above `trailing_zeros b`. -/
theorem u64_clear_lsb (b b1 : Std.U64) (n : Std.U32)
    (hne : b.val ≠ 0) (hb1 : b1.val = b.val - 1)
    (hn_lt : n.val < 64) (hn_bit : b.bv.getLsbD n.val = true)
    (hn_low : ∀ j < n.val, b.bv.getLsbD j = false) :
    (b &&& b1).val < b.val ∧
    ∀ k, n.val < k → (b &&& b1).bv.getLsbD k = b.bv.getLsbD k := by
  have hand_val : (b &&& b1).val = b.val &&& b1.val := by
    show (b &&& b1).bv.toNat = b.bv.toNat &&& b1.bv.toNat
    rw [UScalar.bv_and, BitVec.toNat_and]
  constructor
  · have hle : b.val &&& b1.val ≤ b1.val := Nat.and_le_right
    omega
  · intro k hk
    rw [UScalar.bv_and, BitVec.getLsbD_and]
    have hmod : b.val % 2 ^ n.val = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hj : j < n.val
      · simp [hj]; exact hn_low j hj
      · simp [hj]
    have hdiv_odd : (b.val / 2 ^ n.val) % 2 = 1 := by
      have ht : b.val.testBit n.val = true := hn_bit
      rw [Nat.testBit_eq_decide_div_mod_eq] at ht
      exact of_decide_eq_true ht
    have hpow_pos : 0 < 2 ^ n.val := Nat.two_pow_pos n.val
    have hmod1 : b.val % 2 ^ (n.val + 1) = 2 ^ n.val := by
      have h1 := Nat.div_add_mod b.val (2 ^ n.val)
      have h2 := Nat.div_add_mod (b.val / 2 ^ n.val) 2
      have h3 : 2 ^ (n.val + 1) = 2 ^ n.val * 2 := by rw [Nat.pow_succ]
      rw [h3]
      have hq : b.val = (2 ^ n.val * 2) * (b.val / 2 ^ n.val / 2) + 2 ^ n.val := by
        have e : b.val / 2 ^ n.val = 2 * (b.val / 2 ^ n.val / 2) + 1 := by omega
        rw [e, Nat.mul_add, Nat.mul_one, hmod, Nat.add_zero, ← Nat.mul_assoc] at h1
        exact h1.symm
      have hlt : 2 ^ n.val < 2 ^ n.val * 2 := by omega
      rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hdiv_eq : b1.val / 2 ^ (n.val + 1) = b.val / 2 ^ (n.val + 1) := by
      have h1 := Nat.div_add_mod b.val (2 ^ (n.val + 1))
      have hb1_eq : b1.val = 2 ^ (n.val + 1) * (b.val / 2 ^ (n.val + 1)) + (2 ^ n.val - 1) := by
        omega
      have hlt : 2 ^ n.val - 1 < 2 ^ (n.val + 1) := by
        rw [Nat.pow_succ]; omega
      rw [hb1_eq, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hbit_eq : b1.bv.getLsbD k = b.bv.getLsbD k := by
      show b1.val.testBit k = b.val.testBit k
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hk_split : k = (n.val + 1) + (k - n.val - 1) := by omega
      have hpow_split : 2 ^ k = 2 ^ (n.val + 1) * 2 ^ (k - n.val - 1) := by
        rw [← Nat.pow_add, ← hk_split]
      rw [hpow_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]
    rw [hbit_eq, Bool.and_self]

/-- Pack all 107 fields of `s : Srch` (with `s.gw` expanded) into the tuple returned by
`w_hc_loop` and `wc_prep_loop0/1`. -/
def packSearch (s : Srch) :=
  (s.c, s.allowed, s.occ, s.cinf, s.cobl, s.pb, s.lb, s.nh, s.nt, s.cnt, s.fa, s.la, s.obs, s.nobs,
   s.pend, s.npend, s.ws, s.nwit, s.tour_giveup, s.st, s.red, s.out, s.hd, s.tl, s.tst, s.zr4,
   s.rayidx, s.tk, s.crs, s.cmn, s.cmx, s.cdef, s.nlo, s.nhi, s.badl, s.runm, s.aot_l,
   s.occ_clean, s.dirs, s.pos, s.code, s.split_depth, s.replay_len, s.replay, s.collect_on,
   s.collected, s.gw.gh_ep, s.gw.ghh, s.gw.gct, s.gw.w_m, s.gw.w_k, s.gw.w_r, s.gw.w_tx,
   s.gw.w_ty, s.gw.w_tz, s.gw.w_full, s.gw.w_x, s.gw.w_y, s.gw.w_z, s.gw.w_cell, s.gw.w_st,
   s.gw.w_cov, s.gw.w_ob, s.gw.w_states, s.gw.w_hins, s.gw.w_cins, s.gw.w_hdp, s.gw.w_nv,
   s.gw.w_d, s.gw.w_bv, s.gw.w_br, s.gw.w_brok, s.gw.w_f, s.gw.w_ne, s.gw.w_ex, s.gw.w_ey,
   s.gw.w_ez, s.gw.w_ne2, s.gw.w_fx, s.gw.w_fy, s.gw.w_fz, s.gw.w_f2, s.gw.wc_l, s.gw.wc_h,
   s.gw.wc_bmn, s.gw.wc_bmx, s.gw.wg_ep, s.gw.wg_epc, s.gw.wi_c, s.gw.wi_l, s.gw.wi_dead,
   s.gw.wi_ok, s.gw.cand_row, s.gw.cand_off, s.gw.cand_len, s.gw.cand_t, s.gw.wpc, s.gw.w_fl,
   s.gw.w_dead1, s.gw.w_cl, s.gw.cell_c, s.gw.w_ncl, s.gw.w3_t0, s.gw.w3_t1, s.gw.msk,
   s.gw.keep, s.gw.ksz, s.gw.kc, s.gw.kns, s.gw.kdm, s.scr)

/-- Pack `s` and `row` into the 108-tuple returned by `w_brow_loop`. -/
def packBrow (s : Srch) (row : Array (Array Std.I16 16#usize) 4#usize) :=
  (s.c, s.allowed, s.occ, s.cinf, s.cobl, s.pb, s.lb, s.nh, s.nt, s.cnt, s.fa, s.la, s.obs, s.nobs,
   s.pend, s.npend, s.ws, s.nwit, s.tour_giveup, s.st, s.red, s.out, s.hd, s.tl, s.tst, s.zr4,
   s.rayidx, s.tk, s.crs, s.cmn, s.cmx, s.cdef, s.nlo, s.nhi, s.badl, s.runm, s.aot_l,
   s.occ_clean, s.dirs, s.pos, s.code, s.split_depth, s.replay_len, s.replay, s.collect_on,
   s.collected, s.gw.gh_ep, s.gw.ghh, s.gw.gct, s.gw.w_m, s.gw.w_k, s.gw.w_r, s.gw.w_tx,
   s.gw.w_ty, s.gw.w_tz, s.gw.w_full, s.gw.w_x, s.gw.w_y, s.gw.w_z, s.gw.w_cell, s.gw.w_st,
   s.gw.w_cov, s.gw.w_ob, s.gw.w_states, s.gw.w_hins, s.gw.w_cins, s.gw.w_hdp, s.gw.w_nv,
   s.gw.w_d, s.gw.w_bv, s.gw.w_br, s.gw.w_brok, s.gw.w_f, s.gw.w_ne, s.gw.w_ex, s.gw.w_ey,
   s.gw.w_ez, s.gw.w_ne2, s.gw.w_fx, s.gw.w_fy, s.gw.w_fz, s.gw.w_f2, s.gw.wc_l, s.gw.wc_h,
   s.gw.wc_bmn, s.gw.wc_bmx, s.gw.wg_ep, s.gw.wg_epc, s.gw.wi_c, s.gw.wi_l, s.gw.wi_dead,
   s.gw.wi_ok, s.gw.cand_row, s.gw.cand_off, s.gw.cand_len, s.gw.cand_t, s.gw.wpc, s.gw.w_fl,
   s.gw.w_dead1, s.gw.w_cl, s.gw.cell_c, s.gw.w_ncl, s.gw.w3_t0, s.gw.w3_t1, s.gw.msk,
   s.gw.keep, s.gw.ksz, s.gw.kc, s.gw.kns, s.gw.kdm, s.scr, row)

/-- 6-bit free-neighbor mask extracted from Rust's `w_f[0..5][c][l]`. -/
def wfMask (wf : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize) (c l : Nat) : Nat :=
  (if ((wf.val[0]!).val[c]!).val[l]! = 1#i16 then 1 else 0) |||
  (if ((wf.val[1]!).val[c]!).val[l]! = 1#i16 then 2 else 0) |||
  (if ((wf.val[2]!).val[c]!).val[l]! = 1#i16 then 4 else 0) |||
  (if ((wf.val[3]!).val[c]!).val[l]! = 1#i16 then 8 else 0) |||
  (if ((wf.val[4]!).val[c]!).val[l]! = 1#i16 then 16 else 0) |||
  (if ((wf.val[5]!).val[c]!).val[l]! = 1#i16 then 32 else 0)

theorem wfMask_testBit {wf : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize}
    {c l k : Nat} (hk : k < 6) :
    (wfMask wf c l).testBit k = decide (((wf.val[k]!).val[c]!).val[l]! = 1#i16) := by
  unfold wfMask
  simp only [Nat.testBit_or, L42.SP.testBit_ite]
  rcases L42.SP.six_cases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Nat.testBit_eq_decide_div_mod_eq]

theorem wfMask_testBit_ge6 {wf : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize}
    {c l k : Nat} (hk : 6 ≤ k) : (wfMask wf c l).testBit k = false := by
  unfold wfMask
  simp only [Nat.testBit_or, L42.SP.testBit_ite]
  have hpow : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have h0 : (1 : Nat).testBit k = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide) hpow)
  have h1 : (2 : Nat).testBit k = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide) hpow)
  have h2 : (4 : Nat).testBit k = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide) hpow)
  have h3 : (8 : Nat).testBit k = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide) hpow)
  have h4 : (16 : Nat).testBit k = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide) hpow)
  have h5 : (32 : Nat).testBit k = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide) hpow)
  simp [h0, h1, h2, h3, h4, h5]

theorem tw_testBit_lt6 {v u k : Nat} (hv : v < 131072) (hu : u < 131072) (hk : k < 6) :
    (L42.tw v u).testBit k =
      match k with
      | 0 => decide (L42.cx v < L42.cx u)
      | 1 => decide (L42.cx u < L42.cx v)
      | 2 => decide (L42.cy v < L42.cy u)
      | 3 => decide (L42.cy u < L42.cy v)
      | 4 => decide (L42.cz v < L42.cz u)
      | _ => decide (L42.cz u < L42.cz v) := by
  unfold L42.tw
  simp only [Nat.testBit_or, L42.SP.testBit_ite]
  try unfold L42.cx L42.cy L42.cz
  rcases L42.SP.six_cases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Nat.testBit_eq_decide_div_mod_eq] <;> omega

/-- Bitwise OR of six `{0#i16, 1#i16}` flags in `w_hv_loop0_loop0`: equals `1#i16` whenever
`wfMask &&& L42.tw v u != 0`, and always lies in `{0#i16, 1#i16}`. -/
theorem hv_ok_flag_spec
    (wf : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize) (c l v u : Nat)
    (hv : v < 131072) (hu : u < 131072)
    (hwf : ∀ d < 6, ((wf.val[d]!).val[c]!).val[l]! = 0#i16 ∨ ((wf.val[d]!).val[c]!).val[l]! = 1#i16)
    (dx dy dz : Std.I16)
    (hdx : dx.val = L42.cx v - L42.cx u)
    (hdy : dy.val = L42.cy v - L42.cy u)
    (hdz : dz.val = L42.cz v - L42.cz u) :
    let ok1 : Std.I16 :=
      ((((IScalar.cast_fromBool .I16 (dx < 0#i16) &&& ((wf.val[0]!).val[c]!).val[l]!) |||
         (IScalar.cast_fromBool .I16 (dx > 0#i16) &&& ((wf.val[1]!).val[c]!).val[l]!)) |||
        (IScalar.cast_fromBool .I16 (dy < 0#i16) &&& ((wf.val[2]!).val[c]!).val[l]!)) |||
       (IScalar.cast_fromBool .I16 (dy > 0#i16) &&& ((wf.val[3]!).val[c]!).val[l]!)) |||
      (IScalar.cast_fromBool .I16 (dz < 0#i16) &&& ((wf.val[4]!).val[c]!).val[l]!) |||
      (IScalar.cast_fromBool .I16 (dz > 0#i16) &&& ((wf.val[5]!).val[c]!).val[l]!)
    (ok1 = 0#i16 ∨ ok1 = 1#i16) ∧
    ((wfMask wf c l &&& L42.tw v u != 0) = true → ok1 = 1#i16) := by
  intro ok1
  have hbit_and : ∀ (b : Bool) (w : Std.I16), (w = 0#i16 ∨ w = 1#i16) →
      (IScalar.cast_fromBool .I16 b &&& w) = if (b = true ∧ w = 1#i16) then 1#i16 else 0#i16 := by
    intro b w hw
    cases b <;> rcases hw with rfl | rfl <;> decide
  have hor01 : ∀ x y : Std.I16, (x = 0#i16 ∨ x = 1#i16) → (y = 0#i16 ∨ y = 1#i16) →
      (x ||| y = 0#i16 ∨ x ||| y = 1#i16) ∧ (x = 1#i16 ∨ y = 1#i16 → x ||| y = 1#i16) := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  have ht0 := hbit_and (dx < 0#i16) (((wf.val[0]!).val[c]!).val[l]!) (hwf 0 (by decide))
  have ht1 := hbit_and (dx > 0#i16) (((wf.val[1]!).val[c]!).val[l]!) (hwf 1 (by decide))
  have ht2 := hbit_and (dy < 0#i16) (((wf.val[2]!).val[c]!).val[l]!) (hwf 2 (by decide))
  have ht3 := hbit_and (dy > 0#i16) (((wf.val[3]!).val[c]!).val[l]!) (hwf 3 (by decide))
  have ht4 := hbit_and (dz < 0#i16) (((wf.val[4]!).val[c]!).val[l]!) (hwf 4 (by decide))
  have ht5 := hbit_and (dz > 0#i16) (((wf.val[5]!).val[c]!).val[l]!) (hwf 5 (by decide))
  have hite : ∀ (P : Prop) [Decidable P], (if P then (1#i16 : Std.I16) else 0#i16) = 0#i16 ∨
      (if P then (1#i16 : Std.I16) else 0#i16) = 1#i16 := fun P _ => by split <;> simp
  have h0 := hor01 _ _ (ht0 ▸ hite _) (ht1 ▸ hite _)
  have h1 := hor01 _ _ h0.1 (ht2 ▸ hite _)
  have h2 := hor01 _ _ h1.1 (ht3 ▸ hite _)
  have h3 := hor01 _ _ h2.1 (ht4 ▸ hite _)
  have h4 := hor01 _ _ h3.1 (ht5 ▸ hite _)
  refine ⟨h4.1, fun hne => ?_⟩
  have hnz : wfMask wf c l &&& L42.tw v u ≠ 0 := by simpa using hne
  have hex : ∃ k, (wfMask wf c l &&& L42.tw v u).testBit k = true := by
    refine Classical.byContradiction fun hno => hnz ?_
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.zero_testBit]
    cases hb : (wfMask wf c l &&& L42.tw v u).testBit k
    · rfl
    · exact absurd ⟨k, hb⟩ hno
  obtain ⟨k, hk⟩ := hex
  rw [Nat.testBit_and, Bool.and_eq_true] at hk
  have hk6 : k < 6 := by
    by_contra hge
    rw [wfMask_testBit_ge6 (by omega)] at hk
    cases hk.1
  have hwf_k : ((wf.val[k]!).val[c]!).val[l]! = 1#i16 := by
    rw [wfMask_testBit hk6] at hk
    exact of_decide_eq_true hk.1
  have htw_k := hk.2
  rw [tw_testBit_lt6 hv hu hk6] at htw_k
  rcases L42.SP.six_cases hk6 with rfl | rfl | rfl | rfl | rfl | rfl
  · have hlt : L42.cx v < L42.cx u := of_decide_eq_true htw_k
    have hb : decide (dx < 0#i16) = true := decide_eq_true (show dx.val < (0#i16).val by simp; omega)
    exact h4.2 (Or.inl (h3.2 (Or.inl (h2.2 (Or.inl (h1.2 (Or.inl (h0.2 (Or.inl (by rw [ht0, if_pos ⟨hb, hwf_k⟩]))))))))))
  · have hgt : L42.cx u < L42.cx v := of_decide_eq_true htw_k
    have hb : decide (dx > 0#i16) = true := decide_eq_true (show (0#i16).val < dx.val by simp; omega)
    exact h4.2 (Or.inl (h3.2 (Or.inl (h2.2 (Or.inl (h1.2 (Or.inl (h0.2 (Or.inr (by rw [ht1, if_pos ⟨hb, hwf_k⟩]))))))))))
  · have hlt : L42.cy v < L42.cy u := of_decide_eq_true htw_k
    have hb : decide (dy < 0#i16) = true := decide_eq_true (show dy.val < (0#i16).val by simp; omega)
    exact h4.2 (Or.inl (h3.2 (Or.inl (h2.2 (Or.inl (h1.2 (Or.inr (by rw [ht2, if_pos ⟨hb, hwf_k⟩]))))))))
  · have hgt : L42.cy u < L42.cy v := of_decide_eq_true htw_k
    have hb : decide (dy > 0#i16) = true := decide_eq_true (show (0#i16).val < dy.val by simp; omega)
    exact h4.2 (Or.inl (h3.2 (Or.inl (h2.2 (Or.inr (by rw [ht3, if_pos ⟨hb, hwf_k⟩]))))))
  · have hlt : L42.cz v < L42.cz u := of_decide_eq_true htw_k
    have hb : decide (dz < 0#i16) = true := decide_eq_true (show dz.val < (0#i16).val by simp; omega)
    exact h4.2 (Or.inl (h3.2 (Or.inr (by rw [ht4, if_pos ⟨hb, hwf_k⟩]))))
  · have hgt : L42.cz u < L42.cz v := of_decide_eq_true htw_k
    have hb : decide (dz > 0#i16) = true := decide_eq_true (show (0#i16).val < dz.val by simp; omega)
    exact h4.2 (Or.inr (by rw [ht5, if_pos ⟨hb, hwf_k⟩]))

end U2rs.WalkTables
