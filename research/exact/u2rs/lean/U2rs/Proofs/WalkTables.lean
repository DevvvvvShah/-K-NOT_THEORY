import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkHK
import U2rs.Proofs.WalkLeg

/-! # (D3 part 2) Heuristic tables and admissible lower bounds for `gwalk3`

Under the Surface D partial-correctness convention (`= ok`), this file specifies the heuristic
tables and lower-bound routines of `src/gw3.rs`:
1. `ent_dist_le`: `ent_dist` returns a lower bound on the remaining steps to `tl` whenever either
   the current cell is an entry-1 cell (`w_ex/y/z`) or `w_f2` / `w_fx/y/z` holds an entry-2 cell
   `c2` with `mdist q c2 + 2 ≤ R - a`.
2. `w_prep_bv_spec` and `w_brow_spec`: establish and lazily maintain `BvTableOk` (matching
   `WalkHK.hk_bound` and `L42.SP.legD_le` / `WalkLeg.legHalf_le`).
3. `bv_hk_bound`, `w_hv_le`, `w_h_le`, and `w_hc_le`: prove `w_hv`, `w_h`, and cached `w_hc`
   return sound lower bounds on the remaining steps `R - a` along the gap walk, while `w_hc`
   maintains the epoch cache invariant `HcCacheOk` (entries store `min (w_h r m2) 255`).
4. `wc_prep_spec` and `wc_pass_spec`: specify `wc_l` / `wc_h` (`WcTableOk`) and prove `wc_pass`
   returns `true` along the gap walk under `AotLow` and DMON5.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkTables

/-! ## 1. `= ok` primitives, partial loop induction, `packSearch`, and scalar/bit helpers -/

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

/-- Admissibility of partial-correctness predicates `∀ y, r = ok y → Q y` in the flat `Result` CCPO. -/
theorem admissible_result_ok {β : Type} (Q : β → Prop) :
    Lean.Order.admissible (fun r : Result β => ∀ y, r = ok y → Q y) := by
  intro c hc hP y hy
  have hcsup : Lean.Order.CCPO.csup c hc =
      if h : ∃ x, c x ∧ x ≠ Result.div then Classical.choose h else Result.div := rfl
  rw [hcsup] at hy
  split at hy
  · rename_i hex
    exact hP (Classical.choose hex) (Classical.choose_spec hex).1 y hy
  · cases hy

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
    rw [hy'] at h
    cases h
    exact hval
  · rw [(StdSpecs.i16_abs_spec x).2 hb] at h
    cases h

theorem i32_abs_eq_ok {x y : Std.I32} (h : core.num.I32.abs x = ok y) : y.val = |x.val| := by
  by_cases hb : IScalar.inBounds .I32 (x.val.natAbs : Int)
  · obtain ⟨y', hy', hval⟩ := (StdSpecs.i32_abs_spec x).1 hb
    rw [hy'] at h
    cases h
    exact hval
  · rw [(StdSpecs.i32_abs_spec x).2 hb] at h
    cases h

theorem i16_cast_i32_val (x : Std.I16) : (IScalar.cast IScalarTy.I32 x).val = x.val := by
  have hb := IScalar.hBounds x
  simp only [IScalarTy.numBits, Nat.reduceSub, Int.reducePow] at hb
  have hs : lift (IScalar.cast IScalarTy.I32 x) ⦃ r => r.val = x.val ⦄ := by
    first
    | (step*; all_goals first | scalar_tac | omega)
    | (simp only [lift, WP.spec_ok]; rw [IScalar.cast_val_eq];
       simp only [IScalarTy.numBits, Int.bmod]; norm_num; split_ifs <;> omega)
  exact ok_of_spec hs rfl

theorem i32_cast_i16_val (x : Std.I32) (h1 : -32768 ≤ x.val) (h2 : x.val ≤ 32767) :
    (IScalar.cast IScalarTy.I16 x).val = x.val := by
  have hs : lift (IScalar.cast IScalarTy.I16 x) ⦃ r => r.val = x.val ⦄ := by
    first
    | (step*; all_goals first | scalar_tac | omega)
    | (simp only [lift, WP.spec_ok]; rw [IScalar.cast_val_eq];
       simp only [IScalarTy.numBits, Int.bmod]; norm_num; split_ifs <;> omega)
  exact ok_of_spec hs rfl

theorem u8_cast_usize_val (x : Std.U8) : (UScalar.cast UScalarTy.Usize x).val = x.val := by
  have hs : lift (UScalar.cast UScalarTy.Usize x) ⦃ r => r.val = x.val ⦄ := by
    step*; all_goals omega
  exact ok_of_spec hs rfl

theorem u32_cast_usize_val (x : Std.U32) : (UScalar.cast UScalarTy.Usize x).val = x.val := by
  have hs : lift (UScalar.cast UScalarTy.Usize x) ⦃ r => r.val = x.val ⦄ := by
    step*; all_goals omega
  exact ok_of_spec hs rfl

theorem u32_cast_u64_val (x : Std.U32) : (UScalar.cast UScalarTy.U64 x).val = x.val := by
  have hs : lift (UScalar.cast UScalarTy.U64 x) ⦃ r => r.val = x.val ⦄ := by
    step*; all_goals omega
  exact ok_of_spec hs rfl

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
    step*; all_goals first | scalar_tac | (try rw [Nat.shiftRight_eq_div_pow]; omega)
  exact ok_of_spec hs h

theorem u32_shr_eq_ok (x r : Std.U32) (k : Std.I32) (hk : 0 ≤ k.val ∧ k.val < 32)
    (h : x >>> k = ok r) : r.val = x.val / 2 ^ k.val.toNat := by
  have hs : x >>> k ⦃ y => y.val = x.val / 2 ^ k.val.toNat ⦄ := by
    step*; all_goals first | scalar_tac | (try rw [Nat.shiftRight_eq_div_pow]; omega)
  exact ok_of_spec hs h

theorem u64_shr_eq_ok (x r : Std.U64) (k : Std.I32) (hk : 0 ≤ k.val ∧ k.val < 64)
    (h : x >>> k = ok r) : r.val = x.val / 2 ^ k.val.toNat := by
  have hs : x >>> k ⦃ y => y.val = x.val / 2 ^ k.val.toNat ⦄ := by
    step*; all_goals first | scalar_tac | (try rw [Nat.shiftRight_eq_div_pow]; omega)
  exact ok_of_spec hs h

theorem usize_and_not_eq_rest (a b : Std.Usize) (ha : a.val < 64) :
    (a &&& ~~~ b).val = U2rs.WalkHK.rest a.val b.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [U2rs.WalkHK.testBit_rest]
  have hlt_bits : 64 ≤ UScalarTy.Usize.numBits ∨ UScalarTy.Usize.numBits = 32 := by
    cases System.Platform.numBits_eq with
    | inl h => right; simpa [UScalarTy.numBits] using h
    | inr h => left; simpa [UScalarTy.numBits] using h
  have hnb : 6 ≤ UScalarTy.Usize.numBits := by omega
  by_cases hk : k < UScalarTy.Usize.numBits
  · show (a &&& ~~~ b).bv.getLsbD k = (a.val.testBit k && !b.val.testBit k)
    rw [UScalar.bv_and, BitVec.getLsbD_and]
    have hnot : (~~~ b).bv.getLsbD k = !b.bv.getLsbD k := by
      have : (~~~ b).bv = ~~~ b.bv := rfl
      rw [this, BitVec.getLsbD_not, decide_eq_true hk, Bool.true_and]
    rw [hnot]
    rfl
  · have ha_f : a.val.testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by omega : a.val < 2 ^ 6)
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
      · simp [hj, hn_low j hj]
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
      have hq : b.val = (2 ^ n.val * 2) * (b.val / 2 ^ n.val / 2) + 2 ^ n.val := by omega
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
  (s.c, s.allowed, s.occ, s.cinf, s.pb, s.lb, s.nh, s.nt, s.cnt, s.fa, s.la, s.obs, s.nobs,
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
   s.gw.keep, s.gw.ksz, s.scr)

/-- Pack `s` and `row` into the 108-tuple returned by `w_brow_loop`. -/
def packBrow (s : Srch) (row : Array (Array Std.I16 16#usize) 4#usize) :=
  (s.c, s.allowed, s.occ, s.cinf, s.pb, s.lb, s.nh, s.nt, s.cnt, s.fa, s.la, s.obs, s.nobs,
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
   s.gw.keep, s.gw.ksz, s.scr, row)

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
  rcases L42.SP.six_cases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp +decide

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
    (simp +decide only [Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, decide_eq_decide]; omega)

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
    have hb : (dx < 0#i16) = true := decide_eq_true (by scalar_tac)
    exact h4.2 (Or.inl (h3.2 (Or.inl (h2.2 (Or.inl (h1.2 (Or.inl (h0.2 (Or.inl (by rw [ht0, if_pos ⟨hb, hwf_k⟩]))))))))))
  · have hgt : L42.cx u < L42.cx v := of_decide_eq_true htw_k
    have hb : (dx > 0#i16) = true := decide_eq_true (by scalar_tac)
    exact h4.2 (Or.inl (h3.2 (Or.inl (h2.2 (Or.inl (h1.2 (Or.inl (h0.2 (Or.inr (by rw [ht1, if_pos ⟨hb, hwf_k⟩]))))))))))
  · have hlt : L42.cy v < L42.cy u := of_decide_eq_true htw_k
    have hb : (dy < 0#i16) = true := decide_eq_true (by scalar_tac)
    exact h4.2 (Or.inl (h3.2 (Or.inl (h2.2 (Or.inl (h1.2 (Or.inr (by rw [ht2, if_pos ⟨hb, hwf_k⟩]))))))))
  · have hgt : L42.cy u < L42.cy v := of_decide_eq_true htw_k
    have hb : (dy > 0#i16) = true := decide_eq_true (by scalar_tac)
    exact h4.2 (Or.inl (h3.2 (Or.inl (h2.2 (Or.inr (by rw [ht3, if_pos ⟨hb, hwf_k⟩]))))))
  · have hlt : L42.cz v < L42.cz u := of_decide_eq_true htw_k
    have hb : (dz < 0#i16) = true := decide_eq_true (by scalar_tac)
    exact h4.2 (Or.inl (h3.2 (Or.inr (by rw [ht4, if_pos ⟨hb, hwf_k⟩]))))
  · have hgt : L42.cz u < L42.cz v := of_decide_eq_true htw_k
    have hb : (dz > 0#i16) = true := decide_eq_true (by scalar_tac)
    exact h4.2 (Or.inr (by rw [ht5, if_pos ⟨hb, hwf_k⟩]))

/-! ## 2. `ent_dist`: entry-1 and entry-2 distance lower bound -/

theorem ent_dist_loop0_spec (g : u2rs.gw3.Gw) (xq yq zq : Std.I16) {g' : u2rs.gw3.Gw} {hit : Bool}
    (hok : u2rs.gw3.Search.ent_dist_loop0 g xq yq zq false 0#usize = ok (g', hit)) :
    g' = g ∧ (hit = true ↔ ∃ l < 16, xq = g.w_ex.val[l]! ∧ yq = g.w_ey.val[l]! ∧ zq = g.w_ez.val[l]!) := by
  unfold u2rs.gw3.Search.ent_dist_loop0 at hok
  refine loop_ok_inv
    (fun p => u2rs.gw3.Search.ent_dist_loop0.body g xq yq zq p.1 p.2)
    (fun p => p.2.val ≤ 16 ∧ (p.1 = true ↔ ∃ l < p.2.val, xq = g.w_ex.val[l]! ∧ yq = g.w_ey.val[l]! ∧ zq = g.w_ez.val[l]!))
    (fun r => r.1 = g ∧ (r.2 = true ↔ ∃ l < 16, xq = g.w_ex.val[l]! ∧ yq = g.w_ey.val[l]! ∧ zq = g.w_ez.val[l]!))
    ?_ (false, 0#usize) (g', hit) ⟨by simp, by simp⟩ hok
  rintro ⟨h1, l⟩ cf ⟨hle, hinv⟩ hbody
  unfold u2rs.gw3.Search.ent_dist_loop0.body at hbody
  by_cases hlt : l < 16#usize
  · simp only [hlt, ite_true] at hbody
    have hlt' : l.val < 16 := by scalar_tac
    obtain ⟨ix, hix, hbody⟩ := bind_eq_ok hbody
    obtain ⟨iy, hiy, hbody⟩ := bind_eq_ok hbody
    obtain ⟨iz, hiz, hbody⟩ := bind_eq_ok hbody
    obtain ⟨l1, hl1, hbody⟩ := bind_eq_ok hbody
    simp only [ok.injEq] at hbody; subst hbody
    have hixe : ix = g.w_ex.val[l.val]! := by
      rw [ok_of_spec (by step : Array.index_usize g.w_ex l ⦃ r => r = g.w_ex.val[l.val]'(by simp; omega) ⦄) hix, ← gb _ _ (by simp; omega)]
    have hiye : iy = g.w_ey.val[l.val]! := by
      rw [ok_of_spec (by step : Array.index_usize g.w_ey l ⦃ r => r = g.w_ey.val[l.val]'(by simp; omega) ⦄) hiy, ← gb _ _ (by simp; omega)]
    have hize : iz = g.w_ez.val[l.val]! := by
      rw [ok_of_spec (by step : Array.index_usize g.w_ez l ⦃ r => r = g.w_ez.val[l.val]'(by simp; omega) ⦄) hiz, ← gb _ _ (by simp; omega)]
    have hl1v : l1.val = l.val + 1 := ok_of_spec (by step : l + 1#usize ⦃ r => r.val = l.val + 1 ⦄) hl1
    refine ⟨by omega, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hinv, hixe, hiye, hize]
    constructor
    · rintro (⟨idx, hidx, h⟩ | ⟨⟨hx, hy⟩, hz⟩)
      · exact ⟨idx, by omega, h⟩
      · exact ⟨l.val, by omega, hx, hy, hz⟩
    · rintro ⟨idx, hidx, h⟩
      by_cases hidx_eq : idx = l.val
      · subst hidx_eq; exact Or.inr ⟨⟨h.1, h.2.1⟩, h.2.2⟩
      · exact Or.inl ⟨idx, by omega, h⟩
  · simp only [hlt, ite_false, ok.injEq] at hbody; subst hbody
    have hleq : l.val = 16 := by scalar_tac
    rw [← hleq]; exact ⟨rfl, hinv⟩

theorem ent_dist_loop1_loop0_spec
    (fx fy fz : Array (Array Std.I16 16#usize) 2#usize) (xq yq zq best0 : Std.I16)
    (c : Std.Usize) (hc : c.val < 2) {best1 : Std.I16}
    (hok : u2rs.gw3.Search.ent_dist_loop1_loop0 fx fy fz xq yq zq best0 c 0#usize = ok best1) :
    best1.val ≤ best0.val ∧
    (0 ≤ best0.val → 0 ≤ best1.val) ∧
    ∀ l < 16, best1.val ≤
      |xq.val - ((fx.val[c.val]!).val[l]!).val| +
      |yq.val - ((fy.val[c.val]!).val[l]!).val| +
      |zq.val - ((fz.val[c.val]!).val[l]!).val| := by
  unfold u2rs.gw3.Search.ent_dist_loop1_loop0 at hok
  refine loop_ok_inv
    (fun p => u2rs.gw3.Search.ent_dist_loop1_loop0.body fx fy fz xq yq zq c p.1 p.2)
    (fun p => p.2.val ≤ 16 ∧ p.1.val ≤ best0.val ∧ (0 ≤ best0.val → 0 ≤ p.1.val) ∧
      ∀ l < p.2.val, p.1.val ≤
        |xq.val - ((fx.val[c.val]!).val[l]!).val| +
        |yq.val - ((fy.val[c.val]!).val[l]!).val| +
        |zq.val - ((fz.val[c.val]!).val[l]!).val|)
    (fun r => r.val ≤ best0.val ∧ (0 ≤ best0.val → 0 ≤ r.val) ∧
      ∀ l < 16, r.val ≤
        |xq.val - ((fx.val[c.val]!).val[l]!).val| +
        |yq.val - ((fy.val[c.val]!).val[l]!).val| +
        |zq.val - ((fz.val[c.val]!).val[l]!).val|)
    ?_ (best0, 0#usize) best1 ⟨by simp, le_refl _, fun h => h, fun _ h => by simp at h⟩ hok
  rintro ⟨b, l⟩ cf ⟨hle, hble, hb0, hinv⟩ hbody
  unfold u2rs.gw3.Search.ent_dist_loop1_loop0.body at hbody
  by_cases hlt : l < 16#usize
  · simp only [hlt, ite_true] at hbody
    have hlt' : l.val < 16 := by scalar_tac
    obtain ⟨a3, ha3, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i, hi, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i1, hi1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i2, hi2, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a4, ha4, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i3, hi3, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i4, hi4, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i5, hi5, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i6, hi6, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a5, ha5, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i7, hi7, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i8, hi8, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i9, hi9, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i10, hi10, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨l1, hl1, hbody⟩ := bind_eq_ok hbody
    simp only [ok.injEq] at hbody; subst hbody
    have hie : i = (fx.val[c.val]!).val[l.val]! := by
      have h1 : a3 = fx.val[c.val]! := by
        rw [ok_of_spec (by step : Array.index_usize fx c ⦃ r => r = fx.val[c.val]'(by simp; omega) ⦄) ha3, ← gb _ _ (by simp; omega)]
      rw [ok_of_spec (by step : Array.index_usize a3 l ⦃ r => r = a3.val[l.val]'(by simp; omega) ⦄) hi, ← gb _ _ (by simp; omega), h1]
    have hi3e : i3 = (fy.val[c.val]!).val[l.val]! := by
      have h1 : a4 = fy.val[c.val]! := by
        rw [ok_of_spec (by step : Array.index_usize fy c ⦃ r => r = fy.val[c.val]'(by simp; omega) ⦄) ha4, ← gb _ _ (by simp; omega)]
      rw [ok_of_spec (by step : Array.index_usize a4 l ⦃ r => r = a4.val[l.val]'(by simp; omega) ⦄) hi3, ← gb _ _ (by simp; omega), h1]
    have hi7e : i7 = (fz.val[c.val]!).val[l.val]! := by
      have h1 : a5 = fz.val[c.val]! := by
        rw [ok_of_spec (by step : Array.index_usize fz c ⦃ r => r = fz.val[c.val]'(by simp; omega) ⦄) ha5, ← gb _ _ (by simp; omega)]
      rw [ok_of_spec (by step : Array.index_usize a5 l ⦃ r => r = a5.val[l.val]'(by simp; omega) ⦄) hi7, ← gb _ _ (by simp; omega), h1]
    have i16_sub_ok : ∀ (p q r : Std.I16), p - q = ok r → r.val = p.val - q.val := by
      intro p q r hsub
      by_cases hb : IScalar.inBounds .I16 (p.val - q.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p - q = ok w := hw; rw [this] at hsub; cases hsub; exact hwv
      · have : p - q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hsub; cases hsub
    have i16_add_ok : ∀ (p q r : Std.I16), p + q = ok r → r.val = p.val + q.val := by
      intro p q r hadd
      by_cases hb : IScalar.inBounds .I16 (p.val + q.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p + q = ok w := hw; rw [this] at hadd; cases hadd; exact hwv
      · have : p + q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hadd; cases hadd
    have hi1v := i16_sub_ok _ _ _ hi1
    have hi4v := i16_sub_ok _ _ _ hi4
    have hi8v := i16_sub_ok _ _ _ hi8
    have hi2v := i16_abs_eq_ok hi2
    have hi5v := i16_abs_eq_ok hi5
    have hi9v := i16_abs_eq_ok hi9
    have hi6v := i16_add_ok _ _ _ hi6
    have hi10v := i16_add_ok _ _ _ hi10
    have hl1v : l1.val = l.val + 1 := ok_of_spec (by step : l + 1#usize ⦃ r => r.val = l.val + 1 ⦄) hl1
    have hmin := ordI16_min_val b i10
    have hi10_nonneg : 0 ≤ i10.val := by omega
    refine ⟨by omega, by omega, fun h0 => by have := hb0 h0; omega, fun idx hidx => ?_⟩
    by_cases hidx_eq : idx = l.val
    · subst hidx_eq; rw [← hie, ← hi3e, ← hi7e]; omega
    · have := hinv idx (by omega); omega
  · simp only [hlt, ite_false, ok.injEq] at hbody; subst hbody
    have hleq : l.val = 16 := by scalar_tac
    rw [← hleq]; exact ⟨hble, hb0, hinv⟩

theorem ent_dist_loop1_spec
    (fx fy fz : Array (Array Std.I16 16#usize) 2#usize) (xq yq zq best0 : Std.I16)
    (nc : Std.Usize) (hnc : nc.val ≤ 2) {best1 : Std.I16}
    (hok : u2rs.gw3.Search.ent_dist_loop1 fx fy fz xq yq zq nc best0 0#usize = ok best1) :
    best1.val ≤ best0.val ∧
    (0 ≤ best0.val → 0 ≤ best1.val) ∧
    ∀ c < nc.val, ∀ l < 16, best1.val ≤
      |xq.val - ((fx.val[c]!).val[l]!).val| +
      |yq.val - ((fy.val[c]!).val[l]!).val| +
      |zq.val - ((fz.val[c]!).val[l]!).val| := by
  unfold u2rs.gw3.Search.ent_dist_loop1 at hok
  refine loop_ok_inv
    (fun p => u2rs.gw3.Search.ent_dist_loop1.body fx fy fz xq yq zq nc p.1 p.2)
    (fun p => p.2.val ≤ nc.val ∧ p.1.val ≤ best0.val ∧ (0 ≤ best0.val → 0 ≤ p.1.val) ∧
      ∀ c < p.2.val, ∀ l < 16, p.1.val ≤
        |xq.val - ((fx.val[c]!).val[l]!).val| +
        |yq.val - ((fy.val[c]!).val[l]!).val| +
        |zq.val - ((fz.val[c]!).val[l]!).val|)
    (fun r => r.val ≤ best0.val ∧ (0 ≤ best0.val → 0 ≤ r.val) ∧
      ∀ c < nc.val, ∀ l < 16, r.val ≤
        |xq.val - ((fx.val[c]!).val[l]!).val| +
        |yq.val - ((fy.val[c]!).val[l]!).val| +
        |zq.val - ((fz.val[c]!).val[l]!).val|)
    ?_ (best0, 0#usize) best1 ⟨by simp, le_refl _, fun h => h, fun _ h => by simp at h⟩ hok
  rintro ⟨b, c⟩ cf ⟨hcle, hble, hb0, hinv⟩ hbody
  unfold u2rs.gw3.Search.ent_dist_loop1.body at hbody
  by_cases hlt : c < nc
  · simp only [hlt, ite_true] at hbody
    have hlt' : c.val < nc.val := by scalar_tac
    obtain ⟨b1, hb1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨c1, hc1, hbody⟩ := bind_eq_ok hbody
    simp only [ok.injEq] at hbody; subst hbody
    obtain ⟨hb1_le, hb1_nn, hb1_all⟩ := ent_dist_loop1_loop0_spec fx fy fz xq yq zq b c (by omega) hb1
    have hc1v : c1.val = c.val + 1 := ok_of_spec (by step : c + 1#usize ⦃ r => r.val = c.val + 1 ⦄) hc1
    refine ⟨by omega, by omega, fun h0 => hb1_nn (hb0 h0), fun c' hc' l hl => ?_⟩
    by_cases hceq : c' = c.val
    · subst hceq; exact hb1_all l hl
    · exact le_trans hb1_le (hinv c' (by omega) l hl)
  · simp only [hlt, ite_false, ok.injEq] at hbody; subst hbody
    have hceq : c.val = nc.val := by scalar_tac
    rw [← hceq]; exact ⟨hble, hb0, hinv⟩

/-- `ent_dist` is a sound non-negative lower bound on `R_rem` whenever either `q_cell` is in
`w_ex/y/z[0..16)` (entry-1) or `w_fx/y/z` holds an entry-2 cell `c2` with `mdist q_cell c2 + 2 ≤ R_rem`. -/
theorem ent_dist_le (s : Srch) (x y z : Std.I32) (q_cell R_rem : Nat)
    (hq : q_cell < 131072)
    (hx : x.val = L42.cx q_cell) (hy : y.val = L42.cy q_cell) (hz : z.val = L42.cz q_cell)
    (hwinf : 0 ≤ u2rs.gw3.WINF.val)
    (hR1 : 1 ≤ R_rem)
    (h_ent :
      (∃ l < 16, (s.gw.w_ex.val[l]!).val = L42.cx q_cell ∧
        (s.gw.w_ey.val[l]!).val = L42.cy q_cell ∧ (s.gw.w_ez.val[l]!).val = L42.cz q_cell) ∨
      (0 < s.gw.w_ne2.val ∧ s.gw.w_ne2.val ≤ 32 ∧
        ∃ idx < s.gw.w_ne2.val, ∃ c2 < 131072,
          ((s.gw.w_fx.val[idx / 16]!).val[idx % 16]!).val = L42.cx c2 ∧
          ((s.gw.w_fy.val[idx / 16]!).val[idx % 16]!).val = L42.cy c2 ∧
          ((s.gw.w_fz.val[idx / 16]!).val[idx % 16]!).val = L42.cz c2 ∧
          (L42.mdist q_cell c2 + 2 : Int) ≤ (R_rem : Int)))
    {d : Std.I32} (hok : u2rs.gw3.Search.ent_dist s x y z = ok d) :
    0 ≤ d.val ∧ d.val ≤ (R_rem : Int) := by
  unfold u2rs.gw3.Search.ent_dist at hok
  simp only [lift, bind_ok] at hok
  obtain ⟨⟨g, hit⟩, hloop0, hok⟩ := bind_eq_ok hok
  obtain ⟨hg, hhit⟩ := ent_dist_loop0_spec s.gw (IScalar.cast .I16 x) (IScalar.cast .I16 y)
    (IScalar.cast .I16 z) hloop0
  subst hg
  have hxb : -32768 ≤ x.val ∧ x.val ≤ 32767 := by rw [hx]; try unfold L42.cx; omega
  have hyb : -32768 ≤ y.val ∧ y.val ≤ 32767 := by rw [hy]; try unfold L42.cy; omega
  have hzb : -32768 ≤ z.val ∧ z.val ≤ 32767 := by rw [hz]; try unfold L42.cz; omega
  have hxq := i32_cast_i16_val x hxb.1 hxb.2
  have hyq := i32_cast_i16_val y hyb.1 hyb.2
  have hzq := i32_cast_i16_val z hzb.1 hzb.2
  cases hit with
  | true =>
    simp only [ite_true, ok.injEq] at hok; subst hok
    exact ⟨by decide, by show (1 : Int) ≤ (R_rem : Int); omega⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hok
    have hno1 : ¬ ∃ l < 16, (s.gw.w_ex.val[l]!).val = L42.cx q_cell ∧
        (s.gw.w_ey.val[l]!).val = L42.cy q_cell ∧ (s.gw.w_ez.val[l]!).val = L42.cz q_cell := by
      rintro ⟨l, hl, h1, h2, h3⟩
      have hT : false = true := hhit.mpr ⟨l, hl,
        IScalar.eq_of_val_eq (by rw [hxq, hx, h1]),
        IScalar.eq_of_val_eq (by rw [hyq, hy, h2]),
        IScalar.eq_of_val_eq (by rw [hzq, hz, h3])⟩
      cases hT
    rcases h_ent with h1 | ⟨hne_pos, hne_le, idx, hidx, c2, hc2, hfx, hfy, hfz, hmd⟩
    · exact absurd h1 hno1
    · have hnz : ¬ (s.gw.w_ne2 = 0#usize) := fun h0 => by
        have : s.gw.w_ne2.val = 0 := by rw [h0]; rfl
        omega
      simp only [hnz, ite_false] at hok
      obtain ⟨nc, hnc, hok⟩ := bind_eq_ok hok
      obtain ⟨best, hbest, hok⟩ := bind_eq_ok hok
      simp only [lift, bind_ok] at hok
      have hnc_props : nc.val ≤ 2 ∧ idx / 16 < nc.val := by
        by_cases h16 : s.gw.w_ne2 > 16#usize
        · simp only [h16, ite_true, ok.injEq] at hnc; subst hnc
          exact ⟨by decide, by omega⟩
        · simp only [h16, ite_false, ok.injEq] at hnc; subst hnc
          have hle16 : s.gw.w_ne2.val ≤ 16 := by scalar_tac
          exact ⟨by decide, by omega⟩
      obtain ⟨_, hb_nn, hb_all⟩ := ent_dist_loop1_spec s.gw.w_fx s.gw.w_fy s.gw.w_fz
        (IScalar.cast .I16 x) (IScalar.cast .I16 y) (IScalar.cast .I16 z)
        u2rs.gw3.WINF nc hnc_props.1 hbest
      have hb_le := hb_all (idx / 16) hnc_props.2 (idx % 16) (by omega)
      rw [hxq, hyq, hzq, hx, hy, hz, hfx, hfy, hfz, ← mdist_eq_abs_coords hq hc2] at hb_le
      have hcast := i16_cast_i32_val best
      have hd_val : d.val = (IScalar.cast .I32 best).val + 2 := by
        have hbnd := IScalar.hBounds best
        simp only [IScalarTy.numBits, Nat.reduceSub, Int.reducePow] at hbnd
        have hs : (IScalar.cast .I32 best) + 2#i32 ⦃ r => r.val = (IScalar.cast .I32 best).val + 2 ⦄ := by
          step; all_goals omega
        exact ok_of_spec hs hok
      have hnn := hb_nn hwinf
      omega

/-! ## 3. Goal 1a: `BvTableOk`, `w_prep_bv_spec`, `w_brow_spec`, and `bv_hk_bound` -/

/-- Complete invariant of the Held-Karp tables `w_nv`, `w_x/y/z`, `w_f`, `w_d`, `w_bv`, `w_br`,
`w_brok` established by `w_prep_bv` and preserved lazily by `w_brow`. -/
structure BvTableOk (s : Srch) : Prop where
  hm : s.gw.w_m.val ≤ 64
  hk : s.gw.w_k.val ≤ 6
  hfull : s.gw.w_full.val < 64
  hnv_le : s.gw.w_nv.val ≤ 4
  hnv_cov : s.gw.w_m.val ≤ s.gw.w_nv.val * 16
  hcell_rng : ∀ j < s.gw.w_m.val, 0 ≤ (s.gw.w_cell.val[j]!).val ∧ (s.gw.w_cell.val[j]!).val < 131072
  hcoords : ∀ j < s.gw.w_m.val,
    ((s.gw.w_x.val[j / 16]!).val[j % 16]!).val = L42.cx (s.gw.w_cell.val[j]!).val.toNat ∧
    ((s.gw.w_y.val[j / 16]!).val[j % 16]!).val = L42.cy (s.gw.w_cell.val[j]!).val.toNat ∧
    ((s.gw.w_z.val[j / 16]!).val[j % 16]!).val = L42.cz (s.gw.w_cell.val[j]!).val.toNat
  hwf_bit : ∀ d < 6, ∀ c < 4, ∀ l < 16,
    (((s.gw.w_f.val[d]!).val[c]!).val[l]! = 0#i16 ∨ ((s.gw.w_f.val[d]!).val[c]!).val[l]! = 1#i16)
  hwf_free : ∀ j < s.gw.w_m.val, ∀ d < 6,
    let nb := L42.mv (s.gw.w_cell.val[j]!).val.toNat d
    ((s.cinf.val[nb]!).val &&& 128) = 0 → nb ≠ s.tl.val.toNat →
      (((s.gw.w_f.val[d]!).val[j / 16]!).val[j % 16]!) = 1#i16
  hbv_len : s.gw.w_full.val < s.gw.w_bv.val.length
  hbr_len : s.gw.w_full.val < s.gw.w_br.val.length
  hd_le : ∀ j < s.gw.w_m.val, ∀ l < s.gw.w_m.val,
    j < s.gw.w_d.val.length ∧
    (((s.gw.w_d.val[j]!).val[l / 16]!).val[l % 16]!).val ≤
      (L42.legD (s.gw.w_cell.val[j]!).val.toNat (wfMask s.gw.w_f (j / 16) (j % 16))
                (s.gw.w_cell.val[l]!).val.toNat (wfMask s.gw.w_f (l / 16) (l % 16)) : Int)
  hb0_le : ∀ l < s.gw.w_m.val,
    (((s.gw.w_bv.val[0]!).val[l / 16]!).val[l % 16]!).val ≤ (s.gw.w_st.val[l]!).val
  hbv_nonneg : ∀ mask ≤ s.gw.w_full.val, ∀ l < s.gw.w_m.val,
    0 ≤ (((s.gw.w_bv.val[mask]!).val[l / 16]!).val[l % 16]!).val
  hbv_rec : ∀ mask ≤ s.gw.w_full.val, mask ≠ 0 → ∀ l < s.gw.w_m.val, ∀ j < s.gw.w_m.val,
    let cj := (s.gw.w_cov.val[j]!).val
    mask &&& cj ≠ 0 →
      (((s.gw.w_bv.val[mask]!).val[l / 16]!).val[l % 16]!).val ≤
        (((s.gw.w_d.val[j]!).val[l / 16]!).val[l % 16]!).val +
        (((s.gw.w_bv.val[U2rs.WalkHK.rest mask cj]!).val[j / 16]!).val[j % 16]!).val
  hbrok : ∀ rem ≤ s.gw.w_full.val, s.gw.w_brok.val[rem]! = true →
    ∀ j < s.gw.w_m.val,
      let cj := (s.gw.w_cov.val[j]!).val
      rem &&& cj ≠ 0 →
        ((s.gw.w_br.val[rem]!).val[j / 16]!).val[j % 16]! =
          ((s.gw.w_bv.val[U2rs.WalkHK.rest rem cj]!).val[j / 16]!).val[j % 16]!

/-- Pre-L1295 helper specification bundle for `w_prep_bv` (`prep_pad`, `prep_flags`, `prep_d`,
`prep_b0`, `w_prep_bv_loop0`, `w_prep_bv_loop1`). -/
structure WPrepBvHelpers (s : Srch) (nv mp full : Std.Usize) : Prop where
  pad : ∀ {s1}, u2rs.gw3.Search.prep_pad { s with gw := { s.gw with w_nv := nv } } s.gw.w_m mp = ok s1 →
    s1 = { s with gw := { s.gw with w_nv := nv, w_x := s1.gw.w_x, w_y := s1.gw.w_y, w_z := s1.gw.w_z } } ∧
    (∀ j < s.gw.w_m.val,
      (s1.gw.w_x.val[j / 16]!).val[j % 16]! = (s.gw.w_x.val[j / 16]!).val[j % 16]! ∧
      (s1.gw.w_y.val[j / 16]!).val[j % 16]! = (s.gw.w_y.val[j / 16]!).val[j % 16]! ∧
      (s1.gw.w_z.val[j / 16]!).val[j % 16]! = (s.gw.w_z.val[j / 16]!).val[j % 16]!)
  flags : ∀ {s1 s2}, u2rs.gw3.Search.prep_flags s1 s.gw.w_m = ok s2 →
    s2 = { s1 with gw := { s1.gw with w_f := s2.gw.w_f } } ∧
    (∀ d < 6, ∀ c < 4, ∀ l < 16,
      (((s2.gw.w_f.val[d]!).val[c]!).val[l]! = 0#i16 ∨ ((s2.gw.w_f.val[d]!).val[c]!).val[l]! = 1#i16)) ∧
    (∀ j < s.gw.w_m.val, ∀ d < 6,
      let nb := L42.mv (s1.gw.w_cell.val[j]!).val.toNat d
      ((s1.cinf.val[nb]!).val &&& 128) = 0 → nb ≠ s1.tl.val.toNat →
        (((s2.gw.w_f.val[d]!).val[j / 16]!).val[j % 16]!) = 1#i16)
  prepD : ∀ {s2 s3}, u2rs.gw3.Search.prep_d s2 s.gw.w_m nv = ok s3 →
    s3 = { s2 with gw := { s2.gw with w_d := s3.gw.w_d } } ∧
    (∀ j < s.gw.w_m.val, ∀ l < s.gw.w_m.val,
      j < s3.gw.w_d.val.length ∧
      (((s3.gw.w_d.val[j]!).val[l / 16]!).val[l % 16]!).val ≤
        (L42.legD (s2.gw.w_cell.val[j]!).val.toNat (wfMask s2.gw.w_f (j / 16) (j % 16))
                  (s2.gw.w_cell.val[l]!).val.toNat (wfMask s2.gw.w_f (l / 16) (l % 16)) : Int))
  prepB0 : ∀ {s3 s4}, u2rs.gw3.Search.prep_b0 s3 s.gw.w_m = ok s4 →
    s4 = { s3 with gw := { s3.gw with w_bv := s4.gw.w_bv } } ∧
    s4.gw.w_bv.val.length = s3.gw.w_bv.val.length ∧
    (∀ l < s.gw.w_m.val,
      0 ≤ (((s4.gw.w_bv.val[0]!).val[l / 16]!).val[l % 16]!).val ∧
      (((s4.gw.w_bv.val[0]!).val[l / 16]!).val[l % 16]!).val ≤ (s3.gw.w_st.val[l]!).val)
  loop0 : ∀ {s4 s5}, u2rs.gw3.Search.w_prep_bv_loop0 s4 s.gw.w_m full nv 1#usize = ok s5 →
    s5 = { s4 with gw := { s4.gw with w_bv := s5.gw.w_bv } } ∧
    s5.gw.w_bv.val.length = s4.gw.w_bv.val.length ∧
    (∀ l < s.gw.w_m.val, s5.gw.w_bv.val[0]! = s4.gw.w_bv.val[0]!) ∧
    (∀ mask ≤ full.val, ∀ l < s.gw.w_m.val,
      0 ≤ (((s5.gw.w_bv.val[mask]!).val[l / 16]!).val[l % 16]!).val) ∧
    (∀ mask ≤ full.val, mask ≠ 0 → ∀ l < s.gw.w_m.val, ∀ j < s.gw.w_m.val,
      let cj := (s4.gw.w_cov.val[j]!).val
      mask &&& cj ≠ 0 →
        (((s5.gw.w_bv.val[mask]!).val[l / 16]!).val[l % 16]!).val ≤
          (((s4.gw.w_d.val[j]!).val[l / 16]!).val[l % 16]!).val +
          (((s5.gw.w_bv.val[U2rs.WalkHK.rest mask cj]!).val[j / 16]!).val[j % 16]!).val)
  loop1 : ∀ {s5 s6}, u2rs.gw3.Search.w_prep_bv_loop1 s5 full 1#usize = ok s6 →
    s6 = { s5 with gw := { s5.gw with w_brok := s6.gw.w_brok } } ∧
    (∀ rem, 1 ≤ rem → rem ≤ full.val → s6.gw.w_brok.val[rem]! = false)

/-- Goal 1a (`w_prep_bv_spec`): `w_prep_bv` sets `w_nv`, builds `w_f`, `w_d`, `w_bv`, clears
`w_brok[1..full]`, establishes `BvTableOk`, and leaves all other fields untouched. -/
theorem w_prep_bv_spec (s : Srch)
    (hm : s.gw.w_m.val ≤ 64) (hk : s.gw.w_k.val ≤ 6) (hfull : s.gw.w_full.val < 64)
    (hbrok0 : s.gw.w_brok.val[0]! = false)
    (hbv_len : s.gw.w_full.val < s.gw.w_bv.val.length)
    (hbr_len : s.gw.w_full.val < s.gw.w_br.val.length)
    (hcell_rng : ∀ j < s.gw.w_m.val, 0 ≤ (s.gw.w_cell.val[j]!).val ∧ (s.gw.w_cell.val[j]!).val < 131072)
    (hcoords : ∀ j < s.gw.w_m.val,
      ((s.gw.w_x.val[j / 16]!).val[j % 16]!).val = L42.cx (s.gw.w_cell.val[j]!).val.toNat ∧
      ((s.gw.w_y.val[j / 16]!).val[j % 16]!).val = L42.cy (s.gw.w_cell.val[j]!).val.toNat ∧
      ((s.gw.w_z.val[j / 16]!).val[j % 16]!).val = L42.cz (s.gw.w_cell.val[j]!).val.toNat)
    (hH : ∀ nv mp full, WPrepBvHelpers s nv mp full)
    {s' : Srch} (hok : u2rs.gw3.Search.w_prep_bv s = ok s') :
    s' = { s with gw := { s.gw with w_nv := s'.gw.w_nv, w_x := s'.gw.w_x, w_y := s'.gw.w_y,
             w_z := s'.gw.w_z, w_f := s'.gw.w_f, w_d := s'.gw.w_d, w_bv := s'.gw.w_bv,
             w_brok := s'.gw.w_brok } } ∧
    BvTableOk s' := by
  unfold u2rs.gw3.Search.w_prep_bv at hok
  simp only [lift, bind_ok] at hok
  obtain ⟨i, hi, hok⟩ := bind_eq_ok hok
  obtain ⟨nv0, hnv0, hok⟩ := bind_eq_ok hok
  obtain ⟨nv, hnv, hok⟩ := bind_eq_ok hok
  obtain ⟨mp, hmp, hok⟩ := bind_eq_ok hok
  obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
  obtain ⟨s2, hs2, hok⟩ := bind_eq_ok hok
  obtain ⟨s3, hs3, hok⟩ := bind_eq_ok hok
  obtain ⟨s4, hs4, hok⟩ := bind_eq_ok hok
  obtain ⟨s5, hs5, hok⟩ := bind_eq_ok hok
  have hfull_v : (UScalar.cast UScalarTy.Usize s.gw.w_full).val = s.gw.w_full.val :=
    u32_cast_usize_val s.gw.w_full
  have hiv : i.val = s.gw.w_m.val + 15 := ok_of_spec (by step : s.gw.w_m + 15#usize ⦃ r => r.val = s.gw.w_m.val + 15 ⦄) hi
  have hnv0v : nv0.val = (s.gw.w_m.val + 15) / 16 := by
    have hs : i >>> 4#i32 ⦃ r => r.val = i.val / 16 ⦄ := by
      step*; all_goals first | scalar_tac | (try rw [Nat.shiftRight_eq_div_pow]; omega)
    rw [ok_of_spec hs hnv0, hiv]
  have hnv_bounds : nv.val ≤ 4 ∧ s.gw.w_m.val ≤ nv.val * 16 := by
    by_cases hgt : nv0 > 4#usize
    · simp only [hgt, ite_true, ok.injEq] at hnv; subst hnv; exact ⟨by decide, by omega⟩
    · simp only [hgt, ite_false, ok.injEq] at hnv; subst hnv
      have hle4 : nv0.val ≤ 4 := by scalar_tac
      exact ⟨hle4, by omega⟩
  have hhelp := hH nv mp (UScalar.cast .Usize s.gw.w_full)
  obtain ⟨hs1e, hkeep_xyz⟩ := hhelp.pad hs1
  obtain ⟨hs2e, hwf_b, hwf_f⟩ := hhelp.flags hs2
  obtain ⟨hs3e, hd_le⟩ := hhelp.prepD hs3
  obtain ⟨hs4e, hbv4_len, hb0⟩ := hhelp.prepB0 hs4
  obtain ⟨hs5e, hbv5_len, hbv0_eq, hbv_nn, hbv_rec⟩ := hhelp.loop0 hs5
  obtain ⟨hs'e, hbrok_f⟩ := hhelp.loop1 hok
  have hs'eq : s' = { s with gw := { s.gw with w_nv := nv, w_x := s1.gw.w_x, w_y := s1.gw.w_y,
      w_z := s1.gw.w_z, w_f := s2.gw.w_f, w_d := s3.gw.w_d, w_bv := s5.gw.w_bv,
      w_brok := s'.gw.w_brok } } := by
    rw [hs'e, hs5e, hs4e, hs3e, hs2e, hs1e]
  refine ⟨by rw [hs'eq], ?_⟩
  refine
    { hm := by rw [hs'eq]; exact hm
      hk := by rw [hs'eq]; exact hk
      hfull := by rw [hs'eq]; exact hfull
      hnv_le := by rw [hs'eq]; exact hnv_bounds.1
      hnv_cov := by rw [hs'eq]; exact hnv_bounds.2
      hcell_rng := by rw [hs'eq]; exact hcell_rng
      hcoords := fun j hj => by
        rw [hs'eq] at hj ⊢; dsimp only at hj ⊢
        obtain ⟨k1, k2, k3⟩ := hkeep_xyz j hj
        rw [k1, k2, k3]; exact hcoords j hj
      hwf_bit := by rw [hs'eq]; exact hwf_b
      hwf_free := fun j hj d hd => by
        rw [hs'eq] at hj ⊢; dsimp only at hj ⊢
        have := hwf_f j hj d hd
        rw [hs1e] at this; exact this
      hbv_len := by rw [hs'eq]; dsimp only; rw [hbv5_len, hbv4_len, hs3e, hs2e, hs1e]; exact hbv_len
      hbr_len := by rw [hs'eq]; exact hbr_len
      hd_le := fun j hj l hl => by
        rw [hs'eq] at hj hl ⊢; dsimp only at hj hl ⊢
        have := hd_le j hj l hl
        rw [hs2e, hs1e] at this; exact this
      hb0_le := fun l hl => by
        rw [hs'eq] at hl ⊢; dsimp only at hl ⊢
        rw [hbv0_eq l hl]
        have := (hb0 l hl).2
        rw [hs3e, hs2e, hs1e] at this; exact this
      hbv_nonneg := fun mask hmask l hl => by
        rw [hs'eq] at hmask hl ⊢; dsimp only at hmask hl ⊢
        exact hbv_nn mask (by rw [hfull_v]; exact hmask) l hl
      hbv_rec := fun mask hmask hne l hl j hj hcov => by
        rw [hs'eq] at hmask hl hj hcov ⊢; dsimp only at hmask hl hj hcov ⊢
        have := hbv_rec mask (by rw [hfull_v]; exact hmask) hne l hl j hj
          (by rw [hs4e, hs3e, hs2e, hs1e]; exact hcov)
        rw [hs4e, hs3e, hs2e, hs1e] at this
        exact this
      hbrok := fun rem hrem htr => by
        rw [hs'eq] at hrem ⊢; dsimp only at hrem ⊢
        by_cases hr0 : rem = 0
        · subst hr0
          -- For `rem = 0`, `rem &&& cj ≠ 0` is impossible
          intro j _ hc; simp at hc
        · have hf := hbrok_f rem (by omega) (by rw [hfull_v]; exact hrem)
          rw [hf] at htr; cases htr }

/-- Lazy row builder `w_brow` fills `w_br[rem]` for all sites `j < w_m` covering part of `rem`,
sets `w_brok[rem] = true`, and preserves `BvTableOk`. -/
theorem w_brow_spec (s : Srch) (rem : Std.Usize) (hBv : BvTableOk s) (hrem : rem.val ≤ s.gw.w_full.val)
    {s' : Srch} (hok : u2rs.gw3.Search.w_brow s rem = ok s') :
    s' = { s with gw := { s.gw with w_br := s'.gw.w_br, w_brok := s'.gw.w_brok } } ∧
    s'.gw.w_brok.val[rem.val]! = true ∧
    BvTableOk s' := by
  unfold u2rs.gw3.Search.w_brow at hok
  obtain ⟨res, hloop, hok⟩ := bind_eq_ok hok
  have hrow : ∃ row1, res = packBrow s row1 ∧
      ∀ j < s.gw.w_m.val,
        let cj := (s.gw.w_cov.val[j]!).val
        rem.val &&& cj ≠ 0 →
          (row1.val[j / 16]!).val[j % 16]! =
            ((s.gw.w_bv.val[U2rs.WalkHK.rest rem.val cj]!).val[j / 16]!).val[j % 16]! := by
    unfold u2rs.gw3.Search.w_brow_loop at hloop
    refine loop_ok_inv
      (fun p => u2rs.gw3.Search.w_brow_loop.body s rem p.1 p.2)
      (fun p => p.2.val ≤ s.gw.w_m.val ∧
        ∀ j < p.2.val,
          let cj := (s.gw.w_cov.val[j]!).val
          rem.val &&& cj ≠ 0 →
            (p.1.val[j / 16]!).val[j % 16]! =
              ((s.gw.w_bv.val[U2rs.WalkHK.rest rem.val cj]!).val[j / 16]!).val[j % 16]!)
      (fun r => ∃ row1, r = packBrow s row1 ∧
        ∀ j < s.gw.w_m.val,
          let cj := (s.gw.w_cov.val[j]!).val
          rem.val &&& cj ≠ 0 →
            (row1.val[j / 16]!).val[j % 16]! =
              ((s.gw.w_bv.val[U2rs.WalkHK.rest rem.val cj]!).val[j / 16]!).val[j % 16]!)
      ?_ (Array.repeat 4#usize (Array.repeat 16#usize u2rs.gw3.WINF), 0#usize) res
      ⟨by simp, fun _ h => by simp at h⟩ hloop
    rintro ⟨row, j⟩ cf ⟨hjle, hinv⟩ hbody
    unfold u2rs.gw3.Search.w_brow_loop.body at hbody
    by_cases hjlt : j < s.gw.w_m
    · simp only [hjlt, ite_true] at hbody
      have hjlt' : j.val < s.gw.w_m.val := by scalar_tac
      have hm64 := hBv.hm
      obtain ⟨cov_j, hcov_j, hbody⟩ := bind_eq_ok hbody
      simp only [lift, bind_ok] at hbody
      obtain ⟨row1, hbr, hbody⟩ := bind_eq_ok hbody
      obtain ⟨j1, hj1, hbody⟩ := bind_eq_ok hbody
      simp only [ok.injEq] at hbody; subst hbody
      have hcov_eq : cov_j = s.gw.w_cov.val[j.val]! := by
        rw [ok_of_spec (by step : Array.index_usize s.gw.w_cov j ⦃ r => r = s.gw.w_cov.val[j.val]'(by simp; omega) ⦄) hcov_j, ← gb _ _ (by simp; omega)]
      have hcjv : (UScalar.cast UScalarTy.Usize cov_j).val = (s.gw.w_cov.val[j.val]!).val := by
        rw [u8_cast_usize_val, hcov_eq]
      have hj1v : j1.val = j.val + 1 := ok_of_spec (by step : j + 1#usize ⦃ r => r.val = j.val + 1 ⦄) hj1
      have hand_val : (UScalar.cast UScalarTy.Usize cov_j &&& rem).val =
          (s.gw.w_cov.val[j.val]!).val &&& rem.val := by
        show (UScalar.cast UScalarTy.Usize cov_j &&& rem).bv.toNat = _
        rw [UScalar.bv_and, BitVec.toNat_and]; exact congrArg (· &&& rem.val) hcjv
      by_cases hhit : (UScalar.cast UScalarTy.Usize cov_j &&& rem) != 0#usize
      · simp only [hhit, ite_true, lift, bind_ok] at hbr
        have hrest_v : (rem &&& ~~~ UScalar.cast UScalarTy.Usize cov_j).val =
            U2rs.WalkHK.rest rem.val (s.gw.w_cov.val[j.val]!).val := by
          rw [usize_and_not_eq_rest rem _ (by have := hBv.hfull; omega), hcjv]
        have hrest_le : U2rs.WalkHK.rest rem.val (s.gw.w_cov.val[j.val]!).val ≤ s.gw.w_full.val :=
          le_trans (U2rs.WalkHK.rest_le _ _) hrem
        obtain ⟨a_bv, ha_bv, hbr⟩ := bind_eq_ok hbr
        obtain ⟨i4, hi4, hbr⟩ := bind_eq_ok hbr
        simp only [lift, bind_ok] at hbr
        obtain ⟨a1, ha1, hbr⟩ := bind_eq_ok hbr
        obtain ⟨i6, hi6, hbr⟩ := bind_eq_ok hbr
        obtain ⟨⟨a2, fb⟩, hfb, hbr⟩ := bind_eq_ok hbr
        obtain ⟨a3, ha3, hbr⟩ := bind_eq_ok hbr
        simp only [ok.injEq] at hbr; subst hbr
        have hi4v : i4.val = j.val / 16 := usize_shr_4_eq_ok j i4 (by omega) hi4
        have hmod : (j &&& 15#usize).val = j.val % 16 := usize_and_15_val j
        have ha_bve : a_bv = s.gw.w_bv.val[U2rs.WalkHK.rest rem.val (s.gw.w_cov.val[j.val]!).val]! := by
          have hlt_bv : (rem &&& ~~~ UScalar.cast UScalarTy.Usize cov_j).val < s.gw.w_bv.val.length := by
            have := hBv.hbv_len; omega
          have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array Std.I16 16#usize) 4#usize))
              s.gw.w_bv (rem &&& ~~~ UScalar.cast UScalarTy.Usize cov_j)
              ⦃ r => r = s.gw.w_bv.val[(rem &&& ~~~ UScalar.cast UScalarTy.Usize cov_j).val]'hlt_bv ⦄ := by
            step; all_goals simp only [alloc.vec.Vec.length]; omega
          rw [ok_of_spec hs ha_bv, ← gb _ _ hlt_bv, hrest_v]
        have hi6e : i6 = ((s.gw.w_bv.val[U2rs.WalkHK.rest rem.val (s.gw.w_cov.val[j.val]!).val]!).val[j.val / 16]!).val[j.val % 16]! := by
          have ha1e : a1 = a_bv.val[j.val / 16]! := by
            rw [ok_of_spec (by step; all_goals omega : Array.index_usize a_bv i4 ⦃ r => r = a_bv.val[i4.val]'(by simp; omega) ⦄) ha1,
              ← gb _ _ (by simp; omega), hi4v]
          rw [ok_of_spec (by step; all_goals omega : Array.index_usize a1 (j &&& 15#usize) ⦃ r => r = a1.val[(j &&& 15#usize).val]'(by simp; omega) ⦄) hi6,
            ← gb _ _ (by simp; omega), hmod, ha1e, ha_bve]
        have hfbp : a2 = row.val[i4.val]! ∧ fb a3 = row.set i4 a3 := by
          have hs : Array.index_mut_usize row i4 ⦃ p => p.1 = row.val[i4.val]'(by simp; omega) ∧ p.2 a3 = row.set i4 a3 ⦄ := by
            step; all_goals simp; omega
          obtain ⟨h1, h2⟩ := ok_of_spec hs hfb
          exact ⟨by rw [h1, ← gb _ _ (by simp; omega)], h2⟩
        have ha3e : a3 = a2.set (j &&& 15#usize) i6 :=
          ok_of_spec (by step; all_goals omega : Array.update a2 (j &&& 15#usize) i6 ⦃ r => r = a2.set _ _ ⦄) ha3
        refine ⟨by omega, fun idx hidx hc => ?_⟩
        rw [hfbp.2, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), hi4v]
        by_cases hidx_eq : idx = j.val
        · subst hidx_eq
          rw [if_pos rfl, ha3e, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), hmod, if_pos rfl, hi6e]
        · by_cases hdiv : idx / 16 = j.val / 16
          · have hneq : idx % 16 ≠ j.val % 16 := by omega
            rw [if_pos hdiv, ha3e, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), hmod,
              if_neg hneq, hfbp.1, hi4v, ← hdiv]
            exact hinv idx (by omega) hc
          · rw [if_neg hdiv]
            exact hinv idx (by omega) hc
      · simp only [hhit, ite_false, ok.injEq] at hbr; subst hbr
        have hzero : (s.gw.w_cov.val[j.val]!).val &&& rem.val = 0 := by
          have h0 : (UScalar.cast UScalarTy.Usize cov_j &&& rem) = 0#usize := by
            by_contra hc; exact hhit (bne_iff_ne.mpr hc)
          rw [← hand_val, h0]; rfl
        refine ⟨by omega, fun idx hidx hc => ?_⟩
        by_cases hidx_eq : idx = j.val
        · subst hidx_eq; rw [Nat.and_comm] at hc; exact absurd hzero hc
        · exact hinv idx (by omega) hc
    · simp only [hjlt, ite_false, ok.injEq] at hbody; subst hbody
      have hjeq : j.val = s.gw.w_m.val := by scalar_tac
      rw [← hjeq]; exact ⟨row, rfl, hinv⟩
  obtain ⟨row1, hpack, hrow1⟩ := hrow
  rw [hpack] at hok
  dsimp only [packBrow] at hok
  obtain ⟨⟨_, fb⟩, hfb, hok⟩ := bind_eq_ok hok
  obtain ⟨a50, ha50, hok⟩ := bind_eq_ok hok
  simp only [ok.injEq] at hok; subst hok
  have hbr_lt : rem.val < s.gw.w_br.val.length := lt_of_le_of_lt hrem hBv.hbr_len
  have hfb_eq : fb row1 = s.gw.w_br.set rem row1 := by
    have hs : alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice (Array (Array Std.I16 16#usize) 4#usize)) s.gw.w_br rem
        ⦃ p => p.2 row1 = s.gw.w_br.set rem row1 ⦄ := by
      step; all_goals simp only [alloc.vec.Vec.length]; omega
    exact ok_of_spec hs hfb
  have ha50_eq : a50 = s.gw.w_brok.set rem true := by
    have h64 := hBv.hfull
    exact ok_of_spec (by step; all_goals omega : Array.update s.gw.w_brok rem true ⦃ r => r = s.gw.w_brok.set rem true ⦄) ha50
  have ha50_get : ∀ r, a50.val[r]! = if r = rem.val then true else s.gw.w_brok.val[r]! := by
    intro r; have h64 := hBv.hfull
    rw [ha50_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
  have hbr_get : ∀ r, (fb row1).val[r]! = if r = rem.val then row1 else s.gw.w_br.val[r]! := by
    intro r; rw [hfb_eq, alloc.vec.Vec.set_val_eq, gsetv _ _ _ _ hbr_lt]
  refine ⟨rfl, by dsimp only; rw [ha50_get, if_pos rfl], ?_⟩
  refine
    { hm := hBv.hm, hk := hBv.hk, hfull := hBv.hfull, hnv_le := hBv.hnv_le, hnv_cov := hBv.hnv_cov
      hcell_rng := hBv.hcell_rng, hcoords := hBv.hcoords, hwf_bit := hBv.hwf_bit,
      hwf_free := hBv.hwf_free, hbv_len := hBv.hbv_len,
      hbr_len := by dsimp only; rw [hfb_eq, alloc.vec.Vec.set_val_eq, List.length_set]; exact hBv.hbr_len
      hd_le := hBv.hd_le, hb0_le := hBv.hb0_le, hbv_nonneg := hBv.hbv_nonneg, hbv_rec := hBv.hbv_rec
      hbrok := fun r hr htr j hj hc => ?_ }
  dsimp only at htr ⊢
  rw [ha50_get] at htr
  rw [hbr_get]
  by_cases hreq : r = rem.val
  · subst hreq; rw [if_pos rfl]; exact hrow1 j hj hc
  · rw [if_neg hreq] at htr ⊢; exact hBv.hbrok r hr htr j hj hc

/-- Instantiate `WalkHK.hk_bound` directly on `BvTableOk` along a gap walk `q`. -/
theorem bv_hk_bound (s : Srch) (hBv : BvTableOk s) (R : Nat) (q : Nat → Nat)
    (hD : ∀ i j a b, a ≤ b → b ≤ R → i < s.gw.w_m.val → j < s.gw.w_m.val →
      q a = (s.gw.w_cell.val[i]!).val.toNat → q b = (s.gw.w_cell.val[j]!).val.toNat →
      L42.legD (s.gw.w_cell.val[j]!).val.toNat (wfMask s.gw.w_f (j / 16) (j % 16))
               (s.gw.w_cell.val[i]!).val.toNat (wfMask s.gw.w_f (i / 16) (i % 16)) ≤ b - a)
    (hE : ∀ i a, a ≤ R → i < s.gw.w_m.val → q a = (s.gw.w_cell.val[i]!).val.toNat →
      (s.gw.w_st.val[i]!).val ≤ (R - a : Int))
    (mask l a : Nat) (hmask : mask ≤ s.gw.w_full.val) (hl : l < s.gw.w_m.val) (ha : a ≤ R)
    (hq : q a = (s.gw.w_cell.val[l]!).val.toNat)
    (hcov : ∀ o, mask.testBit o = true →
      U2rs.WalkHK.Meets s.gw.w_m.val R (fun j => (s.gw.w_cell.val[j]!).val.toNat)
        (fun j => (s.gw.w_cov.val[j]!).val) q a o) :
    (((s.gw.w_bv.val[mask]!).val[l / 16]!).val[l % 16]!).val ≤ (R - a : Int) := by
  let cell : Nat → Nat := fun j => (s.gw.w_cell.val[j]!).val.toNat
  let cov : Nat → Nat := fun j => (s.gw.w_cov.val[j]!).val
  let D : Nat → Nat → Nat := fun j i =>
    L42.legD (cell j) (wfMask s.gw.w_f (j / 16) (j % 16))
             (cell i) (wfMask s.gw.w_f (i / 16) (i % 16))
  let E : Nat → Nat := fun i => (s.gw.w_st.val[i]!).val.toNat
  let B : Nat → Nat → Nat := fun m_idx i =>
    if m_idx ≤ s.gw.w_full.val ∧ i < s.gw.w_m.val then
      (((s.gw.w_bv.val[m_idx]!).val[i / 16]!).val[i % 16]!).val.toNat
    else 0
  have hhk := U2rs.WalkHK.hk_bound s.gw.w_m.val R cell cov D E B q
    (fun i => by
      dsimp only [B, E]
      split
      · rename_i h; have := hBv.hb0_le i h.2; omega
      · exact Nat.zero_le _)
    (fun m_idx i j hne hj hcj => by
      dsimp only [B, D]
      by_cases hcond : m_idx ≤ s.gw.w_full.val ∧ i < s.gw.w_m.val
      · rw [if_pos hcond]
        have hrest_le : U2rs.WalkHK.rest m_idx (cov j) ≤ s.gw.w_full.val :=
          le_trans (U2rs.WalkHK.rest_le _ _) hcond.1
        rw [if_pos ⟨hrest_le, hj⟩]
        have hrec := hBv.hbv_rec m_idx hcond.1 hne i hcond.2 j hj hcj
        have hd := (hBv.hd_le j hj i hcond.2).2
        have hnn1 := hBv.hbv_nonneg m_idx hcond.1 i hcond.2
        have hnn2 := hBv.hbv_nonneg _ hrest_le j hj
        omega
      · rw [if_neg hcond]; exact Nat.zero_le _)
    hD
    (fun i t ht hi hqt => by
      dsimp only [E]
      have := hE i t ht hi hqt
      omega)
    mask l a hl ha hq hcov
  dsimp only [B] at hhk
  rw [if_pos ⟨hmask, hl⟩] at hhk
  have hnn := hBv.hbv_nonneg mask hmask l hl
  omega

/-! ## 4. Goal 2: `w_hv_le`, `w_h_le`, and `w_hc_le` -/

theorem w_hv_loop0_loop0_spec
    (wx wy wz : Array (Array Std.I16 16#usize) 4#usize)
    (wf : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize)
    (xq yq zq penon : Std.I16) (br : Array (Array Std.I16 16#usize) 4#usize)
    (c : Std.Usize) (hc : c.val < 4) (best0 : Std.I16)
    (hpen : penon = 0#i16 ∨ penon = 2#i16)
    (hwf_bit : ∀ d < 6, ∀ l < 16,
      ((wf.val[d]!).val[c.val]!).val[l]! = 0#i16 ∨ ((wf.val[d]!).val[c.val]!).val[l]! = 1#i16)
    {best1 : Std.I16}
    (hok : u2rs.gw3.Search.w_hv_loop0_loop0 wx wy wz wf xq yq zq penon br best0 c 0#usize = ok best1) :
    best1.val ≤ best0.val ∧
    ∀ l < 16, ∀ v u : Nat, v < 131072 → u < 131072 →
      ((wx.val[c.val]!).val[l]!).val = L42.cx v →
      ((wy.val[c.val]!).val[l]!).val = L42.cy v →
      ((wz.val[c.val]!).val[l]!).val = L42.cz v →
      xq.val = L42.cx u → yq.val = L42.cy u → zq.val = L42.cz u →
      best1.val ≤ (L42.mdist u v : Int) +
        (if (wfMask wf c.val l &&& L42.tw v u != 0) = true then 0 else penon.val) +
        ((br.val[c.val]!).val[l]!).val := by
  unfold u2rs.gw3.Search.w_hv_loop0_loop0 at hok
  refine loop_ok_inv
    (fun p => u2rs.gw3.Search.w_hv_loop0_loop0.body wx wy wz wf xq yq zq penon br c p.1 p.2)
    (fun p => p.2.val ≤ 16 ∧ p.1.val ≤ best0.val ∧
      ∀ l < p.2.val, ∀ v u : Nat, v < 131072 → u < 131072 →
        ((wx.val[c.val]!).val[l]!).val = L42.cx v →
        ((wy.val[c.val]!).val[l]!).val = L42.cy v →
        ((wz.val[c.val]!).val[l]!).val = L42.cz v →
        xq.val = L42.cx u → yq.val = L42.cy u → zq.val = L42.cz u →
        p.1.val ≤ (L42.mdist u v : Int) +
          (if (wfMask wf c.val l &&& L42.tw v u != 0) = true then 0 else penon.val) +
          ((br.val[c.val]!).val[l]!).val)
    (fun r => r.val ≤ best0.val ∧
      ∀ l < 16, ∀ v u : Nat, v < 131072 → u < 131072 →
        ((wx.val[c.val]!).val[l]!).val = L42.cx v →
        ((wy.val[c.val]!).val[l]!).val = L42.cy v →
        ((wz.val[c.val]!).val[l]!).val = L42.cz v →
        xq.val = L42.cx u → yq.val = L42.cy u → zq.val = L42.cz u →
        r.val ≤ (L42.mdist u v : Int) +
          (if (wfMask wf c.val l &&& L42.tw v u != 0) = true then 0 else penon.val) +
          ((br.val[c.val]!).val[l]!).val)
    ?_ (best0, 0#usize) best1 ⟨by simp, le_refl _, fun _ h => by simp at h⟩ hok
  rintro ⟨b, l⟩ cf ⟨hle, hble, hinv⟩ hbody
  unfold u2rs.gw3.Search.w_hv_loop0_loop0.body at hbody
  by_cases hlt : l < 16#usize
  · simp only [hlt, ite_true] at hbody
    have hlt' : l.val < 16 := by scalar_tac
    obtain ⟨a4, ha4, hbody⟩ := bind_eq_ok hbody
    obtain ⟨ix, hix, hbody⟩ := bind_eq_ok hbody
    obtain ⟨dx, hdx, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a5, ha5, hbody⟩ := bind_eq_ok hbody
    obtain ⟨iy, hiy, hbody⟩ := bind_eq_ok hbody
    obtain ⟨dy, hdy, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a6, ha6, hbody⟩ := bind_eq_ok hbody
    obtain ⟨iz, hiz, hbody⟩ := bind_eq_ok hbody
    obtain ⟨dz, hdz, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨a7, ha7, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a8, ha8, hbody⟩ := bind_eq_ok hbody
    obtain ⟨f0, hf0, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨a9, ha9, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a10, ha10, hbody⟩ := bind_eq_ok hbody
    obtain ⟨f1, hf1, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨a11, ha11, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a12, ha12, hbody⟩ := bind_eq_ok hbody
    obtain ⟨f2, hf2, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨a13, ha13, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a14, ha14, hbody⟩ := bind_eq_ok hbody
    obtain ⟨f3, hf3, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨a15, ha15, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a16, ha16, hbody⟩ := bind_eq_ok hbody
    obtain ⟨f4, hf4, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨a17, ha17, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a18, ha18, hbody⟩ := bind_eq_ok hbody
    obtain ⟨f5, hf5, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨i25, hi25, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i26, hi26, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i27, hi27, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i28, hi28, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i29, hi29, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨i31, hi31, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i32, hi32, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a19, ha19, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i33, hi33, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i34, hi34, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨l1, hl1, hbody⟩ := bind_eq_ok hbody
    simp only [ok.injEq] at hbody; subst hbody
    have hidx16 : ∀ (arr : Array (Array Std.I16 16#usize) 4#usize) (a' : Array Std.I16 16#usize) (v' : Std.I16),
        Array.index_usize arr c = ok a' → Array.index_usize a' l = ok v' → v' = (arr.val[c.val]!).val[l.val]! := by
      intro arr a' v' h1 h2
      have ha' : a' = arr.val[c.val]! := by
        rw [ok_of_spec (by step : Array.index_usize arr c ⦃ r => r = arr.val[c.val]'(by simp; omega) ⦄) h1, ← gb _ _ (by simp; omega)]
      rw [ok_of_spec (by step : Array.index_usize a' l ⦃ r => r = a'.val[l.val]'(by simp; omega) ⦄) h2, ← gb _ _ (by simp; omega), ha']
    have hidx6 : ∀ (d : Std.Usize) (hd : d.val < 6) (a' : Array (Array Std.I16 16#usize) 4#usize)
        (a'' : Array Std.I16 16#usize) (v' : Std.I16),
        Array.index_usize wf d = ok a' → Array.index_usize a' c = ok a'' → Array.index_usize a'' l = ok v' →
        v' = ((wf.val[d.val]!).val[c.val]!).val[l.val]! := by
      intro d hd a' a'' v' h1 h2 h3
      have ha' : a' = wf.val[d.val]! := by
        rw [ok_of_spec (by step : Array.index_usize wf d ⦃ r => r = wf.val[d.val]'(by simp; omega) ⦄) h1, ← gb _ _ (by simp; omega)]
      rw [hidx16 a' a'' v' h2 h3, ha']
    have hixe := hidx16 wx a4 ix ha4 hix
    have hiye := hidx16 wy a5 iy ha5 hiy
    have hize := hidx16 wz a6 iz ha6 hiz
    have hbre := hidx16 br a19 i33 ha19 hi33
    have hf0e : f0 = ((wf.val[0]!).val[c.val]!).val[l.val]! := hidx6 0#usize (by decide) a7 a8 f0 ha7 ha8 hf0
    have hf1e : f1 = ((wf.val[1]!).val[c.val]!).val[l.val]! := hidx6 1#usize (by decide) a9 a10 f1 ha9 ha10 hf1
    have hf2e : f2 = ((wf.val[2]!).val[c.val]!).val[l.val]! := hidx6 2#usize (by decide) a11 a12 f2 ha11 ha12 hf2
    have hf3e : f3 = ((wf.val[3]!).val[c.val]!).val[l.val]! := hidx6 3#usize (by decide) a13 a14 f3 ha13 ha14 hf3
    have hf4e : f4 = ((wf.val[4]!).val[c.val]!).val[l.val]! := hidx6 4#usize (by decide) a15 a16 f4 ha15 ha16 hf4
    have hf5e : f5 = ((wf.val[5]!).val[c.val]!).val[l.val]! := hidx6 5#usize (by decide) a17 a18 f5 ha17 ha18 hf5
    have i16_sub_ok : ∀ (p q r : Std.I16), p - q = ok r → r.val = p.val - q.val := by
      intro p q r hsub
      by_cases hb : IScalar.inBounds .I16 (p.val - q.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p - q = ok w := hw; rw [this] at hsub; cases hsub; exact hwv
      · have : p - q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hsub; cases hsub
    have i16_add_ok : ∀ (p q r : Std.I16), p + q = ok r → r.val = p.val + q.val := by
      intro p q r hadd
      by_cases hb : IScalar.inBounds .I16 (p.val + q.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p + q = ok w := hw; rw [this] at hadd; cases hadd; exact hwv
      · have : p + q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hadd; cases hadd
    have i16_mul_ok : ∀ (p q r : Std.I16), p * q = ok r → r.val = p.val * q.val := by
      intro p q r hmul
      by_cases hb : IScalar.inBounds .I16 (p.val * q.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p * q = ok w := hw; rw [this] at hmul; cases hmul; exact hwv
      · have : p * q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hmul; cases hmul
    have hdxv := i16_sub_ok _ _ _ hdx
    have hdyv := i16_sub_ok _ _ _ hdy
    have hdzv := i16_sub_ok _ _ _ hdz
    have hi25v := i16_abs_eq_ok hi25
    have hi26v := i16_abs_eq_ok hi26
    have hi28v := i16_abs_eq_ok hi28
    have hi27v := i16_add_ok _ _ _ hi27
    have hi29v := i16_add_ok _ _ _ hi29
    have hi31v := i16_mul_ok _ _ _ hi31
    have hi32v := i16_add_ok _ _ _ hi32
    have hi34v := i16_add_ok _ _ _ hi34
    have hl1v : l1.val = l.val + 1 := ok_of_spec (by step : l + 1#usize ⦃ r => r.val = l.val + 1 ⦄) hl1
    have hmin := ordI16_min_val b i34
    refine ⟨by omega, by omega, fun idx hidx v u hv hu hcxv hcyv hczv hcxu hcyu hczu => ?_⟩
    by_cases hidx_eq : idx = l.val
    · subst hidx_eq
      rw [hixe] at hdxv; rw [hiye] at hdyv; rw [hize] at hdzv
      have hok_spec := hv_ok_flag_spec wf c.val l.val v u hv hu (fun d hd => hwf_bit d hd l.val hlt')
        dx dy dz (by omega) (by omega) (by omega)
      rw [hf0e, hf1e, hf2e, hf3e, hf4e, hf5e] at hi31v
      have hmd := mdist_eq_abs_coords hu hv
      have hpen_term : i31.val ≤ if (wfMask wf c.val l.val &&& L42.tw v u != 0) = true then 0 else penon.val := by
        by_cases htw : (wfMask wf c.val l.val &&& L42.tw v u != 0) = true
        · rw [if_pos htw]
          have h1 := hok_spec.2 htw
          rw [h1] at hi31v
          have hxor : (1#i16 ^^^ 1#i16).val = 0 := by decide
          rw [hxor] at hi31v; omega
        · rw [if_neg htw]
          rcases hok_spec.1 with h0 | h1
          · rw [h0] at hi31v
            have hxor : (0#i16 ^^^ 1#i16).val = 1 := by decide
            rw [hxor] at hi31v; omega
          · rw [h1] at hi31v
            have hxor : (1#i16 ^^^ 1#i16).val = 0 := by decide
            rw [hxor] at hi31v
            rcases hpen with rfl | rfl <;> (have : (0#i16).val = 0 := rfl; have : (2#i16).val = 2 := rfl; omega)
      rw [hbre] at hi34v
      have habs_sym : ∀ a b : Int, |a - b| = |b - a| := fun a b => by omega
      omega
    · have := hinv idx (by omega) v u hv hu hcxv hcyv hczv hcxu hcyu hczu
      omega
  · simp only [hlt, ite_false, ok.injEq] at hbody; subst hbody
    have hleq : l.val = 16 := by scalar_tac
    rw [← hleq]; exact ⟨hble, hinv⟩

theorem w_hv_loop0_spec
    (wx wy wz : Array (Array Std.I16 16#usize) 4#usize)
    (wf : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize)
    (nv : Std.Usize) (hnv : nv.val ≤ 4)
    (xq yq zq penon : Std.I16) (br : Array (Array Std.I16 16#usize) 4#usize)
    (best0 : Std.I16) (hpen : penon = 0#i16 ∨ penon = 2#i16)
    (hwf_bit : ∀ d < 6, ∀ c < 4, ∀ l < 16,
      ((wf.val[d]!).val[c]!).val[l]! = 0#i16 ∨ ((wf.val[d]!).val[c]!).val[l]! = 1#i16)
    {best1 : Std.I16}
    (hok : u2rs.gw3.Search.w_hv_loop0 wx wy wz wf nv xq yq zq penon br best0 0#usize = ok best1) :
    best1.val ≤ best0.val ∧
    ∀ c < nv.val, ∀ l < 16, ∀ v u : Nat, v < 131072 → u < 131072 →
      ((wx.val[c]!).val[l]!).val = L42.cx v →
      ((wy.val[c]!).val[l]!).val = L42.cy v →
      ((wz.val[c]!).val[l]!).val = L42.cz v →
      xq.val = L42.cx u → yq.val = L42.cy u → zq.val = L42.cz u →
      best1.val ≤ (L42.mdist u v : Int) +
        (if (wfMask wf c l &&& L42.tw v u != 0) = true then 0 else penon.val) +
        ((br.val[c]!).val[l]!).val := by
  unfold u2rs.gw3.Search.w_hv_loop0 at hok
  refine loop_ok_inv
    (fun p => u2rs.gw3.Search.w_hv_loop0.body wx wy wz wf nv xq yq zq penon br p.1 p.2)
    (fun p => p.2.val ≤ nv.val ∧ p.1.val ≤ best0.val ∧
      ∀ c < p.2.val, ∀ l < 16, ∀ v u : Nat, v < 131072 → u < 131072 →
        ((wx.val[c]!).val[l]!).val = L42.cx v →
        ((wy.val[c]!).val[l]!).val = L42.cy v →
        ((wz.val[c]!).val[l]!).val = L42.cz v →
        xq.val = L42.cx u → yq.val = L42.cy u → zq.val = L42.cz u →
        p.1.val ≤ (L42.mdist u v : Int) +
          (if (wfMask wf c l &&& L42.tw v u != 0) = true then 0 else penon.val) +
          ((br.val[c]!).val[l]!).val)
    (fun r => r.val ≤ best0.val ∧
      ∀ c < nv.val, ∀ l < 16, ∀ v u : Nat, v < 131072 → u < 131072 →
        ((wx.val[c]!).val[l]!).val = L42.cx v →
        ((wy.val[c]!).val[l]!).val = L42.cy v →
        ((wz.val[c]!).val[l]!).val = L42.cz v →
        xq.val = L42.cx u → yq.val = L42.cy u → zq.val = L42.cz u →
        r.val ≤ (L42.mdist u v : Int) +
          (if (wfMask wf c l &&& L42.tw v u != 0) = true then 0 else penon.val) +
          ((br.val[c]!).val[l]!).val)
    ?_ (best0, 0#usize) best1 ⟨by simp, le_refl _, fun _ h => by simp at h⟩ hok
  rintro ⟨b, c⟩ cf ⟨hcle, hble, hinv⟩ hbody
  unfold u2rs.gw3.Search.w_hv_loop0.body at hbody
  by_cases hlt : c < nv
  · simp only [hlt, ite_true] at hbody
    have hlt' : c.val < nv.val := by scalar_tac
    obtain ⟨b1, hb1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨c1, hc1, hbody⟩ := bind_eq_ok hbody
    simp only [ok.injEq] at hbody; subst hbody
    obtain ⟨hb1_le, hb1_all⟩ := w_hv_loop0_loop0_spec wx wy wz wf xq yq zq penon br c (by omega) b
      hpen (fun d hd l hl => hwf_bit d hd c.val (by omega) l hl) hb1
    have hc1v : c1.val = c.val + 1 := ok_of_spec (by step : c + 1#usize ⦃ r => r.val = c.val + 1 ⦄) hc1
    refine ⟨by omega, by omega, fun c' hc' l hl v u hv hu h1 h2 h3 h4 h5 h6 => ?_⟩
    by_cases hceq : c' = c.val
    · subst hceq; exact hb1_all l hl v u hv hu h1 h2 h3 h4 h5 h6
    · exact le_trans hb1_le (hinv c' (by omega) l hl v u hv hu h1 h2 h3 h4 h5 h6)
  · simp only [hlt, ite_false, ok.injEq] at hbody; subst hbody
    have hceq : c.val = nv.val := by scalar_tac
    rw [← hceq]; exact ⟨hble, hinv⟩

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
    rwa [show q_i32.val.toNat = q a by omega] at this
  have hyv : y.val = L42.cy (q a) := by
    have := ok_of_spec (Geometry.cy_spec q_i32 (by omega)) hy
    rwa [show q_i32.val.toNat = q a by omega] at this
  have hzv : z.val = L42.cz (q a) := by
    have := ok_of_spec (Geometry.cz_spec q_i32 (by omega) (by omega)) hz
    rwa [show q_i32.val.toNat = q a by omega] at this
  obtain ⟨hh_nn, hh_le⟩ := hEnt_cur x y z h hxv hyv hzv hh
  by_cases hfull : mask = s.gw.w_full
  · simp only [hfull, ite_true, ok.injEq] at hok
    rcases hok with ⟨rfl, rfl⟩
    exact ⟨rfl, hBv, hh_nn, hh_le⟩
  · simp only [hfull, ite_false, lift, bind_ok] at hok
    set rem : Std.Usize := UScalar.cast .Usize (s.gw.w_full &&& ~~~ mask) with hrem_def
    have hrem_val : rem.val = U2rs.WalkHK.rest s.gw.w_full.val mask.val := by
      rw [hrem_def, u32_cast_usize_val, u32_and_not_eq_rest s.gw.w_full mask hBv.hfull]
    have hrem_le : rem.val ≤ s.gw.w_full.val := by
      rw [hrem_val]; exact U2rs.WalkHK.rest_le _ _
    obtain ⟨brok, hbrok, hok⟩ := bind_eq_ok hok
    obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
    simp only [lift, bind_ok] at hok
    obtain ⟨penon, hpenon, hok⟩ := bind_eq_ok hok
    obtain ⟨br, hbr, hok⟩ := bind_eq_ok hok
    obtain ⟨best, hbest, hok⟩ := bind_eq_ok hok
    simp only [lift, bind_ok] at hok
    have hbrok_eq : brok = s.gw.w_brok.val[rem.val]! := by
      have h64 := hBv.hfull
      rw [ok_of_spec (by step; all_goals omega : Array.index_usize s.gw.w_brok rem ⦃ r => r = s.gw.w_brok.val[rem.val]'(by simp; omega) ⦄) hbrok,
        ← gb _ _ (by simp; omega)]
    have hs1_props : s1 = { s with gw := { s.gw with w_br := s1.gw.w_br, w_brok := s1.gw.w_brok } } ∧
        s1.gw.w_brok.val[rem.val]! = true ∧ BvTableOk s1 := by
      cases brok with
      | true =>
        simp only [ite_true, ok.injEq] at hs1; subst hs1
        exact ⟨rfl, hbrok_eq.symm, hBv⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hs1
        exact w_brow_spec s rem hBv hrem_le hs1
    obtain ⟨hs1_eq, hs1_brok, hBv1⟩ := hs1_props
    have hbr_eq : br = s1.gw.w_br.val[rem.val]! := by
      have hlt_br : rem.val < s1.gw.w_br.val.length := lt_of_le_of_lt hrem_le hBv1.hbr_len
      have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array Std.I16 16#usize) 4#usize))
          s1.gw.w_br rem ⦃ r => r = s1.gw.w_br.val[rem.val]'hlt_br ⦄ := by
        step; all_goals simp only [alloc.vec.Vec.length]; omega
      rw [ok_of_spec hs hbr, ← gb _ _ hlt_br]
    have hpen_cases : (penon = 0#i16 ∨ penon = 2#i16) ∧ (penon.val.toNat ≤ 2) ∧ (penon.val.toNat ≠ 0 → 1 ≤ a) := by
      by_cases hne : q_i32 != s1.hd
      · simp only [hne, ite_true, ok.injEq] at hpenon; subst hpenon
        have hne' : q_i32 ≠ s.hd := by rw [← hs1_eq]; exact bne_iff_ne.mp hne
        exact ⟨Or.inr rfl, by decide, fun _ => hpen_hd hne'⟩
      · simp only [hne, ite_false, ok.injEq] at hpenon; subst hpenon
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
        cases hm : mask.val.testBit i <;> simp_all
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
      have := congrArg (fun x => x.testBit o0) h0
      simp [Nat.testBit_and, ho0, hcov] at this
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
      have ho'r : rem.val.testBit o' = true := by cases h' : rem.val.testBit o' <;> simp_all
      obtain ⟨t, j', ht1, ht2, hj', hqt, hcov'⟩ := hrem_strict o' (by rw [← hrem_val]; exact ho'r)
      refine ⟨t, j', ?_, by omega, hj', hqt, hcov'⟩
      refine Classical.byContradiction fun hlt => ?_
      refine hmin (t - (a + 1)) (by omega) ⟨j', by omega, hj',
        by rw [show a + 1 + (t - (a + 1)) = t by omega]; exact hqt, ?_⟩
      intro h0
      have := congrArg (fun x => x.testBit o') h0
      simp [Nat.testBit_and, ho'r, hcov'] at this
    have hbv_bound := bv_hk_bound s hBv R q hD hE
      (U2rs.WalkHK.rest rem.val (s.gw.w_cov.val[j]!).val) j (a + 1 + n)
      (le_trans (U2rs.WalkHK.rest_le _ _) hrem_le) hj (by omega) hqj hcov_rest
    have hbr_j : ((br.val[j / 16]!).val[j % 16]!).val ≤ (R - (a + 1 + n) : Int) := by
      rw [hbr_eq, hBv1.hbrok rem.val (by rw [hs1_eq]; exact hrem_le) hs1_brok j
        (by rw [hs1_eq]; exact hj) (by rw [hs1_eq]; exact hrcj)]
      rw [hs1_eq]
      exact hbv_bound
    have hleg := hHalf j (a + 1 + n) (by omega) hnt hj hqj penon.val.toNat hpen_cases.2.1 hpen_cases.2.2
    have hpen_eq : (penon.val.toNat : Int) = penon.val := by
      rcases hpen_cases.1 with rfl | rfl <;> decide
    have hbest_j := hbest_all (j / 16) (by have := hBv1.hnv_cov; rw [hs1_eq] at this ⊢; omega)
      (j % 16) (by omega) (q (a + 1 + n)) (q a)
      (by rw [hqj]; exact (hBv.hcell_rng j hj).2) hq_lt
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
    · simp only [hgt, ite_true, ok.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      have hgt' : h.val < (IScalar.cast .I32 best).val := by scalar_tac
      exact ⟨hs1_eq, hBv1, by omega, by omega⟩
    · simp only [hgt, ite_false, ok.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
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
    (fun p => u2rs.gw3.Search.w_h_loop0.body wm wx wy wz wst x y z p.1 p.2)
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
  unfold u2rs.gw3.Search.w_h_loop0.body at hbody
  by_cases hlt : i1 < wm
  · simp only [hlt, ite_true] at hbody
    have hlt' : i1.val < wm.val := by scalar_tac
    obtain ⟨i2, hi2, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨a4, ha4, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i4, hi4, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨i6, hi6, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i7, hi7, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a5, ha5, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i9, hi9, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨i11, hi11, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i12, hi12, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i13, hi13, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a6, ha6, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i15, hi15, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨i17, hi17, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i18, hi18, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i19, hi19, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i20, hi20, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i21, hi21, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a7, ha7, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i22, hi22, hbody⟩ := bind_eq_ok hbody
    simp only [ok.injEq] at hbody; subst hbody
    have hi2v : i2.val = i1.val / 16 := usize_shr_4_eq_ok i1 i2 (by omega) hi2
    have hmod : (i1 &&& 15#usize).val = i1.val % 16 := usize_and_15_val i1
    have hread : ∀ (arr : Array (Array Std.I16 16#usize) 4#usize) (ar : Array Std.I16 16#usize) (val : Std.I16),
        Array.index_usize arr i2 = ok ar → Array.index_usize ar (i1 &&& 15#usize) = ok val →
        val = (arr.val[i1.val / 16]!).val[i1.val % 16]! := by
      intro arr ar val h1 h2
      have h1e : ar = arr.val[i1.val / 16]! := by
        rw [ok_of_spec (by step; all_goals omega : Array.index_usize arr i2 ⦃ r => r = arr.val[i2.val]'(by simp; omega) ⦄) h1,
          ← gb _ _ (by simp; omega), hi2v]
      rw [ok_of_spec (by step; all_goals omega : Array.index_usize ar (i1 &&& 15#usize) ⦃ r => r = ar.val[(i1 &&& 15#usize).val]'(by simp; omega) ⦄) h2,
        ← gb _ _ (by simp; omega), hmod, h1e]
    have hi4e := hread wx a4 i4 ha4 hi4
    have hi9e := hread wy a5 i9 ha5 hi9
    have hi15e := hread wz a6 i15 ha6 hi15
    have hi20e : i20 = wst.val[i1.val]! := by
      rw [ok_of_spec (by step : Array.index_usize wst i1 ⦃ r => r = wst.val[i1.val]'(by simp; omega) ⦄) hi20, ← gb _ _ (by simp; omega)]
    have i32_sub_ok : ∀ (p q r : Std.I32), p - q = ok r → r.val = p.val - q.val := by
      intro p q r hsub
      by_cases hb : IScalar.inBounds .I32 (p.val - q.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p - q = ok w := hw; rw [this] at hsub; cases hsub; exact hwv
      · have : p - q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hsub; cases hsub
    have i32_add_ok : ∀ (p q r : Std.I32), p + q = ok r → r.val = p.val + q.val := by
      intro p q r hadd
      by_cases hb : IScalar.inBounds .I32 (p.val + q.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p + q = ok w := hw; rw [this] at hadd; cases hadd; exact hwv
      · have : p + q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hadd; cases hadd
    have hi6v := i32_sub_ok _ _ _ hi6
    have hi11v := i32_sub_ok _ _ _ hi11
    have hi17v := i32_sub_ok _ _ _ hi17
    have hi7v := i32_abs_eq_ok hi7
    have hi12v := i32_abs_eq_ok hi12
    have hi18v := i32_abs_eq_ok hi18
    have hi13v := i32_add_ok _ _ _ hi13
    have hi19v := i32_add_ok _ _ _ hi19
    have hi21v := i32_add_ok _ _ _ hi21
    have ha7e : a7 = v.set i1 i21 := ok_of_spec (by step : Array.update v i1 i21 ⦃ r => r = v.set i1 i21 ⦄) ha7
    have hi22v : i22.val = i1.val + 1 := ok_of_spec (by step : i1 + 1#usize ⦃ r => r.val = i1.val + 1 ⦄) hi22
    refine ⟨by omega, fun idx hidx => ?_⟩
    rw [ha7e, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
    by_cases hidx_eq : idx = i1.val
    · subst hidx_eq
      rw [if_pos rfl, hi21v, hi19v, hi13v, hi7v, hi12v, hi18v, hi6v, hi11v, hi17v,
        i16_cast_i32_val, i16_cast_i32_val, i16_cast_i32_val, hi4e, hi9e, hi15e, hi20e]
    · rw [if_neg hidx_eq]; exact hinv idx (by omega)
  · simp only [hlt, ite_false, ok.injEq] at hbody; subst hbody
    have heq : i1.val = wm.val := by scalar_tac
    rw [← heq]; exact hinv

theorem w_h_loop1_loop0_spec (v : Array Std.I32 64#usize) (b0 : Std.U64) (mn0 : Std.I32)
    {mn1 : Std.I32} (hok : u2rs.gw3.Search.w_h_loop1_loop0 v b0 mn0 = ok mn1) :
    mn1.val ≤ mn0.val ∧ ∀ i < 64, b0.bv.getLsbD i = true → mn1.val ≤ (v.val[i]!).val := by
  unfold u2rs.gw3.Search.w_h_loop1_loop0 at hok
  refine loop_ok_inv
    (fun p => u2rs.gw3.Search.w_h_loop1_loop0.body v p.1 p.2)
    (fun p => p.2.val ≤ mn0.val ∧
      ∀ i < 64, b0.bv.getLsbD i = true → p.1.bv.getLsbD i = false → p.2.val ≤ (v.val[i]!).val)
    (fun r => r.val ≤ mn0.val ∧ ∀ i < 64, b0.bv.getLsbD i = true → r.val ≤ (v.val[i]!).val)
    ?_ (b0, mn0) mn1 ⟨le_refl _, fun _ _ h1 h2 => by rw [h1] at h2; cases h2⟩ hok
  rintro ⟨b, mn⟩ cf ⟨hmn_le, hinv⟩ hbody
  unfold u2rs.gw3.Search.w_h_loop1_loop0.body at hbody
  by_cases hnz : b != 0#u64
  · simp only [hnz, ite_true] at hbody
    have hne : b.val ≠ 0 := by
      have := bne_iff_ne.mp hnz; intro h0; exact this (UScalar.eq_of_val_eq h0)
    obtain ⟨n, hn, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨b_sub, hb_sub, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨v_n, hv_n, hbody⟩ := bind_eq_ok hbody
    obtain ⟨n', hn', htz_nz, _⟩ := StdSpecs.u64_trailing_zeros_spec b
    rw [hn'] at hn; cases hn
    obtain ⟨hn_lt, hn_bit, hn_low⟩ := htz_nz hne
    have hnv : (UScalar.cast UScalarTy.Usize n').val = n'.val := u32_cast_usize_val n'
    have hb_sub_v : b_sub.val = b.val - 1 :=
      ok_of_spec (by step; all_goals omega : b - 1#u64 ⦃ r => r.val = b.val - 1 ⦄) hb_sub
    have hvn_eq : v_n = v.val[n'.val]! := by
      rw [ok_of_spec (by step; all_goals omega : Array.index_usize v (UScalar.cast .Usize n')
          ⦃ r => r = v.val[(UScalar.cast .Usize n').val]'(by simp; omega) ⦄) hv_n,
        ← gb _ _ (by simp; omega), hnv]
    obtain ⟨_, hbits_hi⟩ := u64_clear_lsb b b_sub n' hne hb_sub_v hn_lt hn_bit hn_low
    have hstep_inv : ∀ mn', mn'.val ≤ mn.val → mn'.val ≤ (v.val[n'.val]!).val →
        mn'.val ≤ mn0.val ∧
        ∀ i < 64, b0.bv.getLsbD i = true → (b &&& b_sub).bv.getLsbD i = false → mn'.val ≤ (v.val[i]!).val := by
      intro mn' h1 h2
      refine ⟨by omega, fun i hi hb0i hnew_f => ?_⟩
      by_cases hin : i = n'.val
      · subst hin; exact h2
      · by_cases hlt_n : i < n'.val
        · exact le_trans h1 (hinv i hi hb0i (hn_low i hlt_n))
        · rw [hbits_hi i (by omega)] at hnew_f
          exact le_trans h1 (hinv i hi hb0i hnew_f)
    by_cases hlt_mn : v_n < mn
    · simp only [hlt_mn, ite_true, ok.injEq] at hbody; subst hbody
      have hlt' : v_n.val < mn.val := by scalar_tac
      exact hstep_inv v_n (by omega) (by rw [hvn_eq])
    · simp only [hlt_mn, ite_false, ok.injEq] at hbody; subst hbody
      have hge' : mn.val ≤ v_n.val := by scalar_tac
      exact hstep_inv mn (le_refl _) (by rw [← hvn_eq]; exact hge')
  · simp only [hnz, ite_false, ok.injEq] at hbody; subst hbody
    have hb0_eq : b = 0#u64 := by by_contra hc; exact hnz (bne_iff_ne.mpr hc)
    subst hb0_eq
    exact ⟨hmn_le, fun i hi h => hinv i hi h (by simp)⟩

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
    simp only [hdp, ite_true] at hok
    exact w_hv_le s q_i32 mask hBv R a q ha hq_eq hq_lt hmask_le hpen_hd hEnt_cur
      hD hHalf hE hrem_strict hok
  | false =>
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
      rwa [show q_i32.val.toNat = q a by omega] at this
    have hyv : y.val = L42.cy (q a) := by
      have := ok_of_spec (Geometry.cy_spec q_i32 (by omega)) hy
      rwa [show q_i32.val.toNat = q a by omega] at this
    have hzv : z.val = L42.cz (q a) := by
      have := ok_of_spec (Geometry.cz_spec q_i32 (by omega) (by omega)) hz
      rwa [show q_i32.val.toNat = q a by omega] at this
    have i32_sub_ok : ∀ (p r1 r2 : Std.I32), p - r1 = ok r2 → r2.val = p.val - r1.val := by
      intro p r1 r2 hsub
      by_cases hb : IScalar.inBounds .I32 (p.val - r1.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p - r1 = ok w := hw; rw [this] at hsub; cases hsub; exact hwv
      · have : p - r1 = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hsub; cases hsub
    have i32_add_ok : ∀ (p r1 r2 : Std.I32), p + r1 = ok r2 → r2.val = p.val + r1.val := by
      intro p r1 r2 hadd
      by_cases hb : IScalar.inBounds .I32 (p.val + r1.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p + r1 = ok w := hw; rw [this] at hadd; cases hadd; exact hwv
      · have : p + r1 = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hadd; cases hadd
    have hh_val : h.val = (L42.mdist (q a) (q R) : Int) := by
      rw [i32_add_ok _ _ _ hh, i32_add_ok _ _ _ hi4, i32_abs_eq_ok hi1, i32_abs_eq_ok hi3,
        i32_abs_eq_ok hi6, i32_sub_ok _ _ _ hi, i32_sub_ok _ _ _ hi2, i32_sub_ok _ _ _ hi5,
        hxv, hyv, hzv, htx, hty, htz, mdist_eq_abs_coords hq_lt htl_lt]
    by_cases hfull : mask = s.gw.w_full
    · simp only [hfull, ite_true, ok.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      exact ⟨rfl, hBv, by omega, by omega⟩
    · simp only [hfull, ite_false] at hok
      obtain ⟨v1, hv1, hok⟩ := bind_eq_ok hok
      obtain ⟨h1, hh1, hok⟩ := bind_eq_ok hok
      simp only [ok.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      have hv1_spec := w_h_loop0_spec s.gw.w_m s.gw.w_x s.gw.w_y s.gw.w_z s.gw.w_st x y z _ hBv.hm hv1
      have hh1_bounds : 0 ≤ h1.val ∧ h1.val ≤ (R - a : Int) := by
        unfold u2rs.gw3.Search.w_h_loop1 at hh1
        refine loop_ok_inv
          (fun p => u2rs.gw3.Search.w_h_loop1.body s.gw.w_k s.gw.w_ob mask v1 p.1 p.2)
          (fun p => p.2.val ≤ s.gw.w_k.val ∧ 0 ≤ p.1.val ∧ p.1.val ≤ (R - a : Int))
          (fun r => 0 ≤ r.val ∧ r.val ≤ (R - a : Int))
          ?_ (h, 0#usize) h1 ⟨by simp, by omega, by omega⟩ hh1
        rintro ⟨hc, o⟩ cf ⟨hole, hcnn, hcle⟩ hbody
        unfold u2rs.gw3.Search.w_h_loop1.body at hbody
        by_cases holt : o < s.gw.w_k
        · simp only [holt, ite_true] at hbody
          have holt' : o.val < s.gw.w_k.val := by scalar_tac
          obtain ⟨sh, hsh, hbody⟩ := bind_eq_ok hbody
          simp only [lift, bind_ok] at hbody
          have hk6 := hBv.hk
          have hshv : sh.val = mask.val / 2 ^ o.val := by
            have hs : mask >>> o ⦃ r => r.val = mask.val / 2 ^ o.val ⦄ := by
              step*; all_goals first | scalar_tac | (try rw [Nat.shiftRight_eq_div_pow]; omega)
            exact ok_of_spec hs hsh
          by_cases hbit0 : (sh &&& 1#u32) = 0#u32
          · simp only [hbit0, ite_true] at hbody
            obtain ⟨b, hb, hbody⟩ := bind_eq_ok hbody
            obtain ⟨mn0, _, hbody⟩ := bind_eq_ok hbody
            obtain ⟨mn1, hmn1, hbody⟩ := bind_eq_ok hbody
            obtain ⟨h2, hh2, hbody⟩ := bind_eq_ok hbody
            obtain ⟨o1, ho1, hbody⟩ := bind_eq_ok hbody
            simp only [ok.injEq] at hbody; subst hbody
            have hbit_f : mask.val.testBit o.val = false := by
              have hv : (sh &&& 1#u32).val = sh.val % 2 := by
                show (sh &&& 1#u32).bv.toNat = _
                rw [UScalar.bv_and, BitVec.toNat_and]
                have h1 : (1#u32).bv.toNat = 1 := rfl
                rw [h1]; simpa using Nat.and_two_pow_sub_one_eq_mod sh.val 1
              have h0 : sh.val % 2 = 0 := by rw [← hv, hbit0]; rfl
              rw [Nat.testBit_eq_decide_div_mod_eq, ← hshv, h0]; rfl
            have hb_eq : b = s.gw.w_ob.val[o.val]! := by
              rw [ok_of_spec (by step; all_goals omega : Array.index_usize s.gw.w_ob o ⦃ r => r = s.gw.w_ob.val[o.val]'(by simp; omega) ⦄) hb,
                ← gb _ _ (by simp; omega)]
            obtain ⟨t, j, ht1, ht2, hj, hqt, hob_j⟩ := hob_unmet o.val holt' hbit_f
            obtain ⟨_, hmn1_all⟩ := w_h_loop1_loop0_spec v1 b mn0 hmn1
            have hmn1_j := hmn1_all j (by have := hBv.hm; omega) (by rw [hb_eq]; exact hob_j)
            have hv1_j := hv1_spec j hj
            obtain ⟨hcxj, hcyj, hczj⟩ := hBv.hcoords j hj
            rw [hxv, hyv, hzv, hcxj, hcyj, hczj, ← hqt, ← mdist_eq_abs_coords hq_lt (by rw [hqt]; exact (hBv.hcell_rng j hj).2)] at hv1_j
            have hmd_t := hmd_step t ht1 ht2
            have hE_t := hE j t (by omega) hj hqt
            have hmn1_le : mn1.val ≤ (R - a : Int) := by omega
            have ho1v : o1.val = o.val + 1 := ok_of_spec (by step : o + 1#usize ⦃ r => r.val = o.val + 1 ⦄) ho1
            by_cases hgt : mn1 > hc
            · simp only [hgt, ite_true, ok.injEq] at hh2; subst hh2
              have hgt' : hc.val < mn1.val := by scalar_tac
              exact ⟨by omega, by omega, hmn1_le⟩
            · simp only [hgt, ite_false, ok.injEq] at hh2; subst hh2
              exact ⟨by omega, hcnn, hcle⟩
          · simp only [hbit0, ite_false] at hbody
            obtain ⟨o1, ho1, hbody⟩ := bind_eq_ok hbody
            simp only [ok.injEq] at hbody; subst hbody
            have ho1v : o1.val = o.val + 1 := ok_of_spec (by step : o + 1#usize ⦃ r => r.val = o.val + 1 ⦄) ho1
            exact ⟨by omega, hcnn, hcle⟩
        · simp only [holt, ite_false, ok.injEq] at hbody; subst hbody
          exact ⟨hcnn, hcle⟩
      exact ⟨rfl, hBv, hh1_bounds.1, hh1_bounds.2⟩

/-- Cache invariant for `w_hc` (`ghh` table): every entry matching the current 24-bit epoch
`gh_ep & 0xffffff` stores a non-negative value `≤ 255` that is bounded by `Bound r m2`
(where `key = r * 64 + m2`, `r < 131072`, `m2 < 64`). -/
def HcCacheOk (s : Srch) (Bound : Nat → Nat → Int) : Prop :=
  ∀ idx < s.gw.ghh.val.length,
    let e := (s.gw.ghh.val[idx]!).val
    e / 2 ^ 40 = s.gw.gh_ep.val &&& 16777215 →
    let key := (e / 2 ^ 8) % 2 ^ 32
    key < 131072 * 64 →
    (e % 256 : Int) ≤ Bound (key / 64) (key % 64)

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

/-- Goal 2c (`w_hc_le`): under `HcCacheOk s Bound`, `w_hc` returns a non-negative lower bound
`h ≤ Bound r m2`, preserves `HcCacheOk` (caching `min h 255`), and changes only
`gw.{ghh, w_hins, w_br, w_brok}`. -/
theorem w_hc_le (s : Srch) (r : Std.I32) (m2 : Std.U32) (Bound : Nat → Nat → Int)
    (hr : 0 ≤ r.val ∧ r.val < 131072) (hm2 : m2.val < 64)
    (hCache : HcCacheOk s Bound)
    (hw_h : ∀ h s1, u2rs.gw3.Search.w_h s r m2 = ok (h, s1) →
      s1 = { s with gw := { s.gw with w_br := s1.gw.w_br, w_brok := s1.gw.w_brok } } ∧
      0 ≤ h.val ∧ h.val ≤ Bound r.val.toNat m2.val)
    {h : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w_hc s r m2 = ok (h, s')) :
    s' = { s with gw := { s.gw with ghh := s'.gw.ghh, w_hins := s'.gw.w_hins,
             w_br := s'.gw.w_br, w_brok := s'.gw.w_brok } } ∧
    HcCacheOk s' Bound ∧ 0 ≤ h.val ∧ h.val ≤ Bound r.val.toNat m2.val := by
  unfold u2rs.gw3.Search.w_hc at hok
  simp only [lift, bind_ok] at hok
  obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
  obtain ⟨key, hkey, hok⟩ := bind_eq_ok hok
  obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
  obtain ⟨res, hloop, hok⟩ := bind_eq_ok hok
  have hi_v : (IScalar.hcast UScalarTy.U32 r).val = r.val.toNat := i32_hcast_u32_val r hr.1
  have hi1_v : i1.val = r.val.toNat * 64 := by
    have hs : (IScalar.hcast UScalarTy.U32 r) * 64#u32 ⦃ y => y.val = (IScalar.hcast UScalarTy.U32 r).val * 64 ⦄ := by
      step; all_goals omega
    rw [ok_of_spec hs hi1, hi_v]
  have hkey_v : key.val = r.val.toNat * 64 + m2.val := by
    have hs : i1 + m2 ⦃ y => y.val = i1.val + m2.val ⦄ := by step; all_goals omega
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
      s_out = { s with gw := { s.gw with ghh := s_out.gw.ghh, w_hins := s_out.gw.w_hins,
                w_br := s_out.gw.w_br, w_brok := s_out.gw.w_brok } } ∧
      HcCacheOk s_out Bound ∧ 0 ≤ h_out.val ∧ h_out.val ≤ Bound r.val.toNat m2.val := by
    unfold u2rs.gw3.Search.w_hc_loop at hloop
    refine loop_ok_inv
      (fun hsh1 => u2rs.gw3.Search.w_hc_loop.body s.c s.allowed s.occ s.cinf s.pb s.lb s.nh s.nt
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
        s.gw.cell_c s.gw.w_ncl s.gw.w3_t0 s.gw.w3_t1 s.gw.msk s.gw.keep s.gw.ksz s.scr r m2 key
        (UScalar.cast .U64 (s.gw.gh_ep &&& 16777215#u32)) hsh1)
      (fun _ => True)
      (fun p => ∃ h_out s_out, p = (h_out, packSearch s_out) ∧
        s_out = { s with gw := { s.gw with ghh := s_out.gw.ghh, w_hins := s_out.gw.w_hins,
                  w_br := s_out.gw.w_br, w_brok := s_out.gw.w_brok } } ∧
        HcCacheOk s_out Bound ∧ 0 ≤ h_out.val ∧ h_out.val ≤ Bound r.val.toNat m2.val)
      ?_ (UScalar.cast .Usize i3) res trivial hloop
    intro hsh1 cf _ hbody
    unfold u2rs.gw3.Search.w_hc_loop.body at hbody
    obtain ⟨e, he, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i35, hi35, hbody⟩ := bind_eq_ok hbody
    have he_lt : hsh1.val < s.gw.ghh.val.length := by
      by_contra hge
      have hfail : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) s.gw.ghh hsh1 = fail .panic := by
        simp [alloc.vec.Vec.index, hge]
      rw [hfail] at he; cases he
    have he_eq : e = s.gw.ghh.val[hsh1.val]! := by
      have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) s.gw.ghh hsh1
          ⦃ y => y = s.gw.ghh.val[hsh1.val]'he_lt ⦄ := by
        step; all_goals simp only [alloc.vec.Vec.length]; exact he_lt
      rw [ok_of_spec hs he, ← gb _ _ he_lt]
    have hi35v : i35.val = e.val / 2 ^ 40 := u64_shr_eq_ok e i35 40#i32 (by decide) hi35
    by_cases hmiss : i35 != UScalar.cast .U64 (s.gw.gh_ep &&& 16777215#u32)
    · simp only [hmiss, ite_true] at hbody
      obtain ⟨⟨h_val, s1⟩, hh_call, hbody⟩ := bind_eq_ok hbody
      obtain ⟨hins1, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      simp only [lift, bind_ok] at hbody
      obtain ⟨hs1_eq, hh_nn, hh_le⟩ := hw_h h_val s1 hh_call
      by_cases hover : hins1 > _
      · simp only [hover, ite_true, ok.injEq] at hbody; subst hbody
        refine ⟨h_val, { s1 with gw := { s1.gw with w_hins := hins1 } }, rfl, by rw [hs1_eq], ?_, hh_nn, hh_le⟩
        intro idx hidx; dsimp only at hidx ⊢; rw [hs1_eq] at hidx ⊢; exact hCache idx hidx
      · simp only [hover, ite_false] at hbody
        obtain ⟨h1, hh1, hbody⟩ := bind_eq_ok hbody
        simp only [lift, bind_ok] at hbody
        obtain ⟨i40, hi40, hbody⟩ := bind_eq_ok hbody
        obtain ⟨i42, hi42, hbody⟩ := bind_eq_ok hbody
        obtain ⟨⟨_, fb⟩, hfb, hbody⟩ := bind_eq_ok hbody
        simp only [lift, bind_ok, ok.injEq] at hbody; subst hbody
        have hh1_props : 0 ≤ h1.val ∧ h1.val ≤ 255 ∧ h1.val ≤ h_val.val := by
          by_cases h255 : h_val > 255#i32
          · simp only [h255, ite_true, ok.injEq] at hh1; subst hh1
            have : 255 < h_val.val := by scalar_tac
            exact ⟨by decide, by decide, by omega⟩
          · simp only [h255, ite_false, ok.injEq] at hh1; subst hh1
            have : h_val.val ≤ 255 := by scalar_tac
            exact ⟨hh_nn, this, le_refl _⟩
        have hhv_v : (IScalar.hcast UScalarTy.U64 h1).val = h1.val.toNat := i32_hcast_u64_val h1 hh1_props.1
        have hi40_v : i40.val = (s.gw.gh_ep.val &&& 16777215) <<< 40 := by
          have hs : (UScalar.cast .U64 (s.gw.gh_ep &&& 16777215#u32)) <<< 40#i32
              ⦃ y => y.val = ((UScalar.cast .U64 (s.gw.gh_ep &&& 16777215#u32)).val * 2 ^ 40) % 2 ^ 64 ⦄ := by
            step; all_goals omega
          have h := ok_of_spec hs hi40
          rw [hep_v, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq] at h ⊢
          exact h
        have hi42_v : i42.val = key.val <<< 8 := by
          have hkv : (UScalar.cast UScalarTy.U64 key).val = key.val := u32_cast_u64_val key
          have hkl : key.val < 2 ^ 32 := key.bv.isLt
          have hs : (UScalar.cast .U64 key) <<< 8#i32
              ⦃ y => y.val = ((UScalar.cast .U64 key).val * 2 ^ 8) % 2 ^ 64 ⦄ := by
            step; all_goals omega
          have h := ok_of_spec hs hi42
          rw [hkv, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq] at h ⊢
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
              ⦃ p => p.2 ((i40 ||| i42) ||| IScalar.hcast .U64 h1) = s1.gw.ghh.set hsh1 _ ⦄ := by
            step; all_goals simp only [alloc.vec.Vec.length]; exact hlen1
          exact ok_of_spec hs hfb
        obtain ⟨_, _, hpk_key, hpk_hv⟩ := pack_ghh_fields hep_lt key.bv.isLt (by omega : h1.val.toNat < 2 ^ 8)
        refine ⟨h_val, { s1 with gw := { s1.gw with ghh := fb _, w_hins := hins1 } }, rfl,
          by rw [hs1_eq], ?_, hh_nn, hh_le⟩
        intro idx hidx
        dsimp only at hidx ⊢
        rw [hfb_eq, alloc.vec.Vec.set_val_eq] at hidx ⊢
        rw [List.length_set] at hidx
        rw [gsetv _ _ _ _ (by rw [hs1_eq]; exact he_lt)]
        by_cases hidx_eq : idx = hsh1.val
        · subst hidx_eq
          rw [if_pos rfl, hent_val, hpk_key, hpk_hv, hkey_v]
          intro _ _
          rw [show (r.val.toNat * 64 + m2.val) / 64 = r.val.toNat by omega,
            show (r.val.toNat * 64 + m2.val) % 64 = m2.val by omega]
          omega
        · rw [if_neg hidx_eq]
          rw [hs1_eq] at hidx ⊢
          exact hCache idx hidx
    · simp only [hmiss, ite_false] at hbody
      have hep_eq : e.val / 2 ^ 40 = s.gw.gh_ep.val &&& 16777215 := by
        have h0 : i35 = UScalar.cast .U64 (s.gw.gh_ep &&& 16777215#u32) := by
          by_contra hc; exact hmiss (bne_iff_ne.mpr hc)
        rw [← hi35v, h0, hep_v]
      obtain ⟨i36, hi36, hbody⟩ := bind_eq_ok hbody
      simp only [lift, bind_ok] at hbody
      have hi36v : i36.val = e.val / 2 ^ 8 := u64_shr_eq_ok e i36 8#i32 (by decide) hi36
      have hkey_ext : (UScalar.cast UScalarTy.U32 (i36 &&& 4294967295#u64)).val = (e.val / 2 ^ 8) % 2 ^ 32 := by
        have hand_v : (i36 &&& 4294967295#u64).val = (e.val / 2 ^ 8) % 2 ^ 32 := by
          show (i36 &&& 4294967295#u64).bv.toNat = _
          rw [UScalar.bv_and, BitVec.toNat_and, hi36v]
          have hmask : (4294967295#u64).bv.toNat = 2 ^ 32 - 1 := by decide
          rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
        have hs : lift (UScalar.cast UScalarTy.U32 (i36 &&& 4294967295#u64))
            ⦃ y => y.val = (i36 &&& 4294967295#u64).val % 2 ^ 32 ⦄ := by
          simp only [lift, WP.spec_ok]; rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]
        rw [ok_of_spec hs rfl, hand_v, Nat.mod_mod]
      by_cases hhit : UScalar.cast UScalarTy.U32 (i36 &&& 4294967295#u64) = key
      · simp only [hhit, ite_true, lift, bind_ok, ok.injEq] at hbody; subst hbody
        have hkey_match : (e.val / 2 ^ 8) % 2 ^ 32 = r.val.toNat * 64 + m2.val := by
          rw [← hkey_ext, hhit, hkey_v]
        have hv_val : (e &&& 255#u64).val = e.val % 256 := by
          show (e &&& 255#u64).bv.toNat = _
          rw [UScalar.bv_and, BitVec.toNat_and]
          have hmask : (255#u64).bv.toNat = 2 ^ 8 - 1 := by decide
          rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
        have hh_v : (UScalar.hcast IScalarTy.I32 (e &&& 255#u64)).val = (e.val % 256 : Int) := by
          rw [u64_hcast_i32_val _ (by rw [hv_val]; omega), hv_val]
        have hc := hCache hsh1.val he_lt (by rw [← he_eq]; exact hep_eq)
          (by rw [← he_eq, hkey_match]; omega)
        rw [← he_eq, hkey_match, show (r.val.toNat * 64 + m2.val) / 64 = r.val.toNat by omega,
          show (r.val.toNat * 64 + m2.val) % 64 = m2.val by omega] at hc
        exact ⟨UScalar.hcast .I32 (e &&& 255#u64), s, rfl, rfl, hCache, by omega, by rw [hh_v]; exact hc⟩
      · simp only [hhit, ite_false] at hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        simp only [lift, bind_ok, ok.injEq] at hbody; subst hbody
        trivial
  obtain ⟨h_out, s_out, hres_eq, hs_out, hC_out, hnn_out, hle_out⟩ := hloop_spec
  rw [hres_eq] at hok
  dsimp only [packSearch] at hok
  simp only [ok.injEq] at hok
  rcases hok with ⟨rfl, rfl⟩
  exact ⟨hs_out, hC_out, hnn_out, hle_out⟩

/-! ## 5. Goal 1b: `wc_prep_spec` and `wc_pass_spec` -/

/-- Invariant of `wc_l` and `wc_h` after `wc_prep`: for each axis `q < 3`,
`wc_l[q][0] = 100`, `wc_h[q][0] = -100`, and for every non-empty remaining set `rem`,
`wc_l[q][rem]` upper-bounds all sites of some `o ∈ rem` and `wc_h[q][rem]` lower-bounds all sites of some `o ∈ rem`. -/
def WcTableOk (s : Srch) : Prop :=
  ∀ q < 3,
    ((s.gw.wc_l.val[q]!).val[0]!).val = 100 ∧
    ((s.gw.wc_h.val[q]!).val[0]!).val = -100 ∧
    ∀ rem ≤ s.gw.w_full.val, rem ≠ 0 →
      (∃ o < s.gw.w_k.val, rem.testBit o = true ∧
        ∀ i < s.gw.w_m.val, (s.gw.w_ob.val[o]!).bv.getLsbD i = true →
          axCoord q (s.gw.w_cell.val[i]!).val.toNat ≤ ((s.gw.wc_l.val[q]!).val[rem]!).val) ∧
      (∃ o < s.gw.w_k.val, rem.testBit o = true ∧
        ∀ i < s.gw.w_m.val, (s.gw.w_ob.val[o]!).bv.getLsbD i = true →
          ((s.gw.wc_h.val[q]!).val[rem]!).val ≤ axCoord q (s.gw.w_cell.val[i]!).val.toNat)

/-- Box-per-obligation invariant established by `wc_prep_loop0` (`wc_bmn` / `wc_bmx`). -/
def WcBoxOk (s : Srch) : Prop :=
  ∀ q < 3, ∀ o < s.gw.w_k.val, ∀ i < s.gw.w_m.val,
    (s.gw.w_ob.val[o]!).bv.getLsbD i = true →
      ((s.gw.wc_bmn.val[q]!).val[o]!).val ≤ axCoord q (s.gw.w_cell.val[i]!).val.toNat ∧
      axCoord q (s.gw.w_cell.val[i]!).val.toNat ≤ ((s.gw.wc_bmx.val[q]!).val[o]!).val

/-- Specification interface for `wc_prep_loop0` (before L3327 of `Funs.lean`). -/
def WcPrepLoop0Spec (s : Srch) : Prop :=
  ∀ {res}, u2rs.gw3.Search.wc_prep_loop0 s 0#usize = ok res →
    ∃ s1, res = packSearch s1 ∧
      s1 = { s with gw := { s.gw with wc_bmn := s1.gw.wc_bmn, wc_bmx := s1.gw.wc_bmx } } ∧
      WcBoxOk s1

/-- Specification interface for `wc_prep_loop1` (before L3327 of `Funs.lean`). -/
def WcPrepLoop1Spec (s2 : Srch) : Prop :=
  WcBoxOk s2 →
  (∀ q < 3, ((s2.gw.wc_l.val[q]!).val[0]!).val = 100 ∧ ((s2.gw.wc_h.val[q]!).val[0]!).val = -100) →
  ∀ {res}, u2rs.gw3.Search.wc_prep_loop1 s2 1#usize = ok res →
    ∃ s3, res = packSearch s3 ∧
      s3 = { s2 with gw := { s2.gw with wc_l := s3.gw.wc_l, wc_h := s3.gw.wc_h } } ∧
      WcTableOk s3

/-- Goal 1b (`wc_prep_spec`): `wc_prep` changes only `gw.{wc_l, wc_h, wc_bmn, wc_bmx}` and
establishes `WcTableOk`. -/
theorem wc_prep_spec (s : Srch)
    (hloop0 : WcPrepLoop0Spec s)
    (hloop1 : ∀ s2, WcPrepLoop1Spec s2)
    {s' : Srch} (hok : u2rs.gw3.Search.wc_prep s = ok s') :
    s' = { s with gw := { s.gw with wc_l := s'.gw.wc_l, wc_h := s'.gw.wc_h,
             wc_bmn := s'.gw.wc_bmn, wc_bmx := s'.gw.wc_bmx } } ∧
    WcTableOk s' := by
  unfold u2rs.gw3.Search.wc_prep at hok
  obtain ⟨res0, hl0, hok⟩ := bind_eq_ok hok
  obtain ⟨s1, hpack1, hs1_eq, hbox1⟩ := hloop0 hl0
  rw [hpack1] at hok
  dsimp only [packSearch] at hok
  obtain ⟨⟨a49, fb0⟩, hfb0, hok⟩ := bind_eq_ok hok
  obtain ⟨a50, ha50, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨a51, fb1⟩, hfb1, hok⟩ := bind_eq_ok hok
  obtain ⟨a52, ha52, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨a54, fb2⟩, hfb2, hok⟩ := bind_eq_ok hok
  obtain ⟨a55, ha55, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨a57, fb3⟩, hfb3, hok⟩ := bind_eq_ok hok
  obtain ⟨a58, ha58, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨a60, fb4⟩, hfb4, hok⟩ := bind_eq_ok hok
  obtain ⟨a61, ha61, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨a63, fb5⟩, hfb5, hok⟩ := bind_eq_ok hok
  obtain ⟨a64, ha64, hok⟩ := bind_eq_ok hok
  obtain ⟨res1, hl1, hok⟩ := bind_eq_ok hok
  have himut : ∀ (arr : Array (Array Std.I32 64#usize) 3#usize) (idx : Std.Usize) (hidx : idx.val < 3)
      (a_in a_out : Array Std.I32 64#usize) (fb : Array Std.I32 64#usize → Array (Array Std.I32 64#usize) 3#usize),
      Array.index_mut_usize arr idx = ok (a_in, fb) →
      fb a_out = arr.set idx a_out := by
    intro arr idx hidx a_in a_out fb h
    exact ok_of_spec (by step; all_goals simp; omega : Array.index_mut_usize arr idx ⦃ p => p.2 a_out = arr.set idx a_out ⦄) h
  have hupd0 : ∀ (arr : Array Std.I32 64#usize) (v : Std.I32) (arr' : Array Std.I32 64#usize),
      Array.update arr 0#usize v = ok arr' → (arr'.val[0]!).val = v.val := by
    intro arr v arr' h
    have heq := ok_of_spec (by step : Array.update arr 0#usize v ⦃ r => r = arr.set 0#usize v ⦄) h
    rw [heq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp)]
    simp
  have h0l : (a50.val[0]!).val = 100 := by rw [hupd0 a49 100#i32 a50 ha50]; rfl
  have h0h : (a52.val[0]!).val = -100 := by rw [hupd0 a51 (-100)#i32 a52 ha52]; decide
  have h1l : (a55.val[0]!).val = 100 := by rw [hupd0 a54 100#i32 a55 ha55]; rfl
  have h1h : (a58.val[0]!).val = -100 := by rw [hupd0 a57 (-100)#i32 a58 ha58]; decide
  have h2l : (a61.val[0]!).val = 100 := by rw [hupd0 a60 100#i32 a61 ha61]; rfl
  have h2h : (a64.val[0]!).val = -100 := by rw [hupd0 a63 (-100)#i32 a64 ha64]; decide
  have hfb0e := himut s1.gw.wc_l 0#usize (by decide) a49 a50 fb0 hfb0
  have hfb1e := himut s1.gw.wc_h 0#usize (by decide) a51 a52 fb1 hfb1
  have hfb2e := himut (fb0 a50) 1#usize (by decide) a54 a55 fb2 hfb2
  have hfb3e := himut (fb1 a52) 1#usize (by decide) a57 a58 fb3 hfb3
  have hfb4e := himut (fb2 a55) 2#usize (by decide) a60 a61 fb4 hfb4
  have hfb5e := himut (fb3 a58) 2#usize (by decide) a63 a64 fb5 hfb5
  have hinit0 : ∀ q < 3, ((fb4 a61).val[q]!).val[0]!.val = 100 ∧ ((fb5 a64).val[q]!).val[0]!.val = -100 := by
    intro q hq
    rw [hfb4e, hfb5e, hfb2e, hfb3e, hfb0e, hfb1e]
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
    · simp only [Std.Array.set_val_eq, gsetv _ _ _ _ (by simp)]
      exact ⟨h0l, h0h⟩
    · simp only [Std.Array.set_val_eq, gsetv _ _ _ _ (by simp)]
      exact ⟨h1l, h1h⟩
    · simp only [Std.Array.set_val_eq, gsetv _ _ _ _ (by simp)]
      exact ⟨h2l, h2h⟩
  let s2 : Srch := { s1 with gw := { s1.gw with wc_l := fb4 a61, wc_h := fb5 a64 } }
  have hbox2 : WcBoxOk s2 := hbox1
  obtain ⟨s3, hpack3, hs3_eq, hwc3⟩ := hloop1 s2 hbox2 hinit0 hl1
  rw [hpack3] at hok
  dsimp only [packSearch] at hok
  simp only [ok.injEq] at hok; subst hok
  refine ⟨?_, hwc3⟩
  rw [hs3_eq]
  dsimp only [s2]
  rw [hs1_eq]

private theorem imin_eq_ok {a b r : Std.I32} (h : u2rs.cfg.imin a b = ok r) :
    r.val = min a.val b.val := by
  unfold u2rs.cfg.imin at h
  split at h
  · simp only [ok.injEq] at h; subst h
    have : a.val < b.val := by scalar_tac
    omega
  · simp only [ok.injEq] at h; subst h
    have : b.val ≤ a.val := by scalar_tac
    omega

private theorem imax_eq_ok {a b r : Std.I32} (h : u2rs.cfg.imax a b = ok r) :
    r.val = max a.val b.val := by
  unfold u2rs.cfg.imax at h
  split at h
  · simp only [ok.injEq] at h; subst h
    first
    | have : b.val ≤ a.val := (by scalar_tac); omega
    | have : a.val ≤ b.val := (by scalar_tac); omega
  · simp only [ok.injEq] at h; subst h
    first
    | have : b.val ≤ a.val := (by scalar_tac); omega
    | have : a.val ≤ b.val := (by scalar_tac); omega

private theorem trav_eq_ok {c0 ct l h r : Std.I32}
    (hc0 : -100 ≤ c0.val ∧ c0.val ≤ 100) (hct : -100 ≤ ct.val ∧ ct.val ≤ 100)
    (hl : -100 ≤ l.val ∧ l.val ≤ 100) (hh : -100 ≤ h.val ∧ h.val ≤ 100)
    (hok : u2rs.cfg.trav c0 ct l h = ok r) :
    r.val = L42.trav c0.val ct.val l.val h.val := by
  have hs : u2rs.cfg.trav c0 ct l h ⦃ y => y.val = L42.trav c0.val ct.val l.val h.val ⦄ := by
    unfold u2rs.cfg.trav L42.trav
    step*; all_goals omega
  exact ok_of_spec hs hok

/-- `wc_pass` returns `true` whenever the clamped per-axis `trav` estimates and `aot_l` bounds
are all dominated by valid DMON5 final counts `(F0, F1, F2)` with `F0 + F1 + F2 - sum(cnt) ≤ w_r`
and `F0 + F1 + F2 ≤ s.c.n`. -/
theorem wc_pass_spec (s : Srch) (r : Std.I32) (m2 a2 : Std.U32) (d1 : Std.I32)
    (hr : 0 ≤ r.val ∧ r.val < 131072) (hfull : s.gw.w_full.val < 64)
    (htx : -100 ≤ s.gw.w_tx.val ∧ s.gw.w_tx.val ≤ 100)
    (hty : -100 ≤ s.gw.w_ty.val ∧ s.gw.w_ty.val ≤ 100)
    (htz : -100 ≤ s.gw.w_tz.val ∧ s.gw.w_tz.val ≤ 100)
    (hwcl : ∀ q < 3, -100 ≤ ((s.gw.wc_l.val[q]!).val[U2rs.WalkHK.rest s.gw.w_full.val m2.val]!).val ∧
      ((s.gw.wc_l.val[q]!).val[U2rs.WalkHK.rest s.gw.w_full.val m2.val]!).val ≤ 100)
    (hwch : ∀ q < 3, -100 ≤ ((s.gw.wc_h.val[q]!).val[U2rs.WalkHK.rest s.gw.w_full.val m2.val]!).val ∧
      ((s.gw.wc_h.val[q]!).val[U2rs.WalkHK.rest s.gw.w_full.val m2.val]!).val ≤ 100)
    (F0 F1 F2 : Int)
    (hF0 :
      let rem := U2rs.WalkHK.rest s.gw.w_full.val m2.val
      let ax : Int := (a2.val % 32 : Nat)
      let cxr := L42.cx r.val.toNat
      (s.cnt.val[0]!).val + ax +
        L42.trav cxr s.gw.w_tx.val
          (min (min cxr s.gw.w_tx.val) ((s.gw.wc_l.val[0]!).val[rem]!).val)
          (max (max cxr s.gw.w_tx.val) ((s.gw.wc_h.val[0]!).val[rem]!).val) ≤ F0 ∧
      (s.aot_l.val[0]!).val ≤ F0)
    (hF1 :
      let rem := U2rs.WalkHK.rest s.gw.w_full.val m2.val
      let ay : Int := ((a2.val / 32) % 32 : Nat)
      let cyr := L42.cy r.val.toNat
      (s.cnt.val[1]!).val + ay +
        L42.trav cyr s.gw.w_ty.val
          (min (min cyr s.gw.w_ty.val) ((s.gw.wc_l.val[1]!).val[rem]!).val)
          (max (max cyr s.gw.w_ty.val) ((s.gw.wc_h.val[1]!).val[rem]!).val) ≤ F1 ∧
      (s.aot_l.val[1]!).val ≤ F1)
    (hF2 :
      let rem := U2rs.WalkHK.rest s.gw.w_full.val m2.val
      let az : Int := ((a2.val / 1024) % 32 : Nat)
      let czr := L42.cz r.val.toNat
      (s.cnt.val[2]!).val + az +
        L42.trav czr s.gw.w_tz.val
          (min (min czr s.gw.w_tz.val) ((s.gw.wc_l.val[2]!).val[rem]!).val)
          (max (max czr s.gw.w_tz.val) ((s.gw.wc_h.val[2]!).val[rem]!).val) ≤ F2 ∧
      (s.aot_l.val[2]!).val ≤ F2)
    (hrem_ok : F0 + F1 + F2 - (s.cnt.val[0]!).val - (s.cnt.val[1]!).val - (s.cnt.val[2]!).val ≤ s.gw.w_r.val)
    (hdmon : F2 ≤ F1 ∧ F1 ≤ F0 ∧ F0 + F1 + F2 ≤ s.c.n.val)
    {b : Bool} (hok : u2rs.gw3.Search.wc_pass s r m2 a2 d1 = ok b) :
    b = true := by
  unfold u2rs.gw3.Search.wc_pass at hok
  simp only [lift, bind_ok] at hok
  obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
  obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
  obtain ⟨i8, hi8, hok⟩ := bind_eq_ok hok
  obtain ⟨i9, hi9, hok⟩ := bind_eq_ok hok
  obtain ⟨i10, hi10, hok⟩ := bind_eq_ok hok
  obtain ⟨i11, hi11, hok⟩ := bind_eq_ok hok
  obtain ⟨a, ha, hok⟩ := bind_eq_ok hok
  obtain ⟨i12, hi12, hok⟩ := bind_eq_ok hok
  obtain ⟨i13, hi13, hok⟩ := bind_eq_ok hok
  obtain ⟨i14, hi14, hok⟩ := bind_eq_ok hok
  obtain ⟨a1, ha1, hok⟩ := bind_eq_ok hok
  obtain ⟨i15, hi15, hok⟩ := bind_eq_ok hok
  obtain ⟨i16, hi16, hok⟩ := bind_eq_ok hok
  obtain ⟨i17, hi17, hok⟩ := bind_eq_ok hok
  obtain ⟨fx, hfx, hok⟩ := bind_eq_ok hok
  obtain ⟨i18, hi18, hok⟩ := bind_eq_ok hok
  obtain ⟨i19, hi19, hok⟩ := bind_eq_ok hok
  obtain ⟨i20, hi20, hok⟩ := bind_eq_ok hok
  obtain ⟨i21, hi21, hok⟩ := bind_eq_ok hok
  obtain ⟨a3, ha3, hok⟩ := bind_eq_ok hok
  obtain ⟨i22, hi22, hok⟩ := bind_eq_ok hok
  obtain ⟨i23, hi23, hok⟩ := bind_eq_ok hok
  obtain ⟨i24, hi24, hok⟩ := bind_eq_ok hok
  obtain ⟨a4, ha4, hok⟩ := bind_eq_ok hok
  obtain ⟨i25, hi25, hok⟩ := bind_eq_ok hok
  obtain ⟨i26, hi26, hok⟩ := bind_eq_ok hok
  obtain ⟨i27, hi27, hok⟩ := bind_eq_ok hok
  obtain ⟨fy, hfy, hok⟩ := bind_eq_ok hok
  obtain ⟨i28, hi28, hok⟩ := bind_eq_ok hok
  obtain ⟨i29, hi29, hok⟩ := bind_eq_ok hok
  obtain ⟨i30, hi30, hok⟩ := bind_eq_ok hok
  obtain ⟨i31, hi31, hok⟩ := bind_eq_ok hok
  obtain ⟨a5, ha5, hok⟩ := bind_eq_ok hok
  obtain ⟨i32, hi32, hok⟩ := bind_eq_ok hok
  obtain ⟨i33, hi33, hok⟩ := bind_eq_ok hok
  obtain ⟨i34, hi34, hok⟩ := bind_eq_ok hok
  obtain ⟨a6, ha6, hok⟩ := bind_eq_ok hok
  obtain ⟨i35, hi35, hok⟩ := bind_eq_ok hok
  obtain ⟨i36, hi36, hok⟩ := bind_eq_ok hok
  obtain ⟨i37, hi37, hok⟩ := bind_eq_ok hok
  obtain ⟨fz, hfz, hok⟩ := bind_eq_ok hok
  obtain ⟨i38, hi38, hok⟩ := bind_eq_ok hok
  obtain ⟨fx1, hfx1, hok⟩ := bind_eq_ok hok
  obtain ⟨i39, hi39, hok⟩ := bind_eq_ok hok
  obtain ⟨fy1, hfy1, hok⟩ := bind_eq_ok hok
  obtain ⟨i40, hi40, hok⟩ := bind_eq_ok hok
  obtain ⟨fz1, hfz1, hok⟩ := bind_eq_ok hok
  obtain ⟨i41, hi41, hok⟩ := bind_eq_ok hok
  obtain ⟨i42, hi42, hok⟩ := bind_eq_ok hok
  obtain ⟨i43, hi43, hok⟩ := bind_eq_ok hok
  obtain ⟨i44, hi44, hok⟩ := bind_eq_ok hok
  obtain ⟨i45, hi45, hok⟩ := bind_eq_ok hok
  obtain ⟨fut, hfut, hok⟩ := bind_eq_ok hok
  obtain ⟨i46, hi46, hok⟩ := bind_eq_ok hok
  have i32_add_ok : ∀ (p q u : Std.I32), p + q = ok u → u.val = p.val + q.val := by
    intro p q u hadd
    by_cases hb : IScalar.inBounds .I32 (p.val + q.val)
    · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
      have : p + q = ok w := hw; rw [this] at hadd; cases hadd; exact hwv
    · have : p + q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hadd; cases hadd
  have i32_sub_ok : ∀ (p q u : Std.I32), p - q = ok u → u.val = p.val - q.val := by
    intro p q u hsub
    by_cases hb : IScalar.inBounds .I32 (p.val - q.val)
    · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
      have : p - q = ok w := hw; rw [this] at hsub; cases hsub; exact hwv
    · have : p - q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hsub; cases hsub
  have hax_v : (UScalar.hcast IScalarTy.I32 (a2 &&& 31#u32)).val = ((a2.val % 32 : Nat) : Int) := by
    rw [u32_hcast_i32_val _ (by rw [u32_and_31_val]; omega), u32_and_31_val]
  have hi1v : i1.val = a2.val / 32 := by simpa using u32_shr_eq_ok a2 i1 5#i32 (by decide) hi1
  have hay_v : (UScalar.hcast IScalarTy.I32 (i1 &&& 31#u32)).val = (((a2.val / 32) % 32 : Nat) : Int) := by
    rw [u32_hcast_i32_val _ (by rw [u32_and_31_val]; omega), u32_and_31_val, hi1v]
  have hi3v : i3.val = a2.val / 1024 := by simpa using u32_shr_eq_ok a2 i3 10#i32 (by decide) hi3
  have haz_v : (UScalar.hcast IScalarTy.I32 (i3 &&& 31#u32)).val = (((a2.val / 1024) % 32 : Nat) : Int) := by
    rw [u32_hcast_i32_val _ (by rw [u32_and_31_val]; omega), u32_and_31_val, hi3v]
  set rem_u : Std.Usize := UScalar.cast .Usize (s.gw.w_full &&& ~~~ m2) &&& 63#usize
  have hrem_v : rem_u.val = U2rs.WalkHK.rest s.gw.w_full.val m2.val := by
    dsimp only [rem_u]
    rw [usize_and_63_val, u32_cast_usize_val, u32_and_not_eq_rest s.gw.w_full m2 hfull]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (U2rs.WalkHK.rest_le _ _) hfull)
  have hrem_lt : rem_u.val < 64 := by rw [hrem_v]; exact lt_of_le_of_lt (U2rs.WalkHK.rest_le _ _) hfull
  have hcnt0 : i8 = s.cnt.val[0]! := by
    rw [ok_of_spec (by step : Array.index_usize s.cnt 0#usize ⦃ y => y = s.cnt.val[0]'(by simp) ⦄) hi8, ← gb _ _ (by simp)]
  have hcnt1 : i18 = s.cnt.val[1]! := by
    rw [ok_of_spec (by step : Array.index_usize s.cnt 1#usize ⦃ y => y = s.cnt.val[1]'(by simp) ⦄) hi18, ← gb _ _ (by simp)]
  have hcnt2 : i28 = s.cnt.val[2]! := by
    rw [ok_of_spec (by step : Array.index_usize s.cnt 2#usize ⦃ y => y = s.cnt.val[2]'(by simp) ⦄) hi28, ← gb _ _ (by simp)]
  have haot0 : i38 = s.aot_l.val[0]! := by
    rw [ok_of_spec (by step : Array.index_usize s.aot_l 0#usize ⦃ y => y = s.aot_l.val[0]'(by simp) ⦄) hi38, ← gb _ _ (by simp)]
  have haot1 : i39 = s.aot_l.val[1]! := by
    rw [ok_of_spec (by step : Array.index_usize s.aot_l 1#usize ⦃ y => y = s.aot_l.val[1]'(by simp) ⦄) hi39, ← gb _ _ (by simp)]
  have haot2 : i40 = s.aot_l.val[2]! := by
    rw [ok_of_spec (by step : Array.index_usize s.aot_l 2#usize ⦃ y => y = s.aot_l.val[2]'(by simp) ⦄) hi40, ← gb _ _ (by simp)]
  have hwc_read : ∀ (tbl : Array (Array Std.I32 64#usize) 3#usize) (q : Std.Usize) (hq : q.val < 3)
      (row : Array Std.I32 64#usize) (val : Std.I32),
      Array.index_usize tbl q = ok row → Array.index_usize row rem_u = ok val →
      val = (tbl.val[q.val]!).val[U2rs.WalkHK.rest s.gw.w_full.val m2.val]! := by
    intro tbl q hq row val h1 h2
    have hr' : row = tbl.val[q.val]! := by
      rw [ok_of_spec (by step; all_goals omega : Array.index_usize tbl q ⦃ y => y = tbl.val[q.val]'(by simp; omega) ⦄) h1, ← gb _ _ (by simp; omega)]
    rw [ok_of_spec (by step; all_goals omega : Array.index_usize row rem_u ⦃ y => y = row.val[rem_u.val]'(by simp; omega) ⦄) h2,
      ← gb _ _ (by simp; omega), hrem_v, hr']
  have hi12e := hwc_read s.gw.wc_l 0#usize (by decide) a i12 ha hi12
  have hi15e := hwc_read s.gw.wc_h 0#usize (by decide) a1 i15 ha1 hi15
  have hi22e := hwc_read s.gw.wc_l 1#usize (by decide) a3 i22 ha3 hi22
  have hi25e := hwc_read s.gw.wc_h 1#usize (by decide) a4 i25 ha4 hi25
  have hi32e := hwc_read s.gw.wc_l 2#usize (by decide) a5 i32 ha5 hi32
  have hi35e := hwc_read s.gw.wc_h 2#usize (by decide) a6 i35 ha6 hi35
  have hi10v : i10.val = L42.cx r.val.toNat := ok_of_spec (Geometry.cx_spec r hr.1) hi10
  have hi20v : i20.val = L42.cy r.val.toNat := ok_of_spec (Geometry.cy_spec r hr.1) hi20
  have hi30v : i30.val = L42.cz r.val.toNat := ok_of_spec (Geometry.cz_spec r hr.1 hr.2) hi30
  have hcx_b : -100 ≤ i10.val ∧ i10.val ≤ 100 := by rw [hi10v]; try unfold L42.cx; omega
  have hcy_b : -100 ≤ i20.val ∧ i20.val ≤ 100 := by rw [hi20v]; try unfold L42.cy; omega
  have hcz_b : -100 ≤ i30.val ∧ i30.val ≤ 100 := by rw [hi30v]; try unfold L42.cz; omega
  have hi11v := imin_eq_ok hi11; have hi13v := imin_eq_ok hi13
  have hi14v := imax_eq_ok hi14; have hi16v := imax_eq_ok hi16
  have hi21v := imin_eq_ok hi21; have hi23v := imin_eq_ok hi23
  have hi24v := imax_eq_ok hi24; have hi26v := imax_eq_ok hi26
  have hi31v := imin_eq_ok hi31; have hi33v := imin_eq_ok hi33
  have hi34v := imax_eq_ok hi34; have hi36v := imax_eq_ok hi36
  have hwcl0 := hwcl 0 (by decide); have hwch0 := hwch 0 (by decide)
  have hwcl1 := hwcl 1 (by decide); have hwch1 := hwch 1 (by decide)
  have hwcl2 := hwcl 2 (by decide); have hwch2 := hwch 2 (by decide)
  have hi17v := trav_eq_ok hcx_b htx (by rw [hi13v, hi11v, hi12e]; omega) (by rw [hi16v, hi14v, hi15e]; omega) hi17
  have hi27v := trav_eq_ok hcy_b hty (by rw [hi23v, hi21v, hi22e]; omega) (by rw [hi26v, hi24v, hi25e]; omega) hi27
  have hi37v := trav_eq_ok hcz_b htz (by rw [hi33v, hi31v, hi32e]; omega) (by rw [hi36v, hi34v, hi35e]; omega) hi37
  have hfx_le : fx.val ≤ F0 := by
    rw [i32_add_ok _ _ _ hfx, i32_add_ok _ _ _ hi9, hcnt0, hax_v, hi17v, hi13v, hi11v, hi16v, hi14v, hi12e, hi15e, hi10v]
    exact hF0.1
  have hfy_le : fy.val ≤ F1 := by
    rw [i32_add_ok _ _ _ hfy, i32_add_ok _ _ _ hi19, hcnt1, hay_v, hi27v, hi23v, hi21v, hi26v, hi24v, hi22e, hi25e, hi20v]
    exact hF1.1
  have hfz_le : fz.val ≤ F2 := by
    rw [i32_add_ok _ _ _ hfz, i32_add_ok _ _ _ hi29, hcnt2, haz_v, hi37v, hi33v, hi31v, hi36v, hi34v, hi32e, hi35e, hi30v]
    exact hF2.1
  have hfx1_le : fx1.val ≤ F0 := by
    by_cases h : fx < i38
    · simp only [h, ite_true, ok.injEq] at hfx1; subst hfx1; rw [haot0]; exact hF0.2
    · simp only [h, ite_false, ok.injEq] at hfx1; subst hfx1; exact hfx_le
  have hfy1_le : fy1.val ≤ F1 := by
    by_cases h : fy < i39
    · simp only [h, ite_true, ok.injEq] at hfy1; subst hfy1; rw [haot1]; exact hF1.2
    · simp only [h, ite_false, ok.injEq] at hfy1; subst hfy1; exact hfy_le
  have hfz1_le : fz1.val ≤ F2 := by
    by_cases h : fz < i40
    · simp only [h, ite_true, ok.injEq] at hfz1; subst hfz1; rw [haot2]; exact hF2.2
    · simp only [h, ite_false, ok.injEq] at hfz1; subst hfz1; exact hfz_le
  have hi46v : i46.val = fx1.val + fy1.val + fz1.val - (s.cnt.val[0]!).val - (s.cnt.val[1]!).val - (s.cnt.val[2]!).val := by
    rw [i32_add_ok _ _ _ hi46, i32_sub_ok _ _ _ hfut, i32_sub_ok _ _ _ hi45, i32_sub_ok _ _ _ hi44,
      i32_sub_ok _ _ _ hi43, i32_add_ok _ _ _ hi42, i32_add_ok _ _ _ hi41, hcnt0, hcnt1, hcnt2]
    omega
  have hnot_gt : ¬ (i46 > s.gw.w_r) := by
    have : i46.val ≤ s.gw.w_r.val := by omega
    scalar_tac
  simp only [hnot_gt, ite_false] at hok
  obtain ⟨y, hy, hok⟩ := bind_eq_ok hok
  obtain ⟨x, hx, hok⟩ := bind_eq_ok hok
  obtain ⟨i47, hi47, hok⟩ := bind_eq_ok hok
  obtain ⟨i48, hi48, hok⟩ := bind_eq_ok hok
  simp only [ok.injEq] at hok; subst hok
  have hyv := imax_eq_ok hy
  have hxv := imax_eq_ok hx
  have hi48v : i48.val = x.val + y.val + fz1.val := by
    rw [i32_add_ok _ _ _ hi48, i32_add_ok _ _ _ hi47]
  have hi48_le : i48.val ≤ s.c.n.val := by omega
  have hle : i48 ≤ s.c.n := by scalar_tac
  exact decide_eq_true hle

end U2rs.WalkTables
