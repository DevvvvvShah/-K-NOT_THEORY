import U2rs.Funs
/-! # The Rust standard library functions of `FunsExternal.lean` agree with their Rust meaning

`FunsExternal.lean` defines `abs`, `count_ones`, `trailing_zeros`, `Vec::clear` and `panic_bounds_check`
(Aeneas has no model for them). Here we prove that these definitions mean what the Rust documentation says.
-/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs.StdSpecs

theorem tryMk_ok {ty : IScalarTy} {z : Int} (h : IScalar.inBounds ty z) :
    ∃ y, IScalar.tryMk ty z = ok y ∧ y.val = z := by
  have := IScalar.tryMkOpt_eq ty z
  unfold IScalar.tryMk
  cases hc : IScalar.tryMkOpt ty z with
  | none => rw [hc] at this; exact absurd h this
  | some y => rw [hc] at this; exact ⟨y, by simp [Result.ofOption], this.1⟩

theorem tryMk_overflow {ty : IScalarTy} {z : Int} (h : ¬ IScalar.inBounds ty z) :
    IScalar.tryMk ty z = fail .integerOverflow := by
  have := IScalar.tryMkOpt_eq ty z
  unfold IScalar.tryMk
  cases hc : IScalar.tryMkOpt ty z with
  | none => simp [Result.ofOption]
  | some y => rw [hc] at this; exact absurd this.2 h

/-- `i32::abs` returns `|x|` when it fits (that is, unless `x = i32::MIN`), and panics with an integer
overflow otherwise. -/
theorem i32_abs_spec (x : Std.I32) :
    (IScalar.inBounds .I32 (x.val.natAbs : Int) → ∃ y, core.num.I32.abs x = ok y ∧ y.val = |x.val|) ∧
    (¬ IScalar.inBounds .I32 (x.val.natAbs : Int) → core.num.I32.abs x = fail .integerOverflow) := by
  refine ⟨fun h => ?_, fun h => tryMk_overflow h⟩
  obtain ⟨y, hy, hv⟩ := tryMk_ok h
  exact ⟨y, hy, by rw [hv]; exact Int.natCast_natAbs x.val⟩

theorem i16_abs_spec (x : Std.I16) :
    (IScalar.inBounds .I16 (x.val.natAbs : Int) → ∃ y, core.num.I16.abs x = ok y ∧ y.val = |x.val|) ∧
    (¬ IScalar.inBounds .I16 (x.val.natAbs : Int) → core.num.I16.abs x = fail .integerOverflow) := by
  refine ⟨fun h => ?_, fun h => tryMk_overflow h⟩
  obtain ⟨y, hy, hv⟩ := tryMk_ok h
  exact ⟨y, hy, by rw [hv]; exact Int.natCast_natAbs x.val⟩

/-- Overflow happens only for the minimum: if `x ≠ i32::MIN` the absolute value is in bounds. -/
theorem i32_abs_inBounds (x : Std.I32) (h : x.val ≠ -2147483648) :
    IScalar.inBounds .I32 (x.val.natAbs : Int) := by
  have hb := IScalar.hBounds x
  simp only [IScalarTy.numBits, IScalar.inBounds, Nat.reduceSub, Int.reducePow] at hb ⊢
  omega

theorem i16_abs_inBounds (x : Std.I16) (h : x.val ≠ -32768) :
    IScalar.inBounds .I16 (x.val.natAbs : Int) := by
  have hb := IScalar.hBounds x
  simp only [IScalarTy.numBits, IScalar.inBounds, Nat.reduceSub, Int.reducePow] at hb ⊢
  omega

/-! ## `trailing_zeros` and `count_ones` -/

/-- `trailing_zeros` of a non-zero word: the lowest set bit is at index `bvTrailingZeros x`. -/
theorem bvTrailingZeros_spec {w : Nat} (x : BitVec w) (h : x ≠ 0) :
    bvTrailingZeros x < w ∧ x.getLsbD (bvTrailingZeros x) = true ∧
      ∀ i, i < bvTrailingZeros x → x.getLsbD i = false := by
  have hex : ∃ i, i < w ∧ x.getLsbD i = true := by
    by_contra hc
    simp only [not_exists, not_and] at hc
    replace hc : ∀ i, i < w → x.getLsbD i = false := fun i hi => by simpa using hc i hi
    apply h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hc i hi]
  obtain ⟨i, hi, hx⟩ := hex
  have hfind : ((List.range w).find? (fun i => x.getLsbD i)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨i, List.mem_range.2 hi, by simpa using hx⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hfind
  have hjp := List.find?_some hj
  have hjm := List.mem_of_find?_eq_some hj
  have hjw := List.mem_range.1 hjm
  have hjeq : bvTrailingZeros x = j := by simp [bvTrailingZeros, hj]
  refine ⟨hjeq ▸ hjw, hjeq ▸ by simpa using hjp, fun k hk => ?_⟩
  rw [hjeq] at hk
  have := List.find?_eq_some_iff_getElem.1 hj
  obtain ⟨_, m, hm, hmj, hbefore⟩ := this
  have hmj' : m = j := by simpa using hmj
  have := hbefore k (by omega)
  simpa using this

/-- `trailing_zeros` of zero is the bit width. -/
theorem bvTrailingZeros_zero (w : Nat) : bvTrailingZeros (0 : BitVec w) = w := by
  unfold bvTrailingZeros
  rw [List.find?_eq_none.2 (by simp)]
  rfl

/-- `u64::trailing_zeros` as in Rust: returns an index below 64, the lowest set bit, for `x ≠ 0`;
returns 64 for `0`. -/
theorem u64_trailing_zeros_spec (x : Std.U64) :
    ∃ n, core.num.U64.trailing_zeros x = ok n ∧
      (x.val ≠ 0 → n.val < 64 ∧ x.bv.getLsbD n.val = true ∧ ∀ i, i < n.val → x.bv.getLsbD i = false) ∧
      (x.val = 0 → n.val = 64) := by
  refine ⟨_, rfl, fun h => ?_, fun h => ?_⟩
  · have hne : x.bv ≠ 0 := by
      intro h0; apply h; simp [UScalar.val, h0]
    obtain ⟨h1, h2, h3⟩ := bvTrailingZeros_spec x.bv hne
    have hlt : bvTrailingZeros x.bv < 2^32 := lt_of_lt_of_le h1 (by norm_num)
    have e : (BitVec.ofNat 32 (bvTrailingZeros x.bv)).toNat = bvTrailingZeros x.bv := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have e' : (⟨BitVec.ofNat 32 (bvTrailingZeros x.bv)⟩ : Std.U32).val = bvTrailingZeros x.bv := e
    rw [e']
    exact ⟨h1, h2, h3⟩
  · have h0 : x.bv = 0 := by
      have : x.bv.toNat = 0 := h
      exact BitVec.eq_of_toNat_eq (by simpa using this)
    show (BitVec.ofNat 32 (bvTrailingZeros x.bv)).toNat = 64
    rw [h0, bvTrailingZeros_zero]; rfl

/-- `count_ones` counts the set bits (at most the bit width). -/
theorem bvCountOnes_le {w : Nat} (x : BitVec w) : bvCountOnes x ≤ w := by
  unfold bvCountOnes
  calc _ ≤ (List.range w).length := List.length_filter_le _ _
    _ = w := List.length_range

theorem u64_count_ones_spec (x : Std.U64) :
    ∃ n, core.num.U64.count_ones x = ok n ∧ n.val = ((List.range 64).filter (fun i => x.bv.getLsbD i)).length := by
  refine ⟨_, rfl, ?_⟩
  have := bvCountOnes_le x.bv
  have hlt : bvCountOnes x.bv < 2^32 := lt_of_le_of_lt (this.trans (le_refl _)) (by norm_num)
  show (BitVec.ofNat 32 (bvCountOnes x.bv)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rfl

/-! ## `Vec::clear` and `panic_bounds_check` -/

theorem vec_clear_spec {T : Type} (v : alloc.vec.Vec T) :
    ∃ v', alloc.vec.Vec.clear Unit v = ok v' ∧ v'.val = [] := by
  exact ⟨_, rfl, rfl⟩

theorem panic_bounds_check_fails (i n : Std.Usize) :
    core.panicking.panic_bounds_check i n = fail .panic := rfl

end U2rs.StdSpecs
