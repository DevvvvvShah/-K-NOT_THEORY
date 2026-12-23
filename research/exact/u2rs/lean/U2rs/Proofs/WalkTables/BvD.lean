import U2rs.Proofs.WalkTables.BvHelpers

/-! # `prep_d`: one lane of `d_chunk`, the lane loop, `d_row`, and the table -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

set_option maxHeartbeats 8000000

namespace U2rs.WalkTables

def gI (h : Bool) : Std.I16 := if h then 1#i16 else 0#i16

def cb (b : Bool) : Std.I16 := IScalar.cast_fromBool .I16 b

def chain6 (a0 a1 a2 a3 a4 a5 g0 g1 g2 g3 g4 g5 : Std.I16) : Std.I16 :=
  ((((((a0 &&& g0) ||| (a1 &&& g1)) ||| (a2 &&& g2)) ||| (a3 &&& g3)) ||| (a4 &&& g4)) ||| (a5 &&& g5))

theorem chain6_eq : ∀ p0 p1 p2 p3 p4 p5 h0 h1 h2 h3 h4 h5 : Bool,
    chain6 (cb p0) (cb p1) (cb p2) (cb p3) (cb p4) (cb p5) (gI h0) (gI h1) (gI h2) (gI h3) (gI h4) (gI h5) =
      gI ((p0 && h0) || (p1 && h1) || (p2 && h2) || (p3 && h3) || (p4 && h4) || (p5 && h5)) := by
  decide +kernel

theorem and_xor_gI : ∀ e x : Bool, ((gI e &&& gI x) ^^^ 1#i16) = gI (!(e && x)) := by decide +kernel

theorem gI_of01 {x : Std.I16} (h : x = 0#i16 ∨ x = 1#i16) : gI (decide (x = 1#i16)) = x := by
  rcases h with rfl | rfl <;> decide

theorem cb_val (b : Bool) : (cb b).val = b.toInt := IScalar.cast_fromBool_val_eq .I16 b

theorem gI_val (b : Bool) : (gI b).val = b.toInt := by cases b <;> rfl

theorem i16_abs_step (x : Std.I16) (h : x.val ≠ -32768) :
    core.num.I16.abs x ⦃ y => y.val = |x.val| ⦄ := by
  obtain ⟨y, hy, hv⟩ := (StdSpecs.i16_abs_spec x).1 (StdSpecs.i16_abs_inBounds x h)
  rw [hy]; exact (WP.spec_ok y).mpr hv

def fget (fj : Array Std.I16 6#usize) (k : Nat) (hk : k < 6) : Std.I16 :=
  fj.val[k]'(by rw [Std.Array.length_eq]; exact hk)

def aget3 (a3 : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize) (d c l : Nat)
    (hd : d < 6) (hc : c < 4) (hl : l < 16) : Std.I16 :=
  ((a3.val[d]'(by rw [Std.Array.length_eq]; exact hd)).val[c]'(by rw [Std.Array.length_eq]; exact hc)).val[l]'
    (by rw [Std.Array.length_eq]; exact hl)

theorem fget_eq (fj : Array Std.I16 6#usize) (k : Nat) (hk : k < 6) : fget fj k hk = fj.val[k]! :=
  (U2rs.gb _ _ _).symm

theorem aget3_eq (a3 : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize) (d c l : Nat)
    (hd : d < 6) (hc : c < 4) (hl : l < 16) : aget3 a3 d c l hd hc hl = ((a3.val[d]!).val[c]!).val[l]! := by
  unfold aget3
  rw [U2rs.gb a3.val d (by rw [Std.Array.length_eq]; exact hd),
    U2rs.gb (a3.val[d]'(by rw [Std.Array.length_eq]; exact hd)).val c (by rw [Std.Array.length_eq]; exact hc),
    U2rs.gb ((a3.val[d]'(by rw [Std.Array.length_eq]; exact hd)).val[c]'(by rw [Std.Array.length_eq]; exact hc)).val l
      (by rw [Std.Array.length_eq]; exact hl)]

theorem fj_ck (fj : Array Std.I16 6#usize) (hf : ∀ d < 6, (fj.val[d]!) = 0#i16 ∨ (fj.val[d]!) = 1#i16)
    (d : Nat) (hd : d < 6) :
    (fj.val[d]'(by rw [Std.Array.length_eq]; exact hd)) = 0#i16 ∨
      (fj.val[d]'(by rw [Std.Array.length_eq]; exact hd)) = 1#i16 := by
  have h := hf d hd
  rwa [U2rs.gb _ _ (by rw [Std.Array.length_eq]; exact hd)] at h

theorem flag_ck {N : Nat} (a3 : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize)
    (hf3 : ∀ d < 6, ∀ c' < N, ∀ l' < 16,
      (((a3.val[d]!).val[c']!).val[l']!) = 0#i16 ∨ (((a3.val[d]!).val[c']!).val[l']!) = 1#i16)
    (d c l : Nat) (hd : d < 6) (hc : c < 4) (hcN : c < N) (hl : l < 16) :
    (((a3.val[d]'(by rw [Std.Array.length_eq]; exact hd)).val[c]'(by rw [Std.Array.length_eq]; exact hc)).val[l]'
        (by rw [Std.Array.length_eq]; exact hl)) = 0#i16 ∨
    (((a3.val[d]'(by rw [Std.Array.length_eq]; exact hd)).val[c]'(by rw [Std.Array.length_eq]; exact hc)).val[l]'
        (by rw [Std.Array.length_eq]; exact hl)) = 1#i16 := by
  have h := hf3 d hd c hcN l hl
  rwa [U2rs.gb a3.val d (by rw [Std.Array.length_eq]; exact hd),
    U2rs.gb (a3.val[d]'(by rw [Std.Array.length_eq]; exact hd)).val c (by rw [Std.Array.length_eq]; exact hc),
    U2rs.gb ((a3.val[d]'(by rw [Std.Array.length_eq]; exact hd)).val[c]'(by rw [Std.Array.length_eq]; exact hc)).val l
      (by rw [Std.Array.length_eq]; exact hl)] at h

theorem gt0_iff (x : Std.I16) : decide (x > 0#i16) = decide (0 < x.val) := by
  by_cases h : 0 < x.val
  · have : x > 0#i16 := by scalar_tac
    simp [h, this]
  · have : ¬ x > 0#i16 := by scalar_tac
    simp [h, this]

theorem lt0_iff (x : Std.I16) : decide (x < 0#i16) = decide (x.val < 0) := by
  by_cases h : x.val < 0
  · have : x < 0#i16 := by scalar_tac
    simp [h, this]
  · have : ¬ x < 0#i16 := by scalar_tac
    simp [h, this]

theorem gt0_prop (x : Std.I16) : x > 0#i16 ↔ 0 < x.val := by
  constructor <;> intro h <;> scalar_tac

theorem lt0_prop (x : Std.I16) : x < 0#i16 ↔ x.val < 0 := by
  constructor <;> intro h <;> scalar_tac

theorem and_gI : ∀ e x : Bool, (gI e &&& gI x) = gI (e && x) := by decide +kernel

section
attribute [local step] i16_abs_step

/-- the arithmetic tail of one lane of `d_chunk` -/
theorem lane_tail (out : Array Std.I16 16#usize) (l : Std.Usize) (hl : l.val < 16)
    (dx dy dz ok_e ok_x : Std.I16) (E X : Bool)
    (hdx : -2000 ≤ dx.val ∧ dx.val ≤ 2000) (hdy : -2000 ≤ dy.val ∧ dy.val ≤ 2000)
    (hdz : -2000 ≤ dz.val ∧ dz.val ≤ 2000)
    (hoke : ok_e = gI E) (hokx : ok_x = gI X) :
    (do
      let i47 ← core.num.I16.abs dx
      let i48 ← core.num.I16.abs dy
      let i49 ← i47 + i48
      let i50 ← core.num.I16.abs dz
      let i51 ← i49 + i50
      let i52 ← lift (ok_e &&& ok_x)
      let i53 ← lift (i52 ^^^ 1#i16)
      let i54 ← 2#i16 * i53
      let i55 ← i51 + i54
      let a19 ← out.update l i55
      let l1 ← l + 1#usize
      ok (cont (a19, l1)) : Result (ControlFlow ((Array Std.I16 16#usize) × Std.Usize) (Array Std.I16 16#usize))) ⦃
      cf => ∃ v l1, l1.val = l.val + 1 ∧ cf = ControlFlow.cont (out.set l v, l1) ∧
        v.val = |dx.val| + |dy.val| + |dz.val| + (if (E && X) = true then 0 else 2) ⦄ := by
  have h52 : (ok_e &&& ok_x) = gI (E && X) := by rw [hoke, hokx]; exact and_gI E X
  have h53 : ((ok_e &&& ok_x) ^^^ 1#i16) = gI (!(E && X)) := by rw [hoke, hokx]; exact and_xor_gI E X
  have hax : |dx.val| ≤ 2000 := abs_le.2 ⟨by omega, by omega⟩
  have hay : |dy.val| ≤ 2000 := abs_le.2 ⟨by omega, by omega⟩
  have haz : |dz.val| ≤ 2000 := abs_le.2 ⟨by omega, by omega⟩
  have hb : (!(E && X)).toInt = 0 ∨ (!(E && X)).toInt = 1 := by cases (E && X) <;> simp [Bool.toInt]
  step*
  all_goals first
    | (have e52 : i52 = (ok_e &&& ok_x) := IScalar.eq_of_val_eq i52_post
       have e53 : i53 = (i52 ^^^ 1#i16) := IScalar.eq_of_val_eq i53_post
       have hv53 : i53.val = (!(E && X)).toInt := by rw [e53, e52, h53, gI_val]
       first | scalar_tac | skip)
    | scalar_tac
    | skip
  have e52 : i52 = (ok_e &&& ok_x) := IScalar.eq_of_val_eq i52_post
  have e53 : i53 = (i52 ^^^ 1#i16) := IScalar.eq_of_val_eq i53_post
  have hv53 : i53.val = (!(E && X)).toInt := by rw [e53, e52, h53, gI_val]
  refine ⟨i55, l1, l1_post, by rw [a19_post], ?_⟩
  rw [i55_post, i51_post, i49_post, i54_post, hv53, i47_post, i48_post, i50_post]
  cases hEX : (E && X) <;> simp [hEX, Bool.toInt]
end

theorem d_lane_front {N : Nat} (a a1 a2 : Array (Array Std.I16 16#usize) 4#usize)
    (a3 : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize) (c : Std.Usize)
    (xj yj zj : Std.I16) (fj : Array Std.I16 6#usize) (out : Array Std.I16 16#usize) (l : Std.Usize)
    (hc : c.val < 4) (hcN : c.val < N) (hl : l.val < 16)
    (hx : ∀ c' < N, ∀ l' < 16, -1000 ≤ ((a.val[c']!).val[l']!).val ∧ ((a.val[c']!).val[l']!).val ≤ 1000)
    (hy : ∀ c' < N, ∀ l' < 16, -1000 ≤ ((a1.val[c']!).val[l']!).val ∧ ((a1.val[c']!).val[l']!).val ≤ 1000)
    (hz : ∀ c' < N, ∀ l' < 16, -1000 ≤ ((a2.val[c']!).val[l']!).val ∧ ((a2.val[c']!).val[l']!).val ≤ 1000)
    (hxj : -1000 ≤ xj.val ∧ xj.val ≤ 1000) (hyj : -1000 ≤ yj.val ∧ yj.val ≤ 1000)
    (hzj : -1000 ≤ zj.val ∧ zj.val ≤ 1000)
    (hf : ∀ d < 6, (fj.val[d]!) = 0#i16 ∨ (fj.val[d]!) = 1#i16)
    (hf3 : ∀ d < 6, ∀ c' < N, ∀ l' < 16,
      (((a3.val[d]!).val[c']!).val[l']!) = 0#i16 ∨ (((a3.val[d]!).val[c']!).val[l']!) = 1#i16) :
    u2rs.gw3.Search.d_chunk_loop.body a a1 a2 a3 c xj yj zj fj out l ⦃ cf =>
      ∃ v l1, l1.val = l.val + 1 ∧ cf = ControlFlow.cont (out.set l v, l1) ∧
        v.val = |((a.val[c.val]!).val[l.val]!).val - xj.val| + |((a1.val[c.val]!).val[l.val]!).val - yj.val| +
          |((a2.val[c.val]!).val[l.val]!).val - zj.val| +
          (if ((0 < ((a.val[c.val]!).val[l.val]!).val - xj.val ∧ fj.val[0]! = 1#i16) ∨
              (((a.val[c.val]!).val[l.val]!).val - xj.val < 0 ∧ fj.val[1]! = 1#i16) ∨
              (0 < ((a1.val[c.val]!).val[l.val]!).val - yj.val ∧ fj.val[2]! = 1#i16) ∨
              (((a1.val[c.val]!).val[l.val]!).val - yj.val < 0 ∧ fj.val[3]! = 1#i16) ∨
              (0 < ((a2.val[c.val]!).val[l.val]!).val - zj.val ∧ fj.val[4]! = 1#i16) ∨
              (((a2.val[c.val]!).val[l.val]!).val - zj.val < 0 ∧ fj.val[5]! = 1#i16)) ∧
            ((((a.val[c.val]!).val[l.val]!).val - xj.val < 0 ∧ ((a3.val[0]!).val[c.val]!).val[l.val]! = 1#i16) ∨
              (0 < ((a.val[c.val]!).val[l.val]!).val - xj.val ∧ ((a3.val[1]!).val[c.val]!).val[l.val]! = 1#i16) ∨
              (((a1.val[c.val]!).val[l.val]!).val - yj.val < 0 ∧ ((a3.val[2]!).val[c.val]!).val[l.val]! = 1#i16) ∨
              (0 < ((a1.val[c.val]!).val[l.val]!).val - yj.val ∧ ((a3.val[3]!).val[c.val]!).val[l.val]! = 1#i16) ∨
              (((a2.val[c.val]!).val[l.val]!).val - zj.val < 0 ∧ ((a3.val[4]!).val[c.val]!).val[l.val]! = 1#i16) ∨
              (0 < ((a2.val[c.val]!).val[l.val]!).val - zj.val ∧ ((a3.val[5]!).val[c.val]!).val[l.val]! = 1#i16))
           then 0 else 2) ⦄ := by
  unfold u2rs.gw3.Search.d_chunk_loop.body
  have hlt : l < 16#usize := hl
  simp only [hlt, ite_true]
  have h1 : c.val < a.val.length := by rw [Std.Array.length_eq]; exact hc
  have hh1 : c.val < a1.val.length := by rw [Std.Array.length_eq]; exact hc
  have hh2 : c.val < a2.val.length := by rw [Std.Array.length_eq]; exact hc
  have bx := hx c.val hcN l.val hl
  have by' := hy c.val hcN l.val hl
  have bz := hz c.val hcN l.val hl
  rw [U2rs.gb _ _ h1, U2rs.gb _ _ (by rw [Std.Array.length_eq]; exact hl)] at bx
  rw [U2rs.gb _ _ hh1, U2rs.gb _ _ (by rw [Std.Array.length_eq]; exact hl)] at by'
  rw [U2rs.gb _ _ hh2, U2rs.gb _ _ (by rw [Std.Array.length_eq]; exact hl)] at bz
  step*
  all_goals first
    | (subst a4_post i_post; scalar_tac)
    | (
    have hdxv : dx.val = ((a.val[c.val]!).val[l.val]!).val - xj.val := by
      rw [dx_post, i_post, a4_post, U2rs.gb _ _ h1, U2rs.gb _ _ (by rw [Std.Array.length_eq]; exact hl)]
    have hdyv : dy.val = ((a1.val[c.val]!).val[l.val]!).val - yj.val := by
      rw [dy_post, i1_post, a5_post, U2rs.gb _ _ hh1, U2rs.gb _ _ (by rw [Std.Array.length_eq]; exact hl)]
    have hdzv : dz.val = ((a2.val[c.val]!).val[l.val]!).val - zj.val := by
      rw [dz_post, i2_post, a6_post, U2rs.gb _ _ hh2, U2rs.gb _ _ (by rw [Std.Array.length_eq]; exact hl)]
    have e3 : i3 = cb (decide (dx > 0#i16)) := IScalar.eq_of_val_eq (by rw [i3_post, cb_val])
    have e6 : i6 = cb (decide (dx < 0#i16)) := IScalar.eq_of_val_eq (by rw [i6_post, cb_val])
    have e10 : i10 = cb (decide (dy > 0#i16)) := IScalar.eq_of_val_eq (by rw [i10_post, cb_val])
    have e14 : i14 = cb (decide (dy < 0#i16)) := IScalar.eq_of_val_eq (by rw [i14_post, cb_val])
    have e18 : i18 = cb (decide (dz > 0#i16)) := IScalar.eq_of_val_eq (by rw [i18_post, cb_val])
    have e22 : i22 = cb (decide (dz < 0#i16)) := IScalar.eq_of_val_eq (by rw [i22_post, cb_val])
    have e25 : i25 = cb (decide (dx < 0#i16)) := IScalar.eq_of_val_eq (by rw [i25_post, cb_val])
    have e28 : i28 = cb (decide (dx > 0#i16)) := IScalar.eq_of_val_eq (by rw [i28_post, cb_val])
    have e32 : i32 = cb (decide (dy < 0#i16)) := IScalar.eq_of_val_eq (by rw [i32_post, cb_val])
    have e36 : i36 = cb (decide (dy > 0#i16)) := IScalar.eq_of_val_eq (by rw [i36_post, cb_val])
    have e40 : i40 = cb (decide (dz < 0#i16)) := IScalar.eq_of_val_eq (by rw [i40_post, cb_val])
    have e44 : i44 = cb (decide (dz > 0#i16)) := IScalar.eq_of_val_eq (by rw [i44_post, cb_val])
    have e5 : i5 = (i3 &&& i4) := IScalar.eq_of_val_eq i5_post
    have e8 : i8 = (i6 &&& i7) := IScalar.eq_of_val_eq i8_post
    have e12 : i12 = (i10 &&& i11) := IScalar.eq_of_val_eq i12_post
    have e16 : i16 = (i14 &&& i15) := IScalar.eq_of_val_eq i16_post
    have e20 : i20 = (i18 &&& i19) := IScalar.eq_of_val_eq i20_post
    have e24 : i24 = (i22 &&& i23) := IScalar.eq_of_val_eq i24_post
    have e27 : i27 = (i25 &&& i26) := IScalar.eq_of_val_eq i27_post
    have e30 : i30 = (i28 &&& i29) := IScalar.eq_of_val_eq i30_post
    have e34 : i34 = (i32 &&& i33) := IScalar.eq_of_val_eq i34_post
    have e38 : i38 = (i36 &&& i37) := IScalar.eq_of_val_eq i38_post
    have e42 : i42 = (i40 &&& i41) := IScalar.eq_of_val_eq i42_post
    have e46 : i46 = (i44 &&& i45) := IScalar.eq_of_val_eq i46_post
    have e9 : i9 = (i5 ||| i8) := IScalar.eq_of_val_eq i9_post
    have e13 : i13 = (i9 ||| i12) := IScalar.eq_of_val_eq i13_post
    have e17 : i17 = (i13 ||| i16) := IScalar.eq_of_val_eq i17_post
    have e21 : i21 = (i17 ||| i20) := IScalar.eq_of_val_eq i21_post
    have e31 : i31 = (i27 ||| i30) := IScalar.eq_of_val_eq i31_post
    have e35 : i35 = (i31 ||| i34) := IScalar.eq_of_val_eq i35_post
    have e39 : i39 = (i35 ||| i38) := IScalar.eq_of_val_eq i39_post
    have e43 : i43 = (i39 ||| i42) := IScalar.eq_of_val_eq i43_post
    have eok_e : ok_e = (i21 ||| i24) := IScalar.eq_of_val_eq ok_e_post
    have eok_x : ok_x = (i43 ||| i46) := IScalar.eq_of_val_eq ok_x_post
    have hF0 : fget fj 0 (by decide) = 0#i16 ∨ fget fj 0 (by decide) = 1#i16 := fj_ck fj hf 0 (by decide); have hF1 : fget fj 1 (by decide) = 0#i16 ∨ fget fj 1 (by decide) = 1#i16 := fj_ck fj hf 1 (by decide)
    have hF2 : fget fj 2 (by decide) = 0#i16 ∨ fget fj 2 (by decide) = 1#i16 := fj_ck fj hf 2 (by decide); have hF3 : fget fj 3 (by decide) = 0#i16 ∨ fget fj 3 (by decide) = 1#i16 := fj_ck fj hf 3 (by decide)
    have hF4 : fget fj 4 (by decide) = 0#i16 ∨ fget fj 4 (by decide) = 1#i16 := fj_ck fj hf 4 (by decide); have hF5 : fget fj 5 (by decide) = 0#i16 ∨ fget fj 5 (by decide) = 1#i16 := fj_ck fj hf 5 (by decide)
    have hG0 : aget3 a3 0 c.val l.val (by decide) hc hl = 0#i16 ∨ aget3 a3 0 c.val l.val (by decide) hc hl = 1#i16 := flag_ck a3 hf3 0 c.val l.val (by decide) hc hcN hl
    have hG1 : aget3 a3 1 c.val l.val (by decide) hc hl = 0#i16 ∨ aget3 a3 1 c.val l.val (by decide) hc hl = 1#i16 := flag_ck a3 hf3 1 c.val l.val (by decide) hc hcN hl
    have hG2 : aget3 a3 2 c.val l.val (by decide) hc hl = 0#i16 ∨ aget3 a3 2 c.val l.val (by decide) hc hl = 1#i16 := flag_ck a3 hf3 2 c.val l.val (by decide) hc hcN hl
    have hG3 : aget3 a3 3 c.val l.val (by decide) hc hl = 0#i16 ∨ aget3 a3 3 c.val l.val (by decide) hc hl = 1#i16 := flag_ck a3 hf3 3 c.val l.val (by decide) hc hcN hl
    have hG4 : aget3 a3 4 c.val l.val (by decide) hc hl = 0#i16 ∨ aget3 a3 4 c.val l.val (by decide) hc hl = 1#i16 := flag_ck a3 hf3 4 c.val l.val (by decide) hc hcN hl
    have hG5 : aget3 a3 5 c.val l.val (by decide) hc hl = 0#i16 ∨ aget3 a3 5 c.val l.val (by decide) hc hl = 1#i16 := flag_ck a3 hf3 5 c.val l.val (by decide) hc hcN hl
    subst e3 e6 e10 e14 e18 e22 e25 e28 e32 e36 e40 e44 e5 e8 e12 e16 e20 e24 e27 e30 e34 e38 e42 e46 e9 e13 e17 e21 e31 e35 e39 e43
    subst a7_post a9_post a11_post a13_post a15_post a17_post
    subst a8_post a10_post a12_post a14_post a16_post a18_post
    subst i4_post i7_post i11_post i15_post i19_post i23_post
    subst i26_post i29_post i33_post i37_post i41_post i45_post
    have hoke : ok_e = gI ((decide (dx>0#i16) && decide (fget fj 0 (by decide) = 1#i16)) || (decide (dx<0#i16) && decide (fget fj 1 (by decide) = 1#i16)) || (decide (dy>0#i16) && decide (fget fj 2 (by decide) = 1#i16)) || (decide (dy<0#i16) && decide (fget fj 3 (by decide) = 1#i16)) || (decide (dz>0#i16) && decide (fget fj 4 (by decide) = 1#i16)) || (decide (dz<0#i16) && decide (fget fj 5 (by decide) = 1#i16))) := by
      have h := chain6_eq (decide (dx>0#i16)) (decide (dx<0#i16)) (decide (dy>0#i16)) (decide (dy<0#i16)) (decide (dz>0#i16)) (decide (dz<0#i16)) (decide (fget fj 0 (by decide) = 1#i16)) (decide (fget fj 1 (by decide) = 1#i16)) (decide (fget fj 2 (by decide) = 1#i16)) (decide (fget fj 3 (by decide) = 1#i16)) (decide (fget fj 4 (by decide) = 1#i16)) (decide (fget fj 5 (by decide) = 1#i16))
      rw [gI_of01 hF0, gI_of01 hF1, gI_of01 hF2, gI_of01 hF3, gI_of01 hF4, gI_of01 hF5] at h
      exact eok_e.trans h
    have hokx : ok_x = gI ((decide (dx<0#i16) && decide (aget3 a3 0 c.val l.val (by decide) hc hl = 1#i16)) || (decide (dx>0#i16) && decide (aget3 a3 1 c.val l.val (by decide) hc hl = 1#i16)) || (decide (dy<0#i16) && decide (aget3 a3 2 c.val l.val (by decide) hc hl = 1#i16)) || (decide (dy>0#i16) && decide (aget3 a3 3 c.val l.val (by decide) hc hl = 1#i16)) || (decide (dz<0#i16) && decide (aget3 a3 4 c.val l.val (by decide) hc hl = 1#i16)) || (decide (dz>0#i16) && decide (aget3 a3 5 c.val l.val (by decide) hc hl = 1#i16))) := by
      have h := chain6_eq (decide (dx<0#i16)) (decide (dx>0#i16)) (decide (dy<0#i16)) (decide (dy>0#i16)) (decide (dz<0#i16)) (decide (dz>0#i16)) (decide (aget3 a3 0 c.val l.val (by decide) hc hl = 1#i16)) (decide (aget3 a3 1 c.val l.val (by decide) hc hl = 1#i16)) (decide (aget3 a3 2 c.val l.val (by decide) hc hl = 1#i16)) (decide (aget3 a3 3 c.val l.val (by decide) hc hl = 1#i16)) (decide (aget3 a3 4 c.val l.val (by decide) hc hl = 1#i16)) (decide (aget3 a3 5 c.val l.val (by decide) hc hl = 1#i16))
      rw [gI_of01 hG0, gI_of01 hG1, gI_of01 hG2, gI_of01 hG3, gI_of01 hG4, gI_of01 hG5] at h
      exact eok_x.trans h
    have bx' := hx c.val hcN l.val hl
    have by'' := hy c.val hcN l.val hl
    have bz' := hz c.val hcN l.val hl
    have hdxb : -2000 ≤ dx.val ∧ dx.val ≤ 2000 := by rw [hdxv]; omega
    have hdyb : -2000 ≤ dy.val ∧ dy.val ≤ 2000 := by rw [hdyv]; omega
    have hdzb : -2000 ≤ dz.val ∧ dz.val ≤ 2000 := by rw [hdzv]; omega
    refine WP.spec_mono (lane_tail out l hl dx dy dz ok_e ok_x _ _ hdxb hdyb hdzb hoke hokx) ?_
    rintro cf ⟨v, l1', h1, h2, h3⟩
    refine ⟨v, l1', h1, h2, ?_⟩
    rw [h3, hdxv, hdyv, hdzv]
    congr 1
    apply if_congr _ rfl rfl
    simp only [fget_eq, aget3_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      gt0_prop, lt0_prop, hdxv, hdyv, hdzv, or_assoc])

/-- the value `d_chunk` writes in lane `l` of chunk `c` -/
def dVal (a a1 a2 : Array (Array Std.I16 16#usize) 4#usize)
    (a3 : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize)
    (xj yj zj : Std.I16) (fj : Array Std.I16 6#usize) (c l : Nat) : Int :=
  |((a.val[c]!).val[l]!).val - xj.val| + |((a1.val[c]!).val[l]!).val - yj.val| +
    |((a2.val[c]!).val[l]!).val - zj.val| +
    (if ((0 < ((a.val[c]!).val[l]!).val - xj.val ∧ fj.val[0]! = 1#i16) ∨
        (((a.val[c]!).val[l]!).val - xj.val < 0 ∧ fj.val[1]! = 1#i16) ∨
        (0 < ((a1.val[c]!).val[l]!).val - yj.val ∧ fj.val[2]! = 1#i16) ∨
        (((a1.val[c]!).val[l]!).val - yj.val < 0 ∧ fj.val[3]! = 1#i16) ∨
        (0 < ((a2.val[c]!).val[l]!).val - zj.val ∧ fj.val[4]! = 1#i16) ∨
        (((a2.val[c]!).val[l]!).val - zj.val < 0 ∧ fj.val[5]! = 1#i16)) ∧
      ((((a.val[c]!).val[l]!).val - xj.val < 0 ∧ ((a3.val[0]!).val[c]!).val[l]! = 1#i16) ∨
        (0 < ((a.val[c]!).val[l]!).val - xj.val ∧ ((a3.val[1]!).val[c]!).val[l]! = 1#i16) ∨
        (((a1.val[c]!).val[l]!).val - yj.val < 0 ∧ ((a3.val[2]!).val[c]!).val[l]! = 1#i16) ∨
        (0 < ((a1.val[c]!).val[l]!).val - yj.val ∧ ((a3.val[3]!).val[c]!).val[l]! = 1#i16) ∨
        (((a2.val[c]!).val[l]!).val - zj.val < 0 ∧ ((a3.val[4]!).val[c]!).val[l]! = 1#i16) ∨
        (0 < ((a2.val[c]!).val[l]!).val - zj.val ∧ ((a3.val[5]!).val[c]!).val[l]! = 1#i16))
     then 0 else 2)

/-- **`d_chunk_loop`** never fails, and after the 16 lanes lane `l` holds `dVal` -/
theorem d_chunk_loop_wp {N : Nat} (a a1 a2 : Array (Array Std.I16 16#usize) 4#usize)
    (a3 : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize) (c : Std.Usize)
    (xj yj zj : Std.I16) (fj : Array Std.I16 6#usize) (out : Array Std.I16 16#usize)
    (hc : c.val < 4) (hcN : c.val < N)
    (hx : ∀ c' < N, ∀ l' < 16, -1000 ≤ ((a.val[c']!).val[l']!).val ∧ ((a.val[c']!).val[l']!).val ≤ 1000)
    (hy : ∀ c' < N, ∀ l' < 16, -1000 ≤ ((a1.val[c']!).val[l']!).val ∧ ((a1.val[c']!).val[l']!).val ≤ 1000)
    (hz : ∀ c' < N, ∀ l' < 16, -1000 ≤ ((a2.val[c']!).val[l']!).val ∧ ((a2.val[c']!).val[l']!).val ≤ 1000)
    (hxj : -1000 ≤ xj.val ∧ xj.val ≤ 1000) (hyj : -1000 ≤ yj.val ∧ yj.val ≤ 1000)
    (hzj : -1000 ≤ zj.val ∧ zj.val ≤ 1000)
    (hf : ∀ d < 6, (fj.val[d]!) = 0#i16 ∨ (fj.val[d]!) = 1#i16)
    (hf3 : ∀ d < 6, ∀ c' < N, ∀ l' < 16,
      (((a3.val[d]!).val[c']!).val[l']!) = 0#i16 ∨ (((a3.val[d]!).val[c']!).val[l']!) = 1#i16) :
    u2rs.gw3.Search.d_chunk_loop a a1 a2 a3 c xj yj zj fj out 0#usize ⦃ res =>
      ∀ l < 16, (res.val[l]!).val = dVal a a1 a2 a3 xj yj zj fj c.val l ⦄ := by
  unfold u2rs.gw3.Search.d_chunk_loop
  refine loop.spec_decr_nat (fun p => 16 - p.2.val)
    (fun p => p.2.val ≤ 16 ∧ ∀ l, l < p.2.val → (p.1.val[l]!).val = dVal a a1 a2 a3 xj yj zj fj c.val l)
    (fun r => ∀ l < 16, (r.val[l]!).val = dVal a a1 a2 a3 xj yj zj fj c.val l)
    (fun p => u2rs.gw3.Search.d_chunk_loop.body a a1 a2 a3 c xj yj zj fj p.1 p.2) (out, 0#usize) ?_
    ⟨by show (0#usize).val ≤ 16; simp, fun l hl => absurd hl (by show ¬ l < (0#usize).val; simp)⟩
  rintro ⟨o, l⟩ ⟨hle, hinv⟩
  dsimp only at hle hinv ⊢
  by_cases hl : l.val < 16
  · refine WP.spec_mono (d_lane_front a a1 a2 a3 c xj yj zj fj o l hc hcN hl hx hy hz hxj hyj hzj hf hf3) ?_
    rintro cf ⟨v, l1, hl1, hcf, hv⟩
    subst hcf
    dsimp only
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    intro l'' hl''
    have hl'' : l'' < l.val + 1 := by omega
    by_cases heq : l'' = l.val
    · subst heq
      simp only [Std.Array.set_val_eq]
      rw [U2rs.gs_self _ _ _ (by rw [Std.Array.length_eq]; exact hl)]
      exact hv
    · simp only [Std.Array.set_val_eq]
      rw [U2rs.gs_ne _ _ _ _ heq]
      exact hinv l'' (by omega)
  · have hlt : ¬ l < 16#usize := fun h' => hl h'
    unfold u2rs.gw3.Search.d_chunk_loop.body
    simp only [hlt, ite_false]
    rw [WP.spec_ok]
    intro l' hl'
    have hl2 : ¬ l.val < 16 := hl
    exact hinv l' (by omega)

/-- the six direction flags of site `j`, as `d_chunk` gathers them -/
def fjArr (a3 : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize) (i k : Nat) : Array Std.I16 6#usize :=
  Array.make 6#usize [ ((a3.val[0]!).val[i]!).val[k]!, ((a3.val[1]!).val[i]!).val[k]!,
    ((a3.val[2]!).val[i]!).val[k]!, ((a3.val[3]!).val[i]!).val[k]!,
    ((a3.val[4]!).val[i]!).val[k]!, ((a3.val[5]!).val[i]!).val[k]! ]

/-- **`d_chunk`**: the 16 distance lanes of row `j`, chunk `c` -/
theorem d_chunk_wp {N : Nat} (self : u2rs.search.Search) (j c : Std.Usize) (hj : j.val < 64) (hjN : j.val / 16 < N) (hc : c.val < 4) (hcN : c.val < N)
    (hx : ∀ c' < N, ∀ l' < 16, -1000 ≤ ((self.gw.w_x.val[c']!).val[l']!).val ∧
      ((self.gw.w_x.val[c']!).val[l']!).val ≤ 1000)
    (hy : ∀ c' < N, ∀ l' < 16, -1000 ≤ ((self.gw.w_y.val[c']!).val[l']!).val ∧
      ((self.gw.w_y.val[c']!).val[l']!).val ≤ 1000)
    (hz : ∀ c' < N, ∀ l' < 16, -1000 ≤ ((self.gw.w_z.val[c']!).val[l']!).val ∧
      ((self.gw.w_z.val[c']!).val[l']!).val ≤ 1000)
    (hf3 : ∀ d < 6, ∀ c' < N, ∀ l' < 16,
      (((self.gw.w_f.val[d]!).val[c']!).val[l']!) = 0#i16 ∨ (((self.gw.w_f.val[d]!).val[c']!).val[l']!) = 1#i16) :
    u2rs.gw3.Search.d_chunk self j c ⦃ r =>
      ∀ l < 16, (r.val[l]!).val = dVal self.gw.w_x self.gw.w_y self.gw.w_z self.gw.w_f
        ((self.gw.w_x.val[j.val / 16]!).val[j.val % 16]!) ((self.gw.w_y.val[j.val / 16]!).val[j.val % 16]!)
        ((self.gw.w_z.val[j.val / 16]!).val[j.val % 16]!) (fjArr self.gw.w_f (j.val / 16) (j.val % 16)) c.val l ⦄ := by
  unfold u2rs.gw3.Search.d_chunk
  step*
  all_goals try (cases System.Platform.numBits_eq with
    | inl h => simp [UScalarTy.numBits, h]
    | inr h => simp [UScalarTy.numBits, h])
  have hiv : i.val = j.val / 16 := by rw [i_post, Nat.shiftRight_eq_div_pow]
  have hq : j.val / 16 < 4 := by omega
  have hr : j.val % 16 < 16 := by omega
  have e1 : i1.val = j.val % 16 := by rw [i1_post, usize_and_15_val]
  have e2 : i2.val = j.val % 16 := by rw [i2_post, usize_and_15_val]
  have e3 : i3.val = j.val % 16 := by rw [i3_post, usize_and_15_val]
  have e4 : i4.val = j.val % 16 := by rw [i4_post, usize_and_15_val]
  have e6 : i6.val = j.val % 16 := by rw [i6_post, usize_and_15_val]
  have e8 : i8.val = j.val % 16 := by rw [i8_post, usize_and_15_val]
  have e10 : i10.val = j.val % 16 := by rw [i10_post, usize_and_15_val]
  have e12 : i12.val = j.val % 16 := by rw [i12_post, usize_and_15_val]
  have e14 : i14.val = j.val % 16 := by rw [i14_post, usize_and_15_val]
  have hxj : xj = (self.gw.w_x.val[j.val / 16]!).val[j.val % 16]! := by
    have A := a_post.trans (U2rs.gb _ _ _).symm
    have B := xj_post.trans (U2rs.gb _ _ _).symm
    rw [B, A, hiv, e1]
  have hyj : yj = (self.gw.w_y.val[j.val / 16]!).val[j.val % 16]! := by
    have A := a1_post.trans (U2rs.gb _ _ _).symm
    have B := yj_post.trans (U2rs.gb _ _ _).symm
    rw [B, A, hiv, e2]
  have hzj : zj = (self.gw.w_z.val[j.val / 16]!).val[j.val % 16]! := by
    have A := a2_post.trans (U2rs.gb _ _ _).symm
    have B := zj_post.trans (U2rs.gb _ _ _).symm
    rw [B, A, hiv, e3]
  have hi5 : i5 = ((self.gw.w_f.val[0]!).val[j.val / 16]!).val[j.val % 16]! := by
    have A := a3_post.trans (U2rs.gb _ _ _).symm
    have B := a4_post.trans (U2rs.gb _ _ _).symm
    have C := i5_post.trans (U2rs.gb _ _ _).symm
    rw [C, B, A, hiv, e4]
  have hi7 : i7 = ((self.gw.w_f.val[1]!).val[j.val / 16]!).val[j.val % 16]! := by
    have A := a5_post.trans (U2rs.gb _ _ _).symm
    have B := a6_post.trans (U2rs.gb _ _ _).symm
    have C := i7_post.trans (U2rs.gb _ _ _).symm
    rw [C, B, A, hiv, e6]
  have hi9 : i9 = ((self.gw.w_f.val[2]!).val[j.val / 16]!).val[j.val % 16]! := by
    have A := a7_post.trans (U2rs.gb _ _ _).symm
    have B := a8_post.trans (U2rs.gb _ _ _).symm
    have C := i9_post.trans (U2rs.gb _ _ _).symm
    rw [C, B, A, hiv, e8]
  have hi11 : i11 = ((self.gw.w_f.val[3]!).val[j.val / 16]!).val[j.val % 16]! := by
    have A := a9_post.trans (U2rs.gb _ _ _).symm
    have B := a10_post.trans (U2rs.gb _ _ _).symm
    have C := i11_post.trans (U2rs.gb _ _ _).symm
    rw [C, B, A, hiv, e10]
  have hi13 : i13 = ((self.gw.w_f.val[4]!).val[j.val / 16]!).val[j.val % 16]! := by
    have A := a11_post.trans (U2rs.gb _ _ _).symm
    have B := a12_post.trans (U2rs.gb _ _ _).symm
    have C := i13_post.trans (U2rs.gb _ _ _).symm
    rw [C, B, A, hiv, e12]
  have hi15 : i15 = ((self.gw.w_f.val[5]!).val[j.val / 16]!).val[j.val % 16]! := by
    have A := a13_post.trans (U2rs.gb _ _ _).symm
    have B := a14_post.trans (U2rs.gb _ _ _).symm
    have C := i15_post.trans (U2rs.gb _ _ _).symm
    rw [C, B, A, hiv, e14]
  have hfj : Array.make 6#usize [ i5, i7, i9, i11, i13, i15 ] = fjArr self.gw.w_f (j.val / 16) (j.val % 16) := by
    unfold fjArr
    simp only [hi5, hi7, hi9, hi11, hi13, hi15]
  have hf : ∀ d < 6, ((fjArr self.gw.w_f (j.val / 16) (j.val % 16)).val[d]!) = 0#i16 ∨
      ((fjArr self.gw.w_f (j.val / 16) (j.val % 16)).val[d]!) = 1#i16 := by
    intro d hd
    have h' := hf3 d hd (j.val / 16) hjN (j.val % 16) hr
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h'
  rw [hfj, hxj, hyj, hzj]
  exact d_chunk_loop_wp self.gw.w_x self.gw.w_y self.gw.w_z self.gw.w_f c _ _ _ _ _ hc hcN hx hy hz
    (hx _ hjN _ hr) (hy _ hjN _ hr) (hz _ hjN _ hr) hf hf3

/-- what `prep_d` reads: bounded coordinates and 0/1 direction flags -/
structure DIn (st : u2rs.search.Search) (N : Nat) : Prop where
  hx : ∀ c' < N, ∀ l' < 16, -1000 ≤ ((st.gw.w_x.val[c']!).val[l']!).val ∧
    ((st.gw.w_x.val[c']!).val[l']!).val ≤ 1000
  hy : ∀ c' < N, ∀ l' < 16, -1000 ≤ ((st.gw.w_y.val[c']!).val[l']!).val ∧
    ((st.gw.w_y.val[c']!).val[l']!).val ≤ 1000
  hz : ∀ c' < N, ∀ l' < 16, -1000 ≤ ((st.gw.w_z.val[c']!).val[l']!).val ∧
    ((st.gw.w_z.val[c']!).val[l']!).val ≤ 1000
  hf : ∀ d < 6, ∀ c' < N, ∀ l' < 16,
    (((st.gw.w_f.val[d]!).val[c']!).val[l']!) = 0#i16 ∨ (((st.gw.w_f.val[d]!).val[c']!).val[l']!) = 1#i16

/-- the off-diagonal entry `(j, c*16+l)` of the site distance table -/
def dSite (self : u2rs.search.Search) (j c l : Nat) : Int :=
  dVal self.gw.w_x self.gw.w_y self.gw.w_z self.gw.w_f
    ((self.gw.w_x.val[j / 16]!).val[j % 16]!) ((self.gw.w_y.val[j / 16]!).val[j % 16]!)
    ((self.gw.w_z.val[j / 16]!).val[j % 16]!) (fjArr self.gw.w_f (j / 16) (j % 16)) c l

theorem d_row_loop_wp (self : u2rs.search.Search) (j nv : Std.Usize)
    (row : Array (Array Std.I16 16#usize) 4#usize) (hj : j.val < 64) (hjN : j.val / 16 < nv.val) (hnv : nv.val ≤ 4) (D : DIn self nv.val) :
    u2rs.gw3.Search.d_row_loop self j nv row 0#usize ⦃ res =>
      ∀ c < nv.val, ∀ l < 16, ((res.val[c]!).val[l]!).val = dSite self j.val c l ⦄ := by
  unfold u2rs.gw3.Search.d_row_loop
  refine loop.spec_decr_nat (fun p => nv.val - p.2.val)
    (fun p => p.2.val ≤ nv.val ∧ ∀ c, c < p.2.val → ∀ l < 16, ((p.1.val[c]!).val[l]!).val = dSite self j.val c l)
    (fun r => ∀ c < nv.val, ∀ l < 16, ((r.val[c]!).val[l]!).val = dSite self j.val c l)
    (fun p => u2rs.gw3.Search.d_row_loop.body self j nv p.1 p.2) (row, 0#usize) ?_
    ⟨by show (0#usize).val ≤ nv.val; simp, fun c h => absurd h (by show ¬ c < (0#usize).val; simp)⟩
  rintro ⟨o, c⟩ ⟨hle, hinv⟩
  dsimp only at hle hinv ⊢
  unfold u2rs.gw3.Search.d_row_loop.body
  by_cases hc : c.val < nv.val
  · have hlt : c < nv := hc
    simp only [hlt, ite_true]
    have hc4 : c.val < 4 := by omega
    step with d_chunk_wp self j c hj hjN hc4 hc D.hx D.hy D.hz D.hf as ⟨ a, ha ⟩
    step as ⟨ o', ho' ⟩
    step as ⟨ c1, hc1 ⟩
    refine ⟨by omega, ?_, by omega⟩
    intro c' hc' l hl
    have hon : o.val.length = 4 := by rw [Std.Array.length_eq]; rfl
    subst ho'
    simp only [Std.Array.set_val_eq]
    by_cases heq : c' = c.val
    · subst heq
      rw [U2rs.gs_self _ _ _ (by omega)]
      exact ha l hl
    · rw [U2rs.gs_ne _ _ _ _ heq]
      exact hinv c' (by omega) l hl
  · have hlt : ¬ c < nv := fun h' => hc h'
    simp only [hlt, ite_false]
    rw [WP.spec_ok]
    intro c' hc' l hl
    exact hinv c' (by omega) l hl

/-- **`d_row`**: one row of the distance table, with `0` on the diagonal -/
theorem d_row_wp (self : u2rs.search.Search) (j nv : Std.Usize)
    (hj : j.val < 64) (hjN : j.val / 16 < nv.val) (hnv : nv.val ≤ 4) (D : DIn self nv.val) :
    u2rs.gw3.Search.d_row self j nv ⦃ res =>
      ∀ c < nv.val, ∀ l < 16, ((res.val[c]!).val[l]!).val =
        if c = j.val / 16 ∧ l = j.val % 16 then 0 else dSite self j.val c l ⦄ := by
  unfold u2rs.gw3.Search.d_row
  step with d_row_loop_wp self j nv _ hj hjN hnv D as ⟨ row1, hrow ⟩
  step*
  all_goals try (cases System.Platform.numBits_eq with
    | inl h => simp [UScalarTy.numBits, h]
    | inr h => simp [UScalarTy.numBits, h])
  have hiv : i.val = j.val / 16 := by rw [i_post, Nat.shiftRight_eq_div_pow]
  have e1 : i1.val = j.val % 16 := by rw [i1_post, usize_and_15_val]
  intro c hc l hl
  have hlen : row1.val.length = 4 := by rw [Std.Array.length_eq]; rfl
  have A := a1_post.trans (U2rs.gb _ _ _).symm
  have hlen1 : a1.val.length = 16 := by rw [Std.Array.length_eq]; rfl
  rw [index_mut_back_post, a2_post]
  simp only [Std.Array.set_val_eq]
  by_cases h1 : c = j.val / 16
  · have h1' : c = i.val := by omega
    rw [h1', U2rs.gs_self _ _ _ (by omega)]
    simp only [Std.Array.set_val_eq]
    by_cases h2 : l = j.val % 16
    · have h2' : l = i1.val := by omega
      rw [ite_eq_left ⟨by omega, h2⟩, h2', U2rs.gs_self _ _ _ (by omega)]
      rfl
    · rw [ite_eq_right (fun h => h2 h.2), U2rs.gs_ne _ _ _ _ (by omega), A]
      exact hrow i.val (by omega) l hl
  · rw [ite_eq_right (fun h => h1 h.1), U2rs.gs_ne _ _ _ _ (by omega)]
    exact hrow c hc l hl

/-- **`prep_d`**: the whole site distance table; nothing but `w_d` changes -/
theorem prep_d_wp (self : u2rs.search.Search) (w_m nv : Std.Usize)
    (hm : w_m.val ≤ 64) (hlen : w_m.val ≤ self.gw.w_d.val.length) (hnv : nv.val ≤ 4) (hcov : w_m.val ≤ nv.val * 16) (D : DIn self nv.val) :
    u2rs.gw3.Search.prep_d self w_m nv ⦃ r =>
      r = { self with gw := { self.gw with w_d := r.gw.w_d } } ∧
      r.gw.w_d.val.length = self.gw.w_d.val.length ∧
      ∀ j < w_m.val, ∀ c < nv.val, ∀ l < 16, (((r.gw.w_d.val[j]!).val[c]!).val[l]!).val =
        if c = j / 16 ∧ l = j % 16 then 0 else dSite self j c l ⦄ := by
  unfold u2rs.gw3.Search.prep_d u2rs.gw3.Search.prep_d_loop
  refine loop.spec_decr_nat (fun p => w_m.val - p.2.val)
    (fun p => p.2.val ≤ w_m.val ∧ p.1 = { self with gw := { self.gw with w_d := p.1.gw.w_d } } ∧
      p.1.gw.w_d.val.length = self.gw.w_d.val.length ∧
      ∀ j, j < p.2.val → ∀ c < nv.val, ∀ l < 16, (((p.1.gw.w_d.val[j]!).val[c]!).val[l]!).val =
        if c = j / 16 ∧ l = j % 16 then 0 else dSite self j c l)
    _ (fun p => u2rs.gw3.Search.prep_d_loop.body w_m nv p.1 p.2) (self, 0#usize) ?_
    ⟨by show (0#usize).val ≤ w_m.val; simp, rfl, rfl, fun j h => absurd h (by show ¬ j < (0#usize).val; simp)⟩
  rintro ⟨sc, j⟩ ⟨hle, hsc, hln, hinv⟩
  dsimp only at hle hsc hln hinv ⊢
  generalize hwd : sc.gw.w_d = wd at hsc hln hinv
  subst hsc
  unfold u2rs.gw3.Search.prep_d_loop.body
  by_cases hj : j.val < w_m.val
  · have hlt : j < w_m := hj
    simp only [hlt, ite_true]
    have hj64 : j.val < 64 := by omega
    have D' : DIn { self with gw := { self.gw with w_d := wd } } nv.val := ⟨D.hx, D.hy, D.hz, D.hf⟩
    have hjN : j.val / 16 < nv.val := by omega
    step with d_row_wp _ j nv hj64 hjN hnv D' as ⟨ a, ha ⟩
    step*
    rw [index_mut_back_post]
    refine ⟨by omega, ?_, ?_, by omega⟩
    · simp only [alloc.vec.Vec.set_val_eq, List.length_set]
      exact hln
    · intro j' hj' c hc l hl
      have hj'' : j' < j.val + 1 := by omega
      simp only [alloc.vec.Vec.set_val_eq]
      by_cases heq : j' = j.val
      · subst heq
        rw [U2rs.gs_self _ _ _ (by omega)]
        exact ha c hc l hl
      · rw [U2rs.gs_ne _ _ _ _ heq]
        exact hinv j' (by omega) c hc l hl
  · have hlt : ¬ j < w_m := fun h' => hj h'
    simp only [hlt, ite_false]
    rw [WP.spec_ok]
    refine ⟨rfl, hln, fun j' hj' => hinv j' (by omega)⟩

theorem mask_and_bits : ∀ f0 f1 f2 f3 f4 f5 t0 t1 t2 t3 t4 t5 : Bool,
    (((((((if f0 then 1 else 0) ||| (if f1 then 2 else 0)) ||| (if f2 then 4 else 0)) |||
        (if f3 then 8 else 0)) ||| (if f4 then 16 else 0)) ||| (if f5 then 32 else 0) : Nat) &&&
      ((((((if t0 then 1 else 0) ||| (if t1 then 2 else 0)) ||| (if t2 then 4 else 0)) |||
        (if t3 then 8 else 0)) ||| (if t4 then 16 else 0)) ||| (if t5 then 32 else 0)) != 0)
    = ((f0 && t0) || (f1 && t1) || (f2 && t2) || (f3 && t3) || (f4 && t4) || (f5 && t5)) := by
  decide +kernel

/-- `wfMask` meets the directions from `u` toward `v` iff some flagged direction goes that way -/
theorem wfMask_and_tw (wf : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize) (c l u v : Nat) :
    (wfMask wf c l &&& L42.tw u v != 0) =
      ((decide (((wf.val[0]!).val[c]!).val[l]! = 1#i16) && decide (u % 64 < v % 64)) ||
       (decide (((wf.val[1]!).val[c]!).val[l]! = 1#i16) && decide (v % 64 < u % 64)) ||
       (decide (((wf.val[2]!).val[c]!).val[l]! = 1#i16) && decide (u / 64 % 64 < v / 64 % 64)) ||
       (decide (((wf.val[3]!).val[c]!).val[l]! = 1#i16) && decide (v / 64 % 64 < u / 64 % 64)) ||
       (decide (((wf.val[4]!).val[c]!).val[l]! = 1#i16) && decide (u / 4096 < v / 4096)) ||
       (decide (((wf.val[5]!).val[c]!).val[l]! = 1#i16) && decide (v / 4096 < u / 4096))) := by
  rw [← mask_and_bits]
  simp only [wfMask, L42.tw, decide_eq_true_eq]

/-- the arithmetic of `dSite_eq_legD`, over abstract flags -/
theorem leg_core (pj pl : Nat) (hj : pj < 131072) (hl : pl < 131072)
    (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Prop) [Decidable a0] [Decidable a1] [Decidable a2] [Decidable a3]
    [Decidable a4] [Decidable a5] [Decidable b0] [Decidable b1] [Decidable b2] [Decidable b3] [Decidable b4]
    [Decidable b5] :
    |L42.cx pl - L42.cx pj| + |L42.cy pl - L42.cy pj| + |L42.cz pl - L42.cz pj| +
      (if ((0 < L42.cx pl - L42.cx pj ∧ a0) ∨ (L42.cx pl - L42.cx pj < 0 ∧ a1) ∨
           (0 < L42.cy pl - L42.cy pj ∧ a2) ∨ (L42.cy pl - L42.cy pj < 0 ∧ a3) ∨
           (0 < L42.cz pl - L42.cz pj ∧ a4) ∨ (L42.cz pl - L42.cz pj < 0 ∧ a5)) ∧
          ((L42.cx pl - L42.cx pj < 0 ∧ b0) ∨ (0 < L42.cx pl - L42.cx pj ∧ b1) ∨
           (L42.cy pl - L42.cy pj < 0 ∧ b2) ∨ (0 < L42.cy pl - L42.cy pj ∧ b3) ∨
           (L42.cz pl - L42.cz pj < 0 ∧ b4) ∨ (0 < L42.cz pl - L42.cz pj ∧ b5)) then (0 : Int) else 2) =
    ((L42.mdist pj pl +
      (if ((decide a0 && decide (pj % 64 < pl % 64) || decide a1 && decide (pl % 64 < pj % 64) ||
            decide a2 && decide (pj / 64 % 64 < pl / 64 % 64) || decide a3 && decide (pl / 64 % 64 < pj / 64 % 64) ||
            decide a4 && decide (pj / 4096 < pl / 4096) || decide a5 && decide (pl / 4096 < pj / 4096)) &&
           (decide b0 && decide (pl % 64 < pj % 64) || decide b1 && decide (pj % 64 < pl % 64) ||
            decide b2 && decide (pl / 64 % 64 < pj / 64 % 64) || decide b3 && decide (pj / 64 % 64 < pl / 64 % 64) ||
            decide b4 && decide (pl / 4096 < pj / 4096) || decide b5 && decide (pj / 4096 < pl / 4096))) = true
        then 0 else 2) : Nat) : Int) := by
  have hm := mdist_eq_abs_coords hj hl
  have hsum : |L42.cx pl - L42.cx pj| + |L42.cy pl - L42.cy pj| + |L42.cz pl - L42.cz pj| =
      (L42.mdist pj pl : Int) := by
    rw [hm]
    simp only [Int.abs_eq_natAbs]
    omega
  have c0 : (0 < L42.cx pl - L42.cx pj) ↔ pj % 64 < pl % 64 := by unfold L42.cx; omega
  have c1 : (L42.cx pl - L42.cx pj < 0) ↔ pl % 64 < pj % 64 := by unfold L42.cx; omega
  have c2 : (0 < L42.cy pl - L42.cy pj) ↔ pj / 64 % 64 < pl / 64 % 64 := by unfold L42.cy; omega
  have c3 : (L42.cy pl - L42.cy pj < 0) ↔ pl / 64 % 64 < pj / 64 % 64 := by unfold L42.cy; omega
  have c4 : (0 < L42.cz pl - L42.cz pj) ↔ pj / 4096 < pl / 4096 := by unfold L42.cz; omega
  have c5 : (L42.cz pl - L42.cz pj < 0) ↔ pl / 4096 < pj / 4096 := by unfold L42.cz; omega
  rw [hsum, Int.natCast_add]
  congr 1
  rw [apply_ite (fun n : Nat => (n : Int))]
  refine if_congr ?_ rfl rfl
  rw [c0, c1, c2, c3, c4, c5]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  exact and_congr (or_congr And.comm (or_congr And.comm (or_congr And.comm (or_congr And.comm
    (or_congr And.comm And.comm))))) (or_congr And.comm (or_congr And.comm (or_congr And.comm (or_congr And.comm
    (or_congr And.comm And.comm)))))
/-- off the diagonal the table entry is exactly the model's leg length -/
theorem dSite_eq_legD (self : u2rs.search.Search) (j l pj pl : Nat)
    (hpj : pj < 131072) (hpl : pl < 131072) (hne : pj ≠ pl)
    (hjx : ((self.gw.w_x.val[j / 16]!).val[j % 16]!).val = L42.cx pj)
    (hjy : ((self.gw.w_y.val[j / 16]!).val[j % 16]!).val = L42.cy pj)
    (hjz : ((self.gw.w_z.val[j / 16]!).val[j % 16]!).val = L42.cz pj)
    (hlx : ((self.gw.w_x.val[l / 16]!).val[l % 16]!).val = L42.cx pl)
    (hly : ((self.gw.w_y.val[l / 16]!).val[l % 16]!).val = L42.cy pl)
    (hlz : ((self.gw.w_z.val[l / 16]!).val[l % 16]!).val = L42.cz pl) :
    dSite self j (l / 16) (l % 16) =
      (L42.legD pj (wfMask self.gw.w_f (j / 16) (j % 16)) pl (wfMask self.gw.w_f (l / 16) (l % 16)) : Int) := by
  have hfj : ∀ d < 6, (fjArr self.gw.w_f (j / 16) (j % 16)).val[d]! =
      ((self.gw.w_f.val[d]!).val[j / 16]!).val[j % 16]! := by
    intro d hd
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hbeq : (pj == pl) = false := by simpa using hne
  unfold dSite dVal L42.legD
  rw [hbeq, hfj 0 (by omega), hfj 1 (by omega), hfj 2 (by omega), hfj 3 (by omega), hfj 4 (by omega),
    hfj 5 (by omega), hjx, hjy, hjz, hlx, hly, hlz, wfMask_and_tw, wfMask_and_tw]
  simp only [Bool.false_eq_true, ite_false]
  exact leg_core pj pl hpj hpl _ _ _ _ _ _ _ _ _ _ _ _

/-- **the `prepD` field**: after `prep_d` every entry between listed sites is at most the model's leg
length, provided the sites sit in distinct cells -/
theorem prep_d_field (s2 s3 : u2rs.search.Search) (w_m nv : Std.Usize)
    (hm : w_m.val ≤ 64) (hlen : w_m.val ≤ s2.gw.w_d.val.length) (hnv : nv.val ≤ 4)
    (hcov : w_m.val ≤ nv.val * 16) (D : DIn s2 nv.val)
    (hcell : ∀ j < w_m.val, (s2.gw.w_cell.val[j]!).val.toNat < 131072)
    (hnodup : ∀ j < w_m.val, ∀ l < w_m.val, j ≠ l →
      (s2.gw.w_cell.val[j]!).val.toNat ≠ (s2.gw.w_cell.val[l]!).val.toNat)
    (hco : ∀ j < w_m.val,
      ((s2.gw.w_x.val[j / 16]!).val[j % 16]!).val = L42.cx (s2.gw.w_cell.val[j]!).val.toNat ∧
      ((s2.gw.w_y.val[j / 16]!).val[j % 16]!).val = L42.cy (s2.gw.w_cell.val[j]!).val.toNat ∧
      ((s2.gw.w_z.val[j / 16]!).val[j % 16]!).val = L42.cz (s2.gw.w_cell.val[j]!).val.toNat)
    (h : u2rs.gw3.Search.prep_d s2 w_m nv = ok s3) :
    s3 = { s2 with gw := { s2.gw with w_d := s3.gw.w_d } } ∧
    (∀ j < w_m.val, ∀ l < w_m.val,
      j < s3.gw.w_d.val.length ∧
      (((s3.gw.w_d.val[j]!).val[l / 16]!).val[l % 16]!).val ≤
        (L42.legD (s2.gw.w_cell.val[j]!).val.toNat (wfMask s2.gw.w_f (j / 16) (j % 16))
                  (s2.gw.w_cell.val[l]!).val.toNat (wfMask s2.gw.w_f (l / 16) (l % 16)) : Int)) := by
  have H := prep_d_wp s2 w_m nv hm hlen hnv hcov D
  rw [h] at H
  obtain ⟨h1, h2, h3⟩ := (WP.spec_ok _).mp H
  refine ⟨h1, fun j hj l hl => ⟨by omega, ?_⟩⟩
  rw [h3 j hj (l / 16) (by omega) (l % 16) (by omega)]
  split
  · exact Int.natCast_nonneg _
  · rename_i hne
    have hjl : j ≠ l := fun h => hne (by subst h; exact ⟨rfl, rfl⟩)
    have a := hco j hj
    have b := hco l hl
    rw [dSite_eq_legD s2 j l _ _ (hcell j hj) (hcell l hl) (hnodup j hj l hl hjl)
      a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2]

end U2rs.WalkTables
