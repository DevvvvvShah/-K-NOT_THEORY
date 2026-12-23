import U2rs.Funs
import U2rs.Proofs.StdSpecs
import L42.Search
/-! # (a) Geometry: `cx`, `cy`, `cz`, `mdist` and `DELTA` of the Rust search against L42

A point of the Rust search is an `i32` `p`. It is a valid packed point when `0 <= p < NS = 64*64*32`
(`PtOK`). Then `p = (x+32) + 64 (y+32) + 4096 (z+3)`, as in L42. All lemmas here say that the Rust
function returns (no panic) and that its value is the L42 value.
-/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs.Geometry

/-- A packed point of the Rust search: an `i32` that is a valid L42 point (`0 <= p < NS`). -/
def PtOK (p : Std.I32) : Prop := 0 ≤ p.val ∧ p.val < (L42.NS : Int)

theorem NS_val : (L42.NS : Int) = 131072 := by decide

theorem and63_val (i : Std.I32) (h : 0 ≤ i.val) : (i &&& 63#i32).val = i.val % 64 := by
  have h1 : (i &&& 63#i32).bv = i.bv &&& (63 : BitVec 32) := by rfl
  have h2 : (i.bv).toInt = i.val := rfl
  have h3 : ((i &&& 63#i32).bv).toInt = (i &&& 63#i32).val := rfl
  rw [← h3, h1, ← h2]
  rw [← h2] at h
  have hn : (i.bv &&& (63 : BitVec 32)).toNat = i.bv.toNat % 64 := by
    rw [BitVec.toNat_and]
    show i.bv.toNat &&& 63 = _
    exact Nat.and_two_pow_sub_one_eq_mod (n := 6) _
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [hn]; have := Nat.mod_lt i.bv.toNat (show 64 > 0 by omega); simp; omega)]
  rw [BitVec.toInt_eq_toNat_cond] at h
  split at h
  · rw [hn]; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  · omega

theorem shr_val (p : Std.I32) (k : Nat) : p.val >>> k = p.val / 2 ^ k := by
  rw [Int.shiftRight_eq_div_pow]; push_cast; rfl

@[step]
theorem cx_spec (p : Std.I32) (h : 0 ≤ p.val) :
    u2rs.cfg.cx p ⦃ r => r.val = L42.cx p.val.toNat ∧ -32 ≤ r.val ∧ r.val ≤ 31 ⦄ := by
  unfold u2rs.cfg.cx L42.cx
  have h1 := and63_val p h
  step*
  omega

@[step]
theorem cy_spec (p : Std.I32) (h : 0 ≤ p.val) :
    u2rs.cfg.cy p ⦃ r => r.val = L42.cy p.val.toNat ∧ -32 ≤ r.val ∧ r.val ≤ 31 ⦄ := by
  unfold u2rs.cfg.cy L42.cy
  have h0 := shr_val p 6
  step as ⟨i, hi⟩
  have hi0 : 0 ≤ i.val := by rw [hi, h0]; omega
  have h1 := and63_val i hi0
  step*
  rw [r_post, i1_post, h1, hi, h0]
  omega

/-- z is in `[-3, 28]` when `p < NS`. -/
@[step]
theorem cz_spec (p : Std.I32) (h : 0 ≤ p.val) (h2 : p.val < 131072) :
    u2rs.cfg.cz p ⦃ r => r.val = L42.cz p.val.toNat ∧ -3 ≤ r.val ∧ r.val ≤ 28 ⦄ := by
  unfold u2rs.cfg.cz L42.cz
  have h0 := shr_val p 12
  step*
  omega

theorem absd_int (u v : Nat) : (L42.absd u v : Int) = |(u : Int) - v| := by
  unfold L42.absd; split <;> rw [abs_eq_max_neg] <;> omega

/-- `i32::abs` as a `step` lemma (no overflow unless `x = i32::MIN`). -/
@[step]
theorem abs_step (x : Std.I32) (h : -2147483647 ≤ x.val) :
    core.num.I32.abs x ⦃ y => y.val = |x.val| ⦄ := by
  have hb : IScalar.inBounds .I32 (x.val.natAbs : Int) := by
    have := x.hBounds
    have h2 : (IScalarTy.I32).numBits = 32 := rfl
    simp only [IScalar.inBounds, h2]
    simp only [IScalar.min, IScalar.max, h2] at this
    omega
  obtain ⟨y, hy, hv⟩ := (StdSpecs.i32_abs_spec x).1 hb
  rw [hy]; simpa [WP.spec_ok] using hv

theorem mdist_spec (a b : Std.I32) (ha : 0 ≤ a.val ∧ a.val < 131072) (hb : 0 ≤ b.val ∧ b.val < 131072) :
    u2rs.cfg.mdist a b ⦃ r => r.val = (L42.mdist a.val.toNat b.val.toNat : Int) ⦄ := by
  unfold u2rs.cfg.mdist
  step*
  all_goals simp only [abs_eq_max_neg] at *
  all_goals first | scalar_tac | skip
  unfold L42.mdist
  push_cast
  simp only [absd_int] at *
  simp only [L42.cx, L42.cy, L42.cz] at *
  simp only [abs_eq_max_neg] at *
  omega

/-- the step vector of direction `d` (0..5 = e w n s u d) -/
def delta (d : Nat) : Int :=
  if d = 0 then 1 else if d = 1 then -1 else if d = 2 then 64 else if d = 3 then -64
  else if d = 4 then 4096 else -4096

theorem mv_int (p d : Nat) (h : 0 ≤ (p : Int) + delta d) : (L42.mv p d : Int) = p + delta d := by
  unfold delta at h ⊢
  unfold L42.mv
  split_ifs <;> omega

@[step] theorem delta_spec (i : Std.Usize) (h : i.val < 6) :
    Array.index_usize u2rs.cfg.DELTA i ⦃ r => r.val = delta i.val ⦄ := by
  have h6 : i.val < u2rs.cfg.DELTA.val.length := by simp; omega
  step*
  subst r_post
  unfold u2rs.cfg.DELTA delta
  simp only [Array.make]
  have hk : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases hk with hk | hk | hk | hk | hk | hk <;> simp [hk]

theorem allowed_eq (p : Nat) (h : p < L42.NS) : L42.allowed p = L42.allowedB p := by
  unfold L42.allowed L42.allowedTab
  simp [Array.getD, h]

/-- The Rust cell table is wider than L42's (|x|, |y| <= 27 against 24), but a vertex that passes the
reach test `mdist nx other <= r - 1` of `child_geom_ok` / `step_geom_ok` lies in the L42 box when
`N <= 50`. This is the arithmetic on one coordinate: the end `from` of the head is at distance at most `H`
from the origin in this coordinate, the other end at most `T`, the new vertex `x` is next to `from`
(`|x - xf| <= 1`) and within `r - 1` of the other end, and `H + T + r = N`. -/
theorem box_arith (x xf xo : Int) (H T r N : Nat) (hN : N ≤ 50) (hsum : H + T + r = N)
    (hf : |xf| ≤ H) (ho : |xo| ≤ T) (hs : |x - xf| ≤ 1) (hd : |x - xo| ≤ (r : Int) - 1) :
    |x| ≤ 25 := by
  rw [abs_le] at *
  omega

end U2rs.Geometry
