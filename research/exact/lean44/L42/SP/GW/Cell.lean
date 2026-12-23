/-
  L42.SP.GW.Cell — cells of the box, distances, the UInt32 distance `d3`, and bit masks.

  A cell is a packed point that the GW3 walk may use: an allowed point or the origin. Its three packed
  coordinates p % 64, p / 64 % 64 and p / 4096 lie in [8, 56], [8, 56] and [3, 27], so a unit step `mv`
  changes exactly one of them by one and `mdist` (the l1 distance of the packed coordinates) is a metric
  in which a step has length one. The GW3 code computes distances in UInt32 (`d3` of `ux`, `uy`, `uz`);
  for cells it equals `mdist`.
-/
import L42.SP.Dfs

namespace L42.SP
open Lean42.Spec L42

/-! ## Cells -/

def Box (p : Nat) : Prop :=
  7 ≤ p % 64 ∧ p % 64 ≤ 57 ∧ 7 ≤ p / 64 % 64 ∧ p / 64 % 64 ≤ 57 ∧ 3 ≤ p / 4096 ∧ p / 4096 ≤ 28

theorem allowed_box {p : Nat} (h : allowed p = true) : Box p := by
  have hp : p < NS := by
    refine Classical.byContradiction fun hc => ?_
    unfold allowed allowedTab at h
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_neg hc] at h
    exact absurd h (by simp)
  rw [allowed_eq hp] at h
  unfold allowedB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  unfold cx cy cz at *
  unfold Box NS at *
  omega

theorem box_ORG : Box ORG := by unfold Box ORG; decide

theorem box_lt {p : Nat} (h : Box p) : p < 4096 * 29 := by unfold Box at h; omega

theorem mdist_eq (p q : Nat) :
    mdist p q = absd (p % 64) (q % 64) + absd (p / 64 % 64) (q / 64 % 64) + absd (p / 4096) (q / 4096) := rfl

theorem absd_comm (a b : Nat) : absd a b = absd b a := by unfold absd; split <;> split <;> omega
theorem absd_tri (a b c : Nat) : absd a c ≤ absd a b + absd b c := by
  unfold absd; split <;> split <;> split <;> omega

theorem mdist_comm (p q : Nat) : mdist p q = mdist q p := by
  rw [mdist_eq, mdist_eq, absd_comm (p % 64), absd_comm (p / 64 % 64), absd_comm (p / 4096)]

theorem mdist_self (p : Nat) : mdist p p = 0 := by rw [mdist_eq]; unfold absd; simp

theorem mdist_tri (p q r : Nat) : mdist p r ≤ mdist p q + mdist q r := by
  rw [mdist_eq, mdist_eq, mdist_eq]
  have := absd_tri (p % 64) (q % 64) (r % 64)
  have := absd_tri (p / 64 % 64) (q / 64 % 64) (r / 64 % 64)
  have := absd_tri (p / 4096) (q / 4096) (r / 4096)
  omega

theorem mdist_mv {p : Nat} (h : Box p) {d : Nat} (hd : d < 6) : mdist p (mv p d) = 1 := by
  unfold Box at h
  rcases six_cases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · show mdist p (p + 1) = 1
    rw [mdist_eq, show (p + 1) % 64 = p % 64 + 1 by omega, show (p + 1) / 64 % 64 = p / 64 % 64 by omega,
      show (p + 1) / 4096 = p / 4096 by omega]
    unfold absd; simp
  · show mdist p (p - 1) = 1
    rw [mdist_eq, show (p - 1) % 64 = p % 64 - 1 by omega, show (p - 1) / 64 % 64 = p / 64 % 64 by omega,
      show (p - 1) / 4096 = p / 4096 by omega]
    unfold absd; split <;> split <;> split <;> omega
  · show mdist p (p + 64) = 1
    rw [mdist_eq, show (p + 64) % 64 = p % 64 by omega, show (p + 64) / 64 % 64 = p / 64 % 64 + 1 by omega,
      show (p + 64) / 4096 = p / 4096 by omega]
    unfold absd; split <;> split <;> split <;> omega
  · show mdist p (p - 64) = 1
    rw [mdist_eq, show (p - 64) % 64 = p % 64 by omega, show (p - 64) / 64 % 64 = p / 64 % 64 - 1 by omega,
      show (p - 64) / 4096 = p / 4096 by omega]
    unfold absd; split <;> split <;> split <;> omega
  · show mdist p (p + 4096) = 1
    rw [mdist_eq, show (p + 4096) % 64 = p % 64 by omega,
      show (p + 4096) / 64 % 64 = p / 64 % 64 by omega, show (p + 4096) / 4096 = p / 4096 + 1 by omega]
    unfold absd; split <;> split <;> split <;> omega
  · show mdist p (p - 4096) = 1
    rw [mdist_eq, show (p - 4096) % 64 = p % 64 by omega,
      show (p - 4096) / 64 % 64 = p / 64 % 64 by omega, show (p - 4096) / 4096 = p / 4096 - 1 by omega]
    unfold absd; split <;> split <;> split <;> omega

theorem mv_back {c : Nat} (h : Box c) {k : Nat} (hk : k < 6) : back (mv c k) k = c := by
  unfold Box at h
  have r0 : rv 0 = 1 := rfl
  have r1 : rv 1 = 0 := rfl
  have r2 : rv 2 = 3 := rfl
  have r3 : rv 3 = 2 := rfl
  have r4 : rv 4 = 5 := rfl
  have r5 : rv 5 = 4 := rfl
  rcases six_cases hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [back, r0, r1, r2, r3, r4, r5, mv_0, mv_1, mv_2, mv_3, mv_4, mv_5] <;> omega

/-! ## The UInt32 distance -/

theorem ux_toNat (p : Nat) : (ux p).toNat = p % 64 := by
  unfold ux; rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem uy_toNat (p : Nat) : (uy p).toNat = p / 64 % 64 := by
  unfold uy; rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem uz_toNat {p : Nat} (h : p < 4096 * 29) : (uz p).toNat = p / 4096 := by
  unfold uz; rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem ad_toNat (a b : UInt32) : (ad a b).toNat = absd a.toNat b.toNat := by
  unfold ad absd
  by_cases h : a ≤ b
  · rw [if_pos h, if_pos (UInt32.le_iff_toNat_le.1 h), UInt32.toNat_sub_of_le _ _ h]
  · rw [if_neg h, if_neg (fun h' => h (UInt32.le_iff_toNat_le.2 h'))]
    have : b ≤ a := by
      rw [UInt32.le_iff_toNat_le]; rw [UInt32.le_iff_toNat_le] at h; omega
    rw [UInt32.toNat_sub_of_le _ _ this]

theorem absd_le (a b : Nat) : absd a b ≤ max a b := by unfold absd; split <;> omega

/-- `d3` of two cells (coordinates < 64) is their `mdist` -/
theorem d3_toNat {p q : Nat} (hp : p < 4096 * 29) (hq : q < 4096 * 29) :
    (d3 (ux p) (uy p) (uz p) (ux q) (uy q) (uz q)).toNat = mdist p q := by
  unfold d3
  have e1 := ad_toNat (ux p) (ux q)
  have e2 := ad_toNat (uy p) (uy q)
  have e3 := ad_toNat (uz p) (uz q)
  rw [ux_toNat, ux_toNat] at e1
  rw [uy_toNat, uy_toNat] at e2
  rw [uz_toNat hp, uz_toNat hq] at e3
  have b1 := absd_le (p % 64) (q % 64)
  have b2 := absd_le (p / 64 % 64) (q / 64 % 64)
  have b3 := absd_le (p / 4096) (q / 4096)
  rw [UInt32.toNat_add, UInt32.toNat_add, Nat.mod_eq_of_lt (by omega), e1, e2, e3,
    Nat.mod_eq_of_lt (by omega)]
  rfl

/-! ## Bit masks -/

theorem testBit_shift (i j : Nat) : (1 <<< i).testBit j = decide (i = j) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem and_shift_ne (m i : Nat) : (m &&& (1 <<< i) != 0) = m.testBit i := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  by_cases h : m.testBit i
  · rw [h]
    have : m &&& 2 ^ i ≠ 0 := by
      intro h0
      have := congrArg (fun x => x.testBit i) h0
      simp only [Nat.testBit_and, h, Nat.testBit_two_pow, decide_true, Bool.and_self,
        Nat.zero_testBit] at this
      exact absurd this (by simp)
    simpa using this
  · have hf : m.testBit i = false := by simpa using h
    rw [hf]
    have : m &&& 2 ^ i = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hj : i = j
      · subst hj; simp [hf]
      · simp [hj]
    simp [this]

/-- a mask of K obligations: its bits are below K -/
def MaskOf (K m : Nat) : Prop := ∀ j, m.testBit j = true → j < K

theorem mask_eq_full {K m : Nat} (hm : MaskOf K m) : (m == 2 ^ K - 1) = true ↔ ∀ j, j < K → m.testBit j = true := by
  rw [beq_iff_eq]
  constructor
  · intro h j hj; rw [h, Nat.testBit_two_pow_sub_one]; simpa using hj
  · intro h
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hj : j < K
    · rw [h j hj]; simp [hj]
    · have : m.testBit j = false := by
        cases hb : m.testBit j
        · rfl
        · exact absurd (hm j hb) hj
      rw [this]; simp [hj]

theorem mask_lt {K m : Nat} (hK : K ≤ 6) (hm : MaskOf K m) : m < 64 := by
  have : m < 2 ^ 6 := Nat.lt_pow_two_of_testBit m fun i hi => by
    cases hb : m.testBit i
    · rfl
    · have := hm i hb; omega
  simpa using this

end L42.SP
