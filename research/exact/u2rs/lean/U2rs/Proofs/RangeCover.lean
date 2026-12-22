/-! GENERATED from `research/exact/lean44/L42/RangePerm.lean` (sections 1-3, namespace renamed) by
`gen_range_cover.py`; do not edit.  A copy is needed because `L42.RangePerm` declares
`Function.Bijective`, which clashes with Mathlib's, so it cannot be imported next to Aeneas. -/


namespace U2rs.RangeCover

/-! ### 1. Constructive Extended Euclidean Algorithm & Modular Inverse -/

/-- Extended Euclidean algorithm on `Nat`, returning Bezout coefficients `(x, y) : Int × Int`
    satisfying `x * a + y * b = Nat.gcd a b`. -/
def extGcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
      let p := extGcd (b % (a + 1)) (a + 1)
      (p.2 - ((b / (a + 1) : Nat) : Int) * p.1, p.1)
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

/-- Bezout's identity for `extGcd`. -/
theorem extGcd_spec : (a b : Nat) →
    (extGcd a b).1 * (a : Int) + (extGcd a b).2 * (b : Int) = (Nat.gcd a b : Int)
  | 0, b => by
      simp [extGcd]
  | a + 1, b => by
      have ih := extGcd_spec (b % (a + 1)) (a + 1)
      have hdiv_nat : (a + 1) * (b / (a + 1)) + b % (a + 1) = b :=
        Nat.div_add_mod b (a + 1)
      have hdiv :
          ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) + ((b % (a + 1) : Nat) : Int) =
          (b : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_add, hdiv_nat]
      rw [extGcd, Nat.gcd_rec (a + 1) b]
      dsimp only
      revert ih
      generalize extGcd (b % (a + 1)) (a + 1) = p
      intro ih
      rw [Int.sub_mul, ← hdiv, Int.mul_add]
      have hcancel :
          ((b / (a + 1) : Nat) : Int) * p.1 * ((a + 1 : Nat) : Int) =
          p.1 * (((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int)) := by
        rw [Int.mul_comm ((a + 1 : Nat) : Int) ((b / (a + 1) : Nat) : Int),
            ← Int.mul_assoc,
            Int.mul_comm p.1 ((b / (a + 1) : Nat) : Int)]
      omega
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

/-- Computable modular inverse of `A` modulo `T` derived from `extGcd`. -/
def modInv (A T : Nat) : Nat :=
  ((extGcd A T).1 % (T : Int)).toNat

/-- Whenever `0 < T` and `Nat.Coprime A T`, `(modInv A T * A) % T = 1 % T`. -/
theorem modInv_mul_mod {A T : Nat} (hT : 0 < T) (hcop : Nat.Coprime A T) :
    (modInv A T * A) % T = 1 % T := by
  have hT_ne : (T : Int) ≠ 0 := by omega
  have hnonneg : 0 ≤ (extGcd A T).1 % (T : Int) := Int.emod_nonneg _ hT_ne
  have hcast : ((modInv A T : Nat) : Int) = (extGcd A T).1 % (T : Int) :=
    Int.toNat_of_nonneg hnonneg
  have hbez : (extGcd A T).1 * (A : Int) + (extGcd A T).2 * (T : Int) = (1 : Int) := by
    have h := extGcd_spec A T
    rw [hcop.gcd_eq_one] at h
    exact h
  have hInt : (((modInv A T * A) % T : Nat) : Int) = (((1 % T : Nat) : Int)) := by
    rw [Int.natCast_emod (modInv A T * A) T, Int.natCast_emod 1 T, Int.natCast_mul, hcast]
    calc
      ((extGcd A T).1 % (T : Int) * (A : Int)) % (T : Int)
        = ((extGcd A T).1 % (T : Int) % (T : Int) * ((A : Int) % (T : Int))) % (T : Int) :=
            Int.mul_emod ((extGcd A T).1 % (T : Int)) (A : Int) (T : Int)
      _ = ((extGcd A T).1 % (T : Int) * ((A : Int) % (T : Int))) % (T : Int) := by
            rw [Int.emod_emod]
      _ = ((extGcd A T).1 * (A : Int)) % (T : Int) :=
            (Int.mul_emod (extGcd A T).1 (A : Int) (T : Int)).symm
      _ = ((extGcd A T).1 * (A : Int) + (extGcd A T).2 * (T : Int)) % (T : Int) :=
            (Int.add_mul_emod_self_right ((extGcd A T).1 * (A : Int)) (extGcd A T).2 (T : Int)).symm
      _ = (1 : Int) % (T : Int) := by
            rw [hbez]
  exact Int.ofNat_inj.1 hInt

/-! ### 2. Affine Stride Permutation & Bijection Proof -/

/-- The `affine-phi-v1` index permutation `π(i) = (A * i) mod T` on `Fin T`. -/
def affinePerm (T A : Nat) (hT : 0 < T) (i : Fin T) : Fin T :=
  ⟨(A * i.val) % T, Nat.mod_lt _ hT⟩

/-- Constructive two-sided inverse of `affinePerm` modulo `T`. -/
def affinePermInv (T A : Nat) (hT : 0 < T) (j : Fin T) : Fin T :=
  ⟨(modInv A T * j.val) % T, Nat.mod_lt _ hT⟩

theorem affinePerm_left_inv {T A : Nat} (hT : 0 < T) (hcop : Nat.Coprime A T) (i : Fin T) :
    affinePermInv T A hT (affinePerm T A hT i) = i := by
  apply Fin.ext
  dsimp only [affinePerm, affinePermInv]
  have hmul : (modInv A T * A) % T = 1 % T := modInv_mul_mod hT hcop
  calc
    (modInv A T * ((A * i.val) % T)) % T
      = (modInv A T % T * (((A * i.val) % T) % T)) % T :=
          Nat.mul_mod (modInv A T) ((A * i.val) % T) T
    _ = (modInv A T % T * ((A * i.val) % T)) % T := by
          rw [Nat.mod_mod]
    _ = (modInv A T * (A * i.val)) % T :=
          (Nat.mul_mod (modInv A T) (A * i.val) T).symm
    _ = ((modInv A T * A) * i.val) % T := by
          rw [Nat.mul_assoc]
    _ = (((modInv A T * A) % T) * (i.val % T)) % T :=
          Nat.mul_mod (modInv A T * A) i.val T
    _ = ((1 % T) * (i.val % T)) % T := by
          rw [hmul]
    _ = (1 * i.val) % T :=
          (Nat.mul_mod 1 i.val T).symm
    _ = i.val % T := by
          rw [Nat.one_mul]
    _ = i.val := Nat.mod_eq_of_lt i.isLt

theorem affinePerm_right_inv {T A : Nat} (hT : 0 < T) (hcop : Nat.Coprime A T) (j : Fin T) :
    affinePerm T A hT (affinePermInv T A hT j) = j := by
  apply Fin.ext
  dsimp only [affinePerm, affinePermInv]
  have hmul : (A * modInv A T) % T = 1 % T := by
    rw [Nat.mul_comm]
    exact modInv_mul_mod hT hcop
  calc
    (A * ((modInv A T * j.val) % T)) % T
      = (A % T * (((modInv A T * j.val) % T) % T)) % T :=
          Nat.mul_mod A ((modInv A T * j.val) % T) T
    _ = (A % T * ((modInv A T * j.val) % T)) % T := by
          rw [Nat.mod_mod]
    _ = (A * (modInv A T * j.val)) % T :=
          (Nat.mul_mod A (modInv A T * j.val) T).symm
    _ = ((A * modInv A T) * j.val) % T := by
          rw [Nat.mul_assoc]
    _ = (((A * modInv A T) % T) * (j.val % T)) % T :=
          Nat.mul_mod (A * modInv A T) j.val T
    _ = ((1 % T) * (j.val % T)) % T := by
          rw [hmul]
    _ = (1 * j.val) % T :=
          (Nat.mul_mod 1 j.val T).symm
    _ = j.val % T := by
          rw [Nat.one_mul]
    _ = j.val := Nat.mod_eq_of_lt j.isLt

theorem affinePerm_injective {T A : Nat} (hT : 0 < T) (hcop : Nat.Coprime A T) :
    Function.Injective (affinePerm T A hT) := by
  intro i₁ i₂ h
  have h1 := congrArg (affinePermInv T A hT) h
  rw [affinePerm_left_inv hT hcop i₁, affinePerm_left_inv hT hcop i₂] at h1
  exact h1

theorem affinePerm_surjective {T A : Nat} (hT : 0 < T) (hcop : Nat.Coprime A T) :
    Function.Surjective (affinePerm T A hT) := by
  intro j
  exact ⟨affinePermInv T A hT j, affinePerm_right_inv hT hcop j⟩

/-! ### 3. Half-Open Interval Coverage Checker (O(|ivs|) sweep) -/

/-- A half-open interval `[lo, hi)` of logical task indices. -/
structure Interval where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

/-- Sweeps a list of intervals from `pos` up to `target`, accepting contiguous or
    overlapping intervals whenever each next interval starts at or before the frontier `pos`. -/
def coversFrom (pos target : Nat) : List Interval → Bool
  | [] => decide (target ≤ pos)
  | iv :: rest =>
      if iv.lo ≤ pos then
        coversFrom (max pos iv.hi) target rest
      else
        false

/-- Executable check that `ivs` covers every index in `[0, T)`. -/
def coversCheck (T : Nat) (ivs : List Interval) : Bool :=
  coversFrom 0 T ivs

theorem coversFrom_sound :
    ∀ (ivs : List Interval) (pos target : Nat),
      coversFrom pos target ivs = true →
      ∀ i, pos ≤ i → i < target → ∃ iv ∈ ivs, iv.lo ≤ i ∧ i < iv.hi
  | [], pos, target, h, i, hpos, hlt => by
      dsimp only [coversFrom] at h
      rw [decide_eq_true_eq] at h
      omega
  | iv :: rest, pos, target, h, i, hpos, hlt => by
      dsimp only [coversFrom] at h
      split at h
      · rename_i hlo
        if hi : i < iv.hi then
          exact ⟨iv, List.mem_cons.2 (Or.inl rfl), by omega, hi⟩
        else
          have hpos' : max pos iv.hi ≤ i :=
            Nat.max_le.2 ⟨hpos, Nat.le_of_not_lt hi⟩
          obtain ⟨iv', hmem, hlo', hhi'⟩ :=
            coversFrom_sound rest (max pos iv.hi) target h i hpos' hlt
          exact ⟨iv', List.mem_cons.2 (Or.inr hmem), hlo', hhi'⟩
      · exact absurd h (by decide)

theorem coversCheck_sound (T : Nat) (ivs : List Interval)
    (h : coversCheck T ivs = true) :
    ∀ i, i < T → ∃ iv ∈ ivs, iv.lo ≤ i ∧ i < iv.hi :=
  fun i hlt => coversFrom_sound ivs 0 T h i (Nat.zero_le i) hlt

end U2rs.RangeCover
