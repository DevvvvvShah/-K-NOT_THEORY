/-
  L42.RangePerm — Formal verification of `affine-phi-v1` bijection and permuted
  liquid-range interval covering for the PanDMONium search engine.

  Design invariants:
  * Zero `sorry`, zero `admit`, zero Mathlib imports, zero extra axioms
    (compiles in pure Lean 4 core `Init`; only standard kernel axioms at most).
  * Matches `map_task_idx` in `research/exact/u2rs/src/driver.rs` (lines 78–89)
    for all `T > 0` (including the `T = 1, A = 0` boundary where `Nat.gcd 0 1 = 1`).
  * Lives under `namespace L42.RangePerm` so it coexists cleanly with `L42.Final`'s
    `L42.Interval` / `L42.coversCheck` in the same file.
  * Provides `verifyRangeCert` (discharged by kernel `rfl` / `decide`, never
    `native_decide`) and `verifyRangeCert_sound` / `verifyRangeCert_sound_eq`
    for direct invocation by `cert_gen.py`.
-/

universe u v

/-- A function is bijective iff it is both injective and surjective.
    (`Function.Injective` and `Function.Surjective` are in Lean 4 core `Init.Data.Function`.
    If importing Mathlib in the same environment, remove this 2-line definition so
    `Function.Bijective` resolves directly to `Mathlib.Logic.Function.Defs`.) -/
def _root_.Function.Bijective {α : Sort u} {β : Sort v} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

namespace L42.RangePerm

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

/-- Main bijection theorem for `affine-phi-v1`: whenever `0 < T` and `Nat.Coprime A T`,
    `i ↦ (A * i) mod T` is a bijection on `Fin T`. -/
theorem affinePerm_bijective {T A : Nat} (hT : 0 < T) (hcop : Nat.Coprime A T) :
    Function.Bijective (affinePerm T A hT) :=
  ⟨affinePerm_injective hT hcop, affinePerm_surjective hT hcop⟩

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

/-! ### 4. Permuted Interval Cover Theorem -/

/-- Permuted Interval Cover Theorem:
    If `ivs` covers `[0, tasks.length)` and `P` holds on every permuted task
    `tasks.get (affinePerm tasks.length A hT ⟨i, hi⟩)` for every `[lo, hi) ∈ ivs`
    and `lo ≤ i < hi` (with `i < tasks.length`), then `P` holds for every `x ∈ tasks`. -/
theorem permuted_interval_cover
    {α : Type u} (tasks : List α) (hT : 0 < tasks.length)
    (A : Nat) (hcop : Nat.Coprime A tasks.length)
    (ivs : List Interval) (hcov : coversCheck tasks.length ivs = true)
    (P : α → Prop)
    (hP : ∀ iv ∈ ivs, ∀ (i : Nat) (hi : i < tasks.length),
      iv.lo ≤ i → i < iv.hi →
      P (tasks.get (affinePerm tasks.length A hT ⟨i, hi⟩))) :
    ∀ x ∈ tasks, P x := by
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hx
  obtain ⟨i, hi_eq⟩ := (affinePerm_bijective hT hcop).2 j
  obtain ⟨iv, hmem, hlo, hhi⟩ := coversCheck_sound tasks.length ivs hcov i.val i.isLt
  have h := hP iv hmem i.val i.isLt hlo hhi
  change P (tasks.get (affinePerm tasks.length A hT i)) at h
  rw [hi_eq] at h
  exact h

/-- Explicit-length variant of `permuted_interval_cover` taking `hLen : tasks.length = T`
    so callers with a literal task count `T` avoid manual `Fin.cast` plumbing. -/
theorem permuted_interval_cover_eq
    {α : Type u} (tasks : List α) {T : Nat} (hLen : tasks.length = T)
    (hT : 0 < T) (A : Nat) (hcop : Nat.Coprime A T)
    (ivs : List Interval) (hcov : coversCheck T ivs = true)
    (P : α → Prop)
    (hP : ∀ iv ∈ ivs, ∀ (i : Nat) (hi : i < T),
      iv.lo ≤ i → i < iv.hi →
      P (tasks.get (Fin.cast hLen.symm (affinePerm T A hT ⟨i, hi⟩)))) :
    ∀ x ∈ tasks, P x := by
  cases hLen
  exact permuted_interval_cover tasks hT A hcop ivs hcov P hP

/-! ### 5. Executable Certificate Checker & End-to-End Soundness Bridge -/

/-- Executable Boolean certificate checker for `affine-phi-v1` liquid-range campaigns.
    Checks:
      1. `0 < T` (non-empty prefix table),
      2. `Nat.gcd A T == 1` (`A` is coprime to `T`, ensuring bijectivity),
      3. `coversCheck T ivs` (the verified intervals cover all of `[0, T)`).

    Intended to be discharged in generated Lean certificates (`cert_gen.py`) by `rfl`
    or `decide` (never `native_decide`, keeping zero extra axioms). -/
def verifyRangeCert (T A : Nat) (ivs : List Interval) : Bool :=
  decide (0 < T) && ((Nat.gcd A T == 1) && coversCheck T ivs)

theorem verifyRangeCert_spec {T A : Nat} {ivs : List Interval}
    (h : verifyRangeCert T A ivs = true) :
    0 < T ∧ Nat.Coprime A T ∧ coversCheck T ivs = true := by
  unfold verifyRangeCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h

/-- Soundness of `verifyRangeCert`:
    A single closed Boolean check `verifyRangeCert tasks.length A ivs = true` together
    with per-interval verification of `P` on the `affine-phi-v1`-permuted task indices
    proves `∀ x ∈ tasks, P x`. -/
theorem verifyRangeCert_sound
    {α : Type u} (tasks : List α) (A : Nat) (ivs : List Interval)
    (hcert : verifyRangeCert tasks.length A ivs = true)
    (P : α → Prop)
    (hP : ∀ iv ∈ ivs, ∀ (i : Nat) (hi : i < tasks.length),
      iv.lo ≤ i → i < iv.hi →
      P (tasks.get ⟨(A * i) % tasks.length,
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)⟩)) :
    ∀ x ∈ tasks, P x := by
  obtain ⟨hT, hcop, hcov⟩ := verifyRangeCert_spec hcert
  exact permuted_interval_cover tasks hT A hcop ivs hcov P fun iv hmem i hi hlo hhi =>
    hP iv hmem i hi hlo hhi

/-- Explicit-length variant of `verifyRangeCert_sound` directly usable by `cert_gen.py`
    when `T` is a concrete numeral from `u2rs -count-tasks` and `hLen : tasks.length = T`. -/
theorem verifyRangeCert_sound_eq
    {α : Type u} (tasks : List α) {T : Nat} (hLen : tasks.length = T)
    (A : Nat) (ivs : List Interval)
    (hcert : verifyRangeCert T A ivs = true)
    (P : α → Prop)
    (hP : ∀ iv ∈ ivs, ∀ (i : Nat) (hi : i < T),
      iv.lo ≤ i → i < iv.hi →
      P (tasks.get ⟨(A * i) % T,
        hLen.symm ▸ Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)⟩)) :
    ∀ x ∈ tasks, P x := by
  cases hLen
  exact verifyRangeCert_sound tasks A ivs hcert P hP

/-! ### 6. Kernel-Reduced Self-Checks (0 Axioms) -/

section SelfChecks

private example : verifyRangeCert 10 7 [⟨0, 4⟩, ⟨3, 7⟩, ⟨7, 10⟩] = true := rfl
private example : verifyRangeCert 10 6 [⟨0, 4⟩, ⟨3, 7⟩, ⟨7, 10⟩] = false := rfl
private example : verifyRangeCert 10 7 [⟨0, 4⟩, ⟨5, 10⟩] = false := rfl
private example : verifyRangeCert 1 0 [⟨0, 1⟩] = true := rfl
private example : verifyRangeCert 0 1 [] = false := rfl

end SelfChecks

end L42.RangePerm
