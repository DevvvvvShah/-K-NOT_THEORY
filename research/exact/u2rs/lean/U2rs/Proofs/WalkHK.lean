import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Bitwise

/-! # The Held-Karp bound of the walk search, in the abstract (surface D, item 5 of `SPRINT.md`)

Rust's walk search keeps a table `B[s][l]` (`w_bv`): `s` is a set of obligations (a bit set), `l` a site.
`B[s][l]` should be a lower bound on the number of steps of any walk that starts at site `l`, meets a site of
every obligation in `s`, and then reaches the end cell. The table is filled by
`B[0][l] = E l` (a lower bound on the distance from site `l` to the end) and
`B[s][l] = min_j (D j l + B[s \ cov j][j])` over the sites `j` that cover part of `s`,
where `D j l` is a lower bound on the steps between sites `l` and `j`, and `cov j` is the set of obligations
that site `j` belongs to.

Why it is a lower bound: follow the walk from `l`; let `j` be the first site it meets that covers part of `s`
(possibly `l` itself, then `D l l = 0`). Up to `j` it makes at least `D j l` steps; from `j` on it still has to
meet every obligation of `s` that `j` does not cover (none of them was met before `j`, by the choice of `j`),
so by induction it makes at least `B[s \ cov j][j]` more steps.

Here the walk is a function `q : Nat → Nat` from step index to cell, and the table is any function that
satisfies the two inequalities above (Rust's table is the minimum, so it satisfies them).
-/

set_option maxRecDepth 20000

namespace U2rs.WalkHK

/-- the obligations of `s` that site `j` does not cover (Rust: `s & !c`) -/
def rest (s c : Nat) : Nat := s ^^^ (s &&& c)

theorem testBit_rest {s c o : Nat} : (rest s c).testBit o = (s.testBit o && !c.testBit o) := by
  unfold rest; simp only [Nat.testBit_xor, Nat.testBit_and]
  cases s.testBit o <;> cases c.testBit o <;> rfl

theorem rest_le (s c : Nat) : rest s c ≤ s := by
  apply Nat.le_of_testBit
  intro i h
  rw [testBit_rest] at h
  cases hs : s.testBit i <;> simp_all

theorem rest_lt {s c : Nat} (h : s &&& c ≠ 0) : rest s c < s := by
  refine lt_of_le_of_ne (rest_le s c) fun heq => h ?_
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (fun x => x.testBit i) heq
  simp only [testBit_rest, Nat.testBit_and, Nat.zero_testBit] at this ⊢
  cases hs : s.testBit i <;> cases hc : c.testBit i <;> simp_all

section
variable (m R : Nat) (cell cov : Nat → Nat) (D : Nat → Nat → Nat) (E : Nat → Nat) (B : Nat → Nat → Nat)
  (q : Nat → Nat)

/-- the walk meets, at some index in `[a, R]`, a site that covers obligation `o` -/
def Meets (a o : Nat) : Prop := ∃ t j, a ≤ t ∧ t ≤ R ∧ j < m ∧ q t = cell j ∧ (cov j).testBit o = true

theorem hk_bound (lo : Nat)
    (h0 : ∀ l, B 0 l ≤ E l)
    (hrec : ∀ s l j, s ≠ 0 → j < m → s &&& cov j ≠ 0 → B s l ≤ D j l + B (rest s (cov j)) j)
    (hD : ∀ i j a b, lo ≤ a → a ≤ b → b ≤ R → i < m → j < m → q a = cell i → q b = cell j → D j i ≤ b - a)
    (hE : ∀ i a, a ≤ R → i < m → q a = cell i → E i ≤ R - a) :
    ∀ s l a, lo ≤ a → l < m → a ≤ R → q a = cell l → (∀ o, s.testBit o = true → Meets m R cell cov q a o) →
      B s l ≤ R - a := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro l a hlo hl ha hq hcov
    by_cases hs : s = 0
    · subst hs; exact le_trans (h0 l) (hE l a ha hl hq)
    -- some obligation o of s, and the first index after a where the walk meets a site covering part of s
    have hex : ∃ o, s.testBit o = true := by
      refine Classical.byContradiction fun hno => hs ?_
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.zero_testBit]
      cases h : s.testBit i
      · rfl
      · exact absurd ⟨i, h⟩ hno
    obtain ⟨o, ho⟩ := hex
    have hP : ∃ n, ∃ j, a + n ≤ R ∧ j < m ∧ q (a + n) = cell j ∧ s &&& cov j ≠ 0 := by
      obtain ⟨t, j, h1, h2, h3, h4, h5⟩ := hcov o ho
      refine ⟨t - a, j, by omega, h3, by rw [show a + (t - a) = t by omega]; exact h4, ?_⟩
      intro h0'
      have := congrArg (fun x => x.testBit o) h0'
      simp [Nat.testBit_and, ho, h5] at this
    classical
    let n := Nat.find hP
    obtain ⟨j, hn1, hj, hqj, hsj⟩ := Nat.find_spec hP
    have hmin : ∀ n' < n, ¬ ∃ j, a + n' ≤ R ∧ j < m ∧ q (a + n') = cell j ∧ s &&& cov j ≠ 0 :=
      fun n' h => Nat.find_min hP h
    -- the rest of the obligations is met from index a + n on
    have hcov' : ∀ o', (rest s (cov j)).testBit o' = true → Meets m R cell cov q (a + n) o' := by
      intro o' ho'
      rw [testBit_rest] at ho'
      have ho's : s.testBit o' = true := by cases h : s.testBit o' <;> simp_all
      obtain ⟨t, j', h1, h2, h3, h4, h5⟩ := hcov o' ho's
      refine ⟨t, j', ?_, h2, h3, h4, h5⟩
      refine Classical.byContradiction fun hlt => ?_
      have hlt' : t - a < n := by omega
      refine hmin (t - a) hlt' ⟨j', by omega, h3, by rw [show a + (t - a) = t by omega]; exact h4, ?_⟩
      intro h0'
      have := congrArg (fun x => x.testBit o') h0'
      simp [Nat.testBit_and, ho's, h5] at this
    have h1 := hrec s l j hs hj hsj
    have h2 := ih (rest s (cov j)) (rest_lt hsj) j (a + n) (by omega) hj hn1 hqj hcov'
    have h3 := hD l j a (a + n) hlo (by omega) hn1 hl hj hq hqj
    omega

end

end U2rs.WalkHK
