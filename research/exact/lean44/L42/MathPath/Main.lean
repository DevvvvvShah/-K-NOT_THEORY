/-
  The mathematics of the search, with no lemma left open.

  * `lower_bound_main`: the lower bound.  Inputs left: finite computations (`CompCert2`, `refCheck`) and, only for lengths
    searched with the plane test, that the target knot is prime (`PlanePrime`).
  * `one_word_all_rules`: for a prime knot type, ONE shortest word passes every pruning rule at once.  This is what makes
    the rules sound in combination and not only one by one.
-/
import L42.LemmaM.Main
import L42.MathPath.Prime
import L42.MathPath.ColourMain
import L42.MathPath.NormalFormMain
import L42.MathPath.Capstone
import L42.MathPath.Face2
import L42.MathPath.Travel

namespace Lean42.MathPath
open Lean42 Lean42.Spec Lean42.LemmaM L42 L42.Col L42.SP

theorem prime_planes : PlaneStmt := plane sweep geodesic runs

theorem lower_bound_main (t : Target) (w0 : List ℕ) (hw0 : IsPolygon w0) (hL : t.L ≤ maxL%)
    (href : ∀ qa ∈ t.qs, LQValid qa.1 ∧ refCheck qa.1 qa.2 w0 = true ∧ ∀ v ∈ qa.2, qa.1.p ^ qa.1.k < v)
    (rc : RunCfg) (hpos : ∀ n, 0 < rc.parts n) (hComp : CompCert2 t rc)
    (hprime : ∀ n, n < t.L → rc.plane n = true → PlanePrime (wpoly w0)) :
    ∀ w, KnotType (wpoly w0) w → t.L ≤ w.length :=
  lower_bound colour_invariant prime_planes t w0 hw0 hL href rc hpos hComp hprime

/-- onemax, outer stair and tauz, as properties of one word -/
def OuterRules (w : List ℕ) : Prop :=
  (∀ (A : ℕ) (p : ℤ), A < 3 → (∀ t, t < w.length → p ≤ crd A (vtx w t)) →
    (∃ t, t < w.length ∧ crd A (vtx w t) = p) → (∃ t, t < w.length ∧ p + 2 ≤ crd A (vtx w t)) →
    4 ≤ crossCount w A p ∨ 4 ≤ crossCount w A (p + 1)) ∧
  (∀ (A : ℕ) (q : ℤ), A < 3 → (∀ t, t < w.length → crd A (vtx w t) ≤ q) →
    (∃ t, t < w.length ∧ crd A (vtx w t) = q) → (∃ t, t < w.length ∧ crd A (vtx w t) ≤ q - 2) →
    4 ≤ crossCount w A (q - 1) ∨ 4 ≤ crossCount w A (q - 2)) ∧
  (∀ (A : ℕ) (σ q : ℤ), A < 3 → (σ = 1 ∨ σ = -1) →
    (∀ t, t < w.length → σ * crd A (vtx w t) ≤ q) → (∃ t, t < w.length ∧ σ * crd A (vtx w t) = q) →
    (∃ t, t < w.length ∧ σ * crd A (vtx w t) < q) →
    crossCount w A (if σ = 1 then q - 1 else -q) < 4 →
    ∃ a m, a < w.length ∧ m + 2 ≤ w.length ∧
      (∀ t, t < w.length → (σ * crd A (cv w a t) = q ↔ t ≤ m)) ∧
      (m : ℤ) = dist1 (cv w a m) (cv w a 0) ∧
      ∀ i j, i < m → j < m → dir w ((a + i) % w.length) ≠ rev (dir w ((a + j) % w.length))) ∧
  (∀ (k j : ℕ), k < w.length → j < w.length → (∀ t, t < w.length → 0 ≤ (vtx w t).z) →
    (∃ t, t < w.length ∧ 0 < (vtx w t).z) → (∀ s, s < k → dir w s = 0) → dir w k ≠ 0 →
    (k = 0 → dir w (w.length - 1) ≠ 1) → (vtx w j).y = 0 → (vtx w j).z = 0 → (k : ℤ) < (vtx w j).x →
    4 ≤ crossCount w 2 0)

theorem one_word_all_rules (P : List Pt) (hP : PlanePrime P) (w0 : List ℕ) (h0 : KnotType P w0) :
    ∃ w, KnotType P w ∧ w.length ≤ w0.length ∧ (∀ u, KnotType P u → w.length ≤ u.length) ∧
      (w.length = 4 ∨ (Survive2 w ∧ Irred w ∧ L42.SP.NoFace w ∧ CrankOK w)) ∧
      PlaneOK w ∧ OuterRules w ∧
      (∀ (A : ℕ) (σ : ℤ), A < 3 → (σ = 1 ∨ σ = -1) → ∀ a i j, ¬ FaceArcG (rotate1^[a] w) A σ i j) := by
  obtain ⟨w, hw, hl, hmin, hnf⟩ := joint_normal_form P w0 h0
  have hs : Shortest P w := ⟨hw, hmin⟩
  exact ⟨w, hw, hl, hmin, hnf, prime_planes P hP w hw hmin,
    ⟨onemax_bottom P w hs, onemax_top P w hs, outer_stair P w hs, tauz_crossings P w hs⟩,
    fun A σ hA hσ a i j => no_faceG_cyclic (knotClass P) hw hmin hA hσ a i j⟩

#print axioms lower_bound_main
#print axioms one_word_all_rules
#print axioms route
#print axioms tree
#print axioms window

end Lean42.MathPath
