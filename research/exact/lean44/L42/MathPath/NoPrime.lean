/-
  The same results with no assumption that the knot is prime, for the search without the interior plane rule
  (Lemma 3: `-prime`, and what builds on it).  All other rules stay: normal form, tau, library, faces, crankshaft, Lemma M, onemax,
  outer stair, tauz.
-/
import L42.MathPath.Cuts

set_option autoImplicit false

namespace Lean42.MathPath
open Lean42 Lean42.Spec Lean42.LemmaM L42 L42.Col L42.SP

/-- a shortest word of the knot type P that passes all rules except the interior plane rule -/
def GoodNP (P : List Pt) (w : List ℕ) : Prop :=
  KnotType P w ∧ (∀ u, KnotType P u → w.length ≤ u.length) ∧
  (Survive2 w ∧ Irred w ∧ L42.SP.NoFace w ∧ CrankOK w) ∧ OuterRules w ∧
  (∀ (A : ℕ) (σ : ℤ), A < 3 → (σ = 1 ∨ σ = -1) → ∀ a i j, ¬ FaceArcG (rotate1^[a] w) A σ i j)

theorem search_finds_any_knot (P : List Pt) (w0 : List ℕ) (h0 : KnotType P w0)
    (side : List ℕ → List ℕ → Bool) (cut : ℕ → List ℕ → List ℕ → Prop) (hs : ∀ N, SoundCut (GoodNP P) (cut N) N) :
    ∃ w, KnotType P w ∧ w.length ≤ w0.length ∧ (∀ u, KnotType P u → w.length ≤ u.length) ∧
      (w.length = 4 ∨ ∃ h t, Reached side (cut w.length) w.length h t ∧ w = h ++ t) := by
  obtain ⟨w, hw, hl, hmin, hnf⟩ := joint_normal_form P w0 h0
  have hsh : Shortest P w := ⟨hw, hmin⟩
  refine ⟨w, hw, hl, hmin, hnf.imp id fun hn => ?_⟩
  exact reaches (hs _) (w := w) ⟨hw, hmin, hn,
    ⟨onemax_bottom P w hsh, onemax_top P w hsh, outer_stair P w hsh, tauz_crossings P w hsh⟩,
    fun A σ hA hσ a i j => no_faceG_cyclic (knotClass P) hw hmin hA hσ a i j⟩ hw.1.2.1 rfl

theorem lower_bound_any_knot (t : Target) (w0 : List ℕ) (hw0 : IsPolygon w0)
    (href : ∀ qa ∈ t.qs, LQValid qa.1 ∧ refCheck qa.1 qa.2 w0 = true ∧ ∀ v ∈ qa.2, qa.1.p ^ qa.1.k < v)
    (side : List ℕ → List ℕ → Bool) (cut : ℕ → List ℕ → List ℕ → Prop)
    (hs : ∀ N, SoundCut (GoodNP (wpoly w0)) (cut N) N)
    (hsep : ∀ w, IsPolygon w → w.length < t.L →
      (w.length = 4 ∨ ∃ h u, Reached side (cut w.length) w.length h u ∧ w = h ++ u) →
      ∃ qa ∈ t.qs, ∃ D ∈ colDirs, ∃ cs, diagram D w = some cs ∧ colCount qa.1 cs ∉ qa.2) :
    ∀ w, KnotType (wpoly w0) w → t.L ≤ w.length := by
  intro u hu
  obtain ⟨w, hw, -, hmin, hr⟩ := search_finds_any_knot _ u hu side cut hs
  refine le_trans ?_ (hmin u hu)
  by_contra hlt
  obtain ⟨qa, hqa, D, hD, cs, hcs, hnot⟩ := hsep w hw.1 (by omega) hr
  exact hnot (colour_invariant t w0 hw0 href qa hqa D hD w cs hw hcs)

/-- the certified Lean search without the plane test: no primeness -/
theorem lower_bound_main_any_knot (t : Target) (w0 : List ℕ) (hw0 : IsPolygon w0) (hL : t.L ≤ maxL%)
    (href : ∀ qa ∈ t.qs, LQValid qa.1 ∧ refCheck qa.1 qa.2 w0 = true ∧ ∀ v ∈ qa.2, qa.1.p ^ qa.1.k < v)
    (rc : RunCfg) (hpos : ∀ n, 0 < rc.parts n) (hComp : CompCert2 t rc) (hoff : ∀ n, n < t.L → rc.plane n = false) :
    ∀ w, KnotType (wpoly w0) w → t.L ≤ w.length :=
  lower_bound_main t w0 hw0 hL href rc hpos hComp fun n h1 h2 => by rw [hoff n h1] at h2; cases h2

#print axioms search_finds_any_knot
#print axioms lower_bound_any_knot
#print axioms lower_bound_main_any_knot

end Lean42.MathPath
