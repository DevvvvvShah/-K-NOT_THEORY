/-
  Capstone for `--preset rcFast` (prime knots).  For every prime knot type that has a word at all, one shortest
  word passes every rule at once (`one_word_all_rules`), and therefore every test of the kernel:

  * the letter and start-of-word tests at every position (`no_back`, `no_hook`, `start_rules`),
  * the walk test at every node, for every set of open obligations, so for any cap and any choice of them
    (`walk_witness`, `gap_heuristic`, `tail_leg`, `wc_sorted`),
  * the node bounds of MathPath/Cuts, which hold for every such word (`gap_owed`, `gap_route_planes`,
    `gap_window`, `gap_axis`, `three_axes`, `gap_obligations`, `gap_route`, `gap_tree`, `crank_cells`,
    `lib_cells`, `ray_cells`).

  `MathPath/Pruned.pruned_search_finds` then says that a search cutting only by sound tests reaches it.
-/
import L42.MathPath.StepTests
import L42.MathPath.Cuts

set_option autoImplicit false

namespace Lean42.MathPath
open Lean42 Lean42.Spec Lean42.LemmaM L42 L42.Col L42.SP

theorem rcFast_survivor (P : List Pt) (hP : PlanePrime P) (w0 : List ℕ) (h0 : KnotType P w0) :
    ∃ w, KnotType P w ∧ w.length ≤ w0.length ∧ (∀ u, KnotType P u → w.length ≤ u.length) ∧
      (w.length = 4 ∨
        (AllRules w ∧
          (∀ i, i + 2 ≤ w.length → dir w (i + 1) ≠ rev (dir w i)) ∧
          (∀ i, i + 3 ≤ w.length → dir w (i + 2) ≠ rev (dir w i)) ∧
          (dir w 0 < rev (dir w (w.length - 1)) ∧ dir w 0 ≠ 4) ∧
          (∀ H T, H + T < w.length → ∀ obs : List (List V3), (∀ ob ∈ obs, ∃ x ∈ ob, x ∈ vset w) →
            (∀ ob ∈ obs, ∀ x ∈ ob, FreeAt w H T x) →
            ∃ f : ℕ → V3, f 0 = vtx w H ∧ f (w.length - H - T) = vtx w (w.length - T) ∧
              ExactWalk f (w.length - H - T) ∧ (∀ i, 0 < i → i < w.length - H - T → FreeAt w H T (f i)) ∧
              (∀ i, i + 2 ≤ w.length - H - T → dir w (H + i + 1) ≠ rev (dir w (H + i))) ∧
              (∀ i, i + 3 ≤ w.length - H - T → dir w (H + i + 2) ≠ rev (dir w (H + i))) ∧
              (∀ ob ∈ obs, ∃ x ∈ ob, ∃ i, i ≤ w.length - H - T ∧ f i = x)))) := by
  obtain ⟨w, hw, hl, hmin, h4, hpl, hout, hf⟩ := one_word_all_rules P hP w0 h0
  refine ⟨w, hw, hl, hmin, ?_⟩
  rcases h4 with h4 | ⟨h2, hirr, hnf, hcr⟩
  · exact Or.inl h4
  by_cases hn4 : w.length = 4
  · exact Or.inl hn4
  right
  have hpoly : IsPolygon w := h2.1.1
  have h6 : 6 ≤ w.length := by
    have h1 := hpoly.1
    have h2' := isPolygon_length_even w hpoly
    omega
  have hall : AllRules w := ⟨hpoly, ⟨h2, hirr, hnf, hcr⟩, hpl, hout, hf⟩
  refine ⟨hall, fun i hi => no_back hpoly hi, fun i hi => no_hook hpoly hirr h6 hi, start_rules h2.1,
    fun H T hHT obs hob hfree => ?_⟩
  exact walk_witness hpoly hirr h6 hHT obs hob hfree

end Lean42.MathPath
