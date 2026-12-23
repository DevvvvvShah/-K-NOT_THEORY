/-
  The per-step tests of the kernel (`step_nf_ok`, `step_geom_ok`, `step_start_ok`, `child_count_ok`) and the walk
  test (`gwalk3`), as statements about a shortest word that passes all rules.  A test is sound when such a
  completion of a node always passes it; `rcFast_survivor` then gives one representative per prime knot type.
-/
import L42.MathPath.Walk

set_option autoImplicit false

namespace Lean42.MathPath
open Lean42 Lean42.Spec Lean42.LemmaM L42 L42.Col L42.SP

/-- the first letter is not u (4), and the word starts with the smaller of the two letters at the origin -/
theorem start_rules {w : List ℕ} (hs : Survive w) : dir w 0 < rev (dir w (w.length - 1)) ∧ dir w 0 ≠ 4 := by
  obtain ⟨hp, hlex, hstart, -⟩ := hs
  refine ⟨hstart, fun h4 => ?_⟩
  have h4' := hp.1
  have hl : dir w (w.length - 1) < 6 := dir_lt6 hp _
  have hrev : rev (dir w (w.length - 1)) = 5 := by
    have : rev (dir w (w.length - 1)) < 6 := L42.SP.rev_lt hl
    omega
  have hlast : dir w (w.length - 1) = 4 := by
    have inv : ∀ a < 6, rev (rev a) = a := by decide
    rw [← inv _ hl, hrev]; decide
  -- then v_{n-1} lies below the origin
  have e := LemmaM.vtx_succ w (w.length - 1) (by omega)
  rw [show w.length - 1 + 1 = w.length by omega, hp.2.2.1, hlast] at e
  have hz : (vtx w (w.length - 1)).z + (unit 4).z = 0 := by
    have := congrArg V3.z e
    rw [V3.add_z] at this
    exact this.symm
  have hu : (unit 4).z = 1 := by decide
  have := hlex (w.length - 1) (by omega) (by omega)
  unfold LexPos at this
  omega

/-- `child_count_ok`: with c the letters placed so far, C the final sorted counts and r ≥ 1 letters to place
    (this one included) -/
theorem count_rule {cx cy cz Cx Cy Cz n r : ℕ} (hzy : Cz ≤ Cy) (hyx : Cy ≤ Cx) (hn : Cx + Cy + Cz = n)
    (hx : cx ≤ Cx) (hy : cy ≤ Cy) (hz : cz ≤ Cz) (hrem : (Cx - cx) + (Cy - cy) + (Cz - cz) ≤ r - 1) :
    2 * max cy cz + cz ≤ n ∧ cz ≤ cy + (r - 1) ∧ cy ≤ cx + (r - 1) := by
  omega

/-- **The walk test.**  At a node with H head and T tail letters, the gap of a shortest word that passes all
    rules is a walk the kernel's test must accept: it has the remaining length, unit steps, free interior cells,
    never doubles back, and visits every open obligation (so any selection of them). -/
theorem walk_witness {w : List ℕ} (hw : IsPolygon w) (hirr : Irred w) (h6 : 6 ≤ w.length) {H T : ℕ}
    (hHT : H + T < w.length) (obs : List (List V3)) (hob : ∀ ob ∈ obs, ∃ x ∈ ob, x ∈ vset w)
    (hfree : ∀ ob ∈ obs, ∀ x ∈ ob, FreeAt w H T x) :
    ∃ f : ℕ → V3, f 0 = vtx w H ∧ f (w.length - H - T) = vtx w (w.length - T) ∧
      ExactWalk f (w.length - H - T) ∧ (∀ i, 0 < i → i < w.length - H - T → FreeAt w H T (f i)) ∧
      (∀ i, i + 2 ≤ w.length - H - T → dir w (H + i + 1) ≠ rev (dir w (H + i))) ∧
      (∀ i, i + 3 ≤ w.length - H - T → dir w (H + i + 2) ≠ rev (dir w (H + i))) ∧
      (∀ ob ∈ obs, ∃ x ∈ ob, ∃ i, i ≤ w.length - H - T ∧ f i = x) := by
  refine ⟨fun i => vtx w (H + i), rfl, congrArg (vtx w) (show H + (w.length - H - T) = w.length - T by omega),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact exact_vtx hw (H + t) (by omega)
  · intro i h0 hi
    exact free_interior hw (by omega) (by omega)
  · intro i hi
    exact no_back hw (by omega)
  · intro i hi
    exact no_hook hw hirr h6 (by omega)
  · intro ob ho
    exact gap_obligations (H := H) (T := T) (by omega) ob (hob ob ho)
      (fun x hx i hi hp => hfree ob ho x hx i hi hp)

end Lean42.MathPath
