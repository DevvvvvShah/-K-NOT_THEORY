/-
  The crankshaft move as one statement about words (proved in Crank.lean); the joint normal form is derived from it in
  Joint.lean.
-/
import L42.MathPath.Defs

namespace Lean42.MathPath
open Lean42 Lean42.Spec Lean42.LemmaM

/-- the word with the hat u b^k d, and the word with the hat turned to the side c -/
def hatW (pre : List ℕ) (k b : ℕ) (post : List ℕ) : List ℕ := pre ++ 4 :: (List.replicate k b ++ 5 :: post)
def turnW (pre : List ℕ) (k b c : ℕ) (post : List ℕ) : List ℕ := pre ++ c :: (List.replicate k b ++ rev c :: post)

/-- turning the hat about its base line keeps the knot type if the k + 1 new points are free -/
def CrankMoveStmt : Prop :=
  ∀ (pre post : List ℕ) (k b c : ℕ), 1 ≤ k → b < 4 → c < 4 → axis c ≠ axis b →
    6 ≤ (hatW pre k b post).length → IsPolygon (hatW pre k b post) →
    (∀ t, t ≤ k → vtx (hatW pre k b post) (pre.length + 1 + t) - unit 4 + unit c ∉ vset (hatW pre k b post)) →
    IsPolygon (turnW pre k b c post) ∧ Equiv (wpoly (hatW pre k b post)) (wpoly (turnW pre k b c post))

end Lean42.MathPath
