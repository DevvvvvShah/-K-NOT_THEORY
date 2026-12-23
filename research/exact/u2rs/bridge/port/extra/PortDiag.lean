import L42.Col.Diagram
import Mathlib.Tactic.Common

/-! The two loops of `L42.Col.diagram` as a recursion, for the `do` elaborator of Lean v4.36.0 (which compiled
`l42ci`). The proofs in `lean44/L42/MathPath/Colour{Bridge,Code}.lean` were written for the v4.25.2 form. -/

set_option autoImplicit false

namespace PortDiag
open Lean42.Spec L42.Col

abbrev Ed := List (P2 × P2 × Int × Int)

def d0 : P2 × P2 × Int × Int := (⟨0, 0⟩, ⟨0, 0⟩, 0, 0)

def pr (ed : Ed) (a : Nat × Nat) : PairRes :=
  examine a.1 a.2 (ed.getD a.1 d0).1 (ed.getD a.1 d0).2.1 (ed.getD a.2 d0).1 (ed.getD a.2 d0).2.1
    (ed.getD a.1 d0).2.2.1 (ed.getD a.1 d0).2.2.2 (ed.getD a.2 d0).2.2.1 (ed.getD a.2 d0).2.2.2

def adjBad (ed : Ed) (a : Nat) : Prop :=
  sub2 (ed.getD a d0).2.1 (ed.getD a d0).1 = ⟨0, 0⟩ ∨
    cross2 (sub2 (ed.getD a d0).2.1 (ed.getD a d0).1)
        (sub2 (ed.getD ((a + 1) % ed.length) d0).2.1 (ed.getD ((a + 1) % ed.length) d0).1) = 0 ∧
      dot2 (sub2 (ed.getD a d0).2.1 (ed.getD a d0).1)
        (sub2 (ed.getD ((a + 1) % ed.length) d0).2.1 (ed.getD ((a + 1) % ed.length) d0).1) ≤ 0

instance (ed : Ed) : DecidablePred (adjBad ed) := fun a => by unfold adjBad; infer_instance

def scan (ed : Ed) : List (Nat × Nat) → List Crossing → Option (List Crossing)
  | [], acc => some acc
  | a :: rest, acc =>
    match pr ed a with
    | .none => scan ed rest acc
    | .bad => none
    | .crossing c => if acc.any (samePoint c) then none else scan ed rest (acc ++ [c])

theorem loop1 (P : Nat → Prop) [DecidablePred P]
    (f : Nat → Option (Option (List Crossing)) × Unit → Id (ForInStep (Option (Option (List Crossing)) × Unit)))
    (hf : ∀ i s, f i s = if P i then pure (.done (some none, ())) else pure (.yield (none, ()))) (l : List Nat) :
    forIn l (none, ()) f = (pure (if ∃ a ∈ l, P a then (some none, ()) else (none, ())) : Id _) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.forIn_cons, hf]
    by_cases h : P a
    · simp [h]
    · simp only [h, ite_false, pure_bind]
      rw [ih]
      simp [h]

theorem loop2 (ed : Ed)
    (f : Nat × Nat → Option (Option (List Crossing)) × List Crossing →
      Id (ForInStep (Option (Option (List Crossing)) × List Crossing)))
    (hf : ∀ a s, f a s = match pr ed a with
      | .none => pure (.yield (none, s.2))
      | .bad => pure (.done (some none, s.2))
      | .crossing c => if s.2.any (samePoint c) = true then pure (.done (some none, s.2))
          else pure (.yield (none, s.2 ++ [c])))
    (K : Option (Option (List Crossing)) × List Crossing → Id (Option (List Crossing)))
    (hK : ∀ s, K s = match s.1 with
      | some r => pure r
      | none => pure (some s.2))
    (l : List (Nat × Nat)) (acc : List Crossing) :
    Id.run (forIn l (none, acc) f >>= K) = scan ed l acc := by
  induction l generalizing acc with
  | nil => simp [scan, hK]
  | cons a rest ih =>
    rw [List.forIn_cons, hf]
    cases h : pr ed a with
    | none => simp only [scan, h, pure_bind]; exact ih acc
    | bad => simp [scan, h, hK]
    | crossing c =>
      by_cases hc : acc.any (samePoint c) = true
      · simp [scan, h, hc, hK]
      · simp only [scan, h, hc, ite_false, pure_bind]; exact ih (acc ++ [c])

theorem diagram_eq (D : V3) (w : List Nat) :
    diagram D w = if D.x = 0 ∨ D.y = 0 ∨ D.z = 0 then none else
      if (∃ a ∈ List.range (edgeData D w).length, adjBad (edgeData D w) a) then none
      else scan (edgeData D w) (nonAdjPairs (edgeData D w).length) [] := by
  unfold diagram
  by_cases h : D.x = 0 ∨ D.y = 0 ∨ D.z = 0
  · simp only [ite_eq_left h]; rfl
  · simp only [ite_eq_right h]
    rw [loop1 (adjBad (edgeData D w))]
    · by_cases hb : ∃ a ∈ List.range (edgeData D w).length, adjBad (edgeData D w) a
      · simp only [ite_eq_left hb, pure_bind]; rfl
      · simp only [ite_eq_right hb, pure_bind]
        refine loop2 (edgeData D w) _ ?_ _ ?_ _ []
        · intro a s
          rfl
        · intro s
          obtain ⟨_ | r, cs⟩ := s <;> rfl
    · intro i s
      rfl

end PortDiag
