import L42.MathPath.RcFast
import U2rs.Proofs.Face.Base
import U2rs.Proofs.Plane.Math
import U2rs.Proofs.Plane.FaceStep
import U2rs.Proofs.Travel.Req
import U2rs.Proofs.Travel.TravelMath
import U2rs.Proofs.Tau.Math

/-! Every definition that `U2rs` copied by hand from `L42.MathPath` (and `L42.LemmaM`) is equivalent to its
original, and the word predicates the node theorems of `U2rs` assume follow from `AllRules`. -/

set_option autoImplicit false

namespace U2rsBridge
open Lean42 Lean42.Spec Lean42.LemmaM L42 L42.SP

/-! ## Face and crankshaft (`Face/Base.lean`) -/

theorem faceArcG_eq : U2rs.Face.FaceArcG = Lean42.MathPath.FaceArcG := rfl
theorem crankOK_eq : U2rs.Face.CrankOK = Lean42.MathPath.CrankOK := rfl

/-! ## Outer rules, bad levels (`Plane/Math.lean`, `Travel/Req.lean`) -/

theorem cv_eq : U2rs.Travel.cv = Lean42.LemmaM.cv := rfl
theorem dist1_eq : U2rs.Travel.dist1 = Lean42.LemmaM.dist1 := rfl
theorem travel_outerRules_eq : U2rs.Travel.OuterRules = Lean42.MathPath.OuterRules := rfl
theorem travel_badLevel_eq : U2rs.Travel.BadLevel = Lean42.MathPath.BadLevel := rfl
theorem plane_badLevel_eq : U2rs.Plane.BadLevel = Lean42.MathPath.BadLevel := rfl

theorem natAbs_dist1 (u v : V3) :
    ((u.x - v.x).natAbs : Int) + ((u.y - v.y).natAbs : Int) + ((u.z - v.z).natAbs : Int) = Lean42.LemmaM.dist1 u v := by
  unfold Lean42.LemmaM.dist1
  simp only [Int.natCast_natAbs]

theorem outerRulesP_iff (w : List Nat) : U2rs.Plane.OuterRulesP w ↔ Lean42.MathPath.OuterRules w := by
  unfold U2rs.Plane.OuterRulesP Lean42.MathPath.OuterRules Lean42.LemmaM.cv
  simp only [← natAbs_dist1]

/-! ## Travel bounds (`Travel/TravelMath.lean`) -/

theorem uwalk_eq : U2rs.Travel.UWalk = Lean42.MathPath.UWalk := rfl

theorem pathLen_eq (l : List V3) : U2rs.Travel.pathLen l = Lean42.MathPath.pathLen l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [U2rs.Travel.pathLen, Lean42.MathPath.pathLen]
      rw [ih]
      rfl

theorem treeLen_eq : U2rs.Travel.treeLen = Lean42.MathPath.treeLen := rfl

theorem routeStmt_iff : U2rs.Travel.RouteStmt ↔ Lean42.MathPath.RouteStmt := by
  unfold U2rs.Travel.RouteStmt Lean42.MathPath.RouteStmt
  simp only [pathLen_eq, uwalk_eq]

theorem treeStmt_iff : U2rs.Travel.TreeStmt ↔ Lean42.MathPath.TreeStmt := by
  unfold U2rs.Travel.TreeStmt Lean42.MathPath.TreeStmt
  rfl

/-! ## What `AllRules` gives to the node theorems -/

theorem faceWord_of_allRules {w : List Nat} (h : Lean42.MathPath.AllRules w) (hl : w.length ≤ maxN%) :
    U2rs.Face.FaceWord w :=
  ⟨h.2.1.1.1, h.2.1.2.2.2, h.2.2.2.2, hl⟩

theorem planeOK_of_allRules {w : List Nat} (h : Lean42.MathPath.AllRules w) : PlaneOK w := h.2.2.1

theorem outerRulesP_of_allRules {w : List Nat} (h : Lean42.MathPath.AllRules w) : U2rs.Plane.OuterRulesP w :=
  (outerRulesP_iff w).2 h.2.2.2.1

/-- `Plane4OK` (`-plane4`, the conclusion of F2) from the face rule in `AllRules` -/
theorem plane4OK_of_allRules {w : List Nat} (h : Lean42.MathPath.AllRules w) : U2rs.Plane.Plane4OK w := by
  intro A hA a i j h1 h2 h3 h5 h6
  have hf := h.2.2.2.2
  constructor
  · apply Classical.byContradiction; intro hn
    refine hf A 1 hA (Or.inl rfl) a i j ⟨h1, h2, h3, fun k hk => ?_, h5, h6⟩
    have : ¬ crd A (vtx (rotate1^[a] w) k) < crd A (vtx (rotate1^[a] w) i) := fun c => hn ⟨k, hk, c⟩
    omega
  · apply Classical.byContradiction; intro hn
    refine hf A (-1) hA (Or.inr rfl) a i j ⟨h1, h2, h3, fun k hk => ?_, h5, h6⟩
    have : ¬ crd A (vtx (rotate1^[a] w) i) < crd A (vtx (rotate1^[a] w) k) := fun c => hn ⟨k, hk, c⟩
    omega

end U2rsBridge
