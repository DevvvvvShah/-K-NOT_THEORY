/-
  The colour counts are knot invariants: `ColourStmt` without hypotheses.
-/
import L42.MathPath.Colour
import L42.MathPath.ColourBridge
import L42.MathPath.ColourCode

namespace Lean42.MathPath

/-- The colour counts of linear (Alexander) quandles are invariant under `Equiv`.

References (from memory, not confirmed): R. H. Crowell, R. H. Fox, *Introduction to Knot Theory*, 1963 (Fox
colourings); D. Joyce, *J. Pure Appl. Algebra* 23 (1982) 37-65, and S. V. Matveev, *Mat. Sb.* 119 (1982) (quandles). -/
theorem colour_invariant : ColourStmt := colour regStmt bridgeStmt codeStmt

end Lean42.MathPath
