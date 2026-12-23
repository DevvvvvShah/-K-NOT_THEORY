/-
  The colour counts are knot invariants: `ColourStmt` without hypotheses.
-/
import L42.MathPath.Colour
import L42.MathPath.ColourBridge
import L42.MathPath.ColourCode

namespace Lean42.MathPath

theorem colour_invariant : ColourStmt := colour regStmt bridgeStmt codeStmt

end Lean42.MathPath
