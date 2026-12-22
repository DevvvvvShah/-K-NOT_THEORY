/-
  One shortest word passes every normal-form rule at once, the crankshaft rule included: `JointStmt`, no hypotheses.
-/
import L42.MathPath.Crank
import L42.MathPath.Joint

namespace Lean42.MathPath

theorem joint_normal_form : JointStmt := Joint.joint Crank.crankMove

end Lean42.MathPath
