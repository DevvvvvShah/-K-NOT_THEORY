/-
  Lemma M, onemax, the outer stair rule and the tau ray crossings, with no hypotheses left.
-/
import L42.LemmaM.Sweep
import L42.LemmaM.TiltSimple
import L42.LemmaM.TiltEquiv
import L42.LemmaM.Geodesic
import L42.LemmaM.Runs
import L42.LemmaM.Rules
import L42.LemmaM.Reduce
import L42.LemmaM.Assembly
import L42.LemmaM.Tauz

namespace Lean42.LemmaM

theorem lemma_M : LemmaMStmt := Red.lemmaM (norm sweep tiltSimple (tiltEquiv tiltSimple) geodesic)
theorem onemax_bottom : OnemaxBotStmt := onemaxBot lemma_M runs
theorem onemax_top : OnemaxTopStmt := onemaxTop lemma_M runs
theorem outer_stair : OuterStairStmt := outerStair lemma_M runs
theorem tauz_crossings : Tauz.TauzStmt := Tauz.tauz outer_stair

#print axioms lemma_M
#print axioms onemax_bottom
#print axioms onemax_top
#print axioms outer_stair
#print axioms tauz_crossings

end Lean42.LemmaM
