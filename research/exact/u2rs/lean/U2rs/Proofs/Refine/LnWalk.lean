import U2rs.Proofs.Refine.LnGen

/-! # `gwalk3` from `gwalk3_body` for the vector lengths (in a file of its own: the tactic `kk` of several frame
frameworks would clash) -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow
open u2rs

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace U2rs.Ln
open U2rs.Main

theorem gwalk3_of_body {R : Srch → Prop} (hR : Cl R) (self : Srch) (r1 : Std.I32) (li nn : Std.Usize)
    (hb : G (Kp.K R) (gw3.Search.gwalk3_body self r1 li nn)) :
    G (Kp.K R) (gw3.Search.gwalk3 self r1 li nn) := by
  unfold gw3.Search.gwalk3
  frm R (first
    | (refine G.bind hb (fun _ _ => ?_))
    | (refine G.bind (gw3_Search_gwalk3_loop_k hR _ _ (by (kk; done))) (fun _ _ => ?_)))

end U2rs.Ln
