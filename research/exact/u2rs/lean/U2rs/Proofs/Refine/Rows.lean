import U2rs.Proofs.Refine.RowsGen

/-! # `gwalk3` writes the witness row of its own depth only -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow
open u2rs

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

namespace U2rs.Rows
open U2rs.Main

/-- `R` is also closed under a write of row `tt` -/
def ClT (R : Srch → Prop) (tt : Std.Usize) : Prop :=
  ∀ (s s' : Srch) x y, R s → (s'.nh, s'.nt, s'.gw.wi_ok, s'.gw.wi_dead) =
    (s.nh, s.nt, s.gw.wi_ok.set tt x, s.gw.wi_dead.set tt y) → R s'

theorem G.upd {α : Type} [Inhabited α] {n : Std.Usize} (v : Std.Array α n) (i : Std.Usize) (x : α) :
    G (fun a => a = v.set i x) (Std.Array.update v i x) := fun _ h => (arr_update_inv h).2

theorem copy_walk_k {R : Srch → Prop} (s : Srch) (tt : Std.Usize) (hT : ClT R tt) (h : R s) :
    G R (gw3.Search.copy_walk_from_cand s tt) := by
  unfold gw3.Search.copy_walk_from_cand
  refine G.pure (fun _ _ => ?_)
  refine G.pure (fun _ _ => ?_)
  refine G.pure (fun _ _ => ?_)
  refine G.pure (fun _ _ => ?_)
  refine G.bind (G.upd _ _ _) (fun a ha => ?_)
  refine G.bind (G.upd _ _ _) (fun b hb => ?_)
  subst ha hb
  exact G.ok (hT _ _ _ _ h rfl)

theorem gw_finish_k {R : Srch → Prop} (hR : Cl R) (self : Srch) (r1 : Std.I32) (tt kk : Std.Usize) (raypend : Bool)
    (hT : ClT R tt) (h_self : R self) : G (Kp.K R) (gw3.Search.gw_finish self r1 tt kk raypend) := by
  unfold gw3.Search.gw_finish
  frm R (first
    | (refine G.bind (gw3_Search_w_prep_bv_k hR _ (by (kk; done))) (fun _ _ => ?_))
    | (refine gw3_Search_w_prep_bv_k hR _ (by (kk; done)))
    | (refine G.bind (gw3_Search_w_h_k hR _ _ _ (by (kk; done))) (fun _ _ => ?_))
    | (refine G.bind (gw3_Search_wc_prep_k hR _ (by (kk; done))) (fun _ _ => ?_))
    | (refine G.bind (gw3_Search_wit_pass_k hR _ _ _ _ (by (kk; done))) (fun _ _ => ?_))
    | (refine G.bind (gw3_Search_w3_dfsc_k hR _ _ _ _ _ _ _ (by (kk; done))) (fun _ _ => ?_))
    | (refine G.bind (Q := R) (copy_walk_k _ tt hT (by (kk; done))) (fun _ _ => ?_))
    | (refine G.bind (G.upd _ tt _) (fun _ h => ?_); subst h)
    | (exact G.ok (And.intro trivial (hT _ _ _ _ (‹Kp.K R (_ : Std.I32 × Srch)›).2 rfl))))

end U2rs.Rows
