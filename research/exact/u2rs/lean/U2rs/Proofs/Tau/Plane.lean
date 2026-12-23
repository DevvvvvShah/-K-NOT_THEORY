import U2rs.Proofs.Plane.NodeInv
import U2rs.Proofs.Tau.Ray
/-! # Between the plane invariant of the search and what `upd_tau` asks of the plane fields (`ZrHyp`)

`ZrHyp` speaks of the chain of the word, `PlaneInv` of the chain that the state shows; the two agree at every
node (`hc`, from `Plane.chainS_of_shows`). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
open Lean42.Spec L42 L42.SP
namespace U2rs.Tau
open U2rs U2rs.Plane

/-- `Book` reads the lists of the three axes only -/
theorem book_lists {s : Srch} {L L' : Nat → List Int} {n : Nat} (h : Book s L n) (hL : ∀ a, a < 3 → L' a = L a) :
    Book s L' n := by
  refine ⟨⟨h.n_le, ?_, ?_, ?_, ?_, ?_, h.nlo, h.nhi⟩, h.cdef⟩
  · intro a ha; rw [hL a ha]; exact h.len a ha
  · intro a ha; rw [hL a ha]; exact h.rng a ha
  · intro a ha; rw [hL a ha]; exact h.cr a ha
  · intro a ha; rw [hL a ha]; exact h.mn a ha
  · intro a ha; rw [hL a ha]; exact h.mx a ha

/-- the invariant of a node gives the hypotheses of `upd_tau_pspec` -/
theorem zrHyp_of_inv {w : List Nat} {s : Srch} {H T : Nat} (hw : PrimeWord w) (h6 : 6 ≤ w.length)
    (h : PlaneInv w s H T) (hc : ∀ a, a < 3 → chainS s a = chainOf w a H T) : ZrHyp s w H T :=
  ⟨up_of_plane4 hw.surv h6 hw.plane4, h.rep, book_lists h.book (fun a ha => (hc a ha).symm)⟩

/-- after `upd_tau`, which leaves the chain and the stair runs alone, the invariant holds again -/
theorem inv_of_zrHyp {w : List Nat} {s s' : Srch} {H T : Nat} (h : PlaneInv w s H T) (z : ZrHyp s' w H T)
    (e : s'.pb = s.pb ∧ s'.nh = s.nh ∧ s'.nt = s.nt ∧ s'.runm = s.runm ∧ s'.badl = s.badl)
    (hc : ∀ a, a < 3 → chainS s a = chainOf w a H T) : PlaneInv w s' H T := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  have ch : ∀ a, chainS s' a = chainS s a := by intro a; unfold chainS; rw [e1, e2, e3]
  exact ⟨book_lists z.book (fun a ha => (ch a).trans (hc a ha)), stairB_frame h.stairB e4 e5,
    stairW_frame h.stairW e4 e5, z.rep⟩

/-- the same for the states of `upd2Rest_tau`: `self2` after the curtain stage, `s5` after the tau stage -/
theorem inv_of_zrHyp_tauPut {w : List Nat} {s self2 s5 : Srch} {H T : Nat}
    (h : PlaneInv w s H T) (z : ZrHyp s5 w H T)
    (hself2 : self2 = { s with obs := self2.obs, nobs := self2.nobs, pend := self2.pend, gw := self2.gw })
    (hs5 : s5 = { tauPut self2 s5 with obs := s5.obs, nobs := s5.nobs, pend := s5.pend })
    (hc : ∀ a, a < 3 → chainS s a = chainOf w a H T) : PlaneInv w (tauPut s s5) H T := by
  refine inv_of_zrHyp h (zrHyp_frame z ?_) ⟨rfl, rfl, rfl, rfl, rfl⟩ hc
  unfold tauPut at hs5 ⊢
  generalize s5.obs = y1 at hs5 ⊢
  generalize s5.nobs = y2 at hs5 ⊢
  generalize s5.pend = y3 at hs5 ⊢
  generalize s5.tst = y4 at hs5 ⊢
  generalize s5.tk = y5 at hs5 ⊢
  generalize s5.st = y6 at hs5 ⊢
  generalize s5.rayidx = y7 at hs5 ⊢
  generalize s5.zr4 = y8 at hs5 ⊢
  generalize s5.nhi = y9 at hs5 ⊢
  generalize s5.cdef = y10 at hs5 ⊢
  generalize self2.obs = x1 at hself2 hs5
  generalize self2.nobs = x2 at hself2 hs5
  generalize self2.pend = x3 at hself2 hs5
  generalize self2.gw = x4 at hself2
  subst hself2 hs5
  rfl

end U2rs.Tau
