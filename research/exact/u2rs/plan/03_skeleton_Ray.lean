import U2rs.Proofs.Tau.Node
import U2rs.Proofs.Tau.Leaf
import U2rs.Proofs.Plane.FaceStep
import U2rs.Proofs.Refine.GapOK
import U2rs.Proofs.Refine.Upd2
/-! # The ray obligation in the node invariant, and `update2` with `-tau 1` -/
set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
open Lean42.Spec L42 L42.SP
namespace U2rs.Tau
open U2rs U2rs.Plane U2rs.Refine

/-- a polygon with the two-sided face rule is not flat -/
theorem up_of_plane4 {w : List Nat} (hs : Survive w) (h6 : 6 ≤ w.length) (h4 : Plane4OK w) :
    ∃ t, t < w.length ∧ 0 < (vtx w t).z := by sorry

/-- the ray obligation, if there is one, is below `nobs` and lies on the line y = z = 0 -/
structure RayOk (s : Srch) : Prop where
  rng : s.rayidx.val = -1 ∨ (0 ≤ s.rayidx.val ∧ s.rayidx.val < s.nobs.val)
  line : 0 ≤ s.rayidx.val → ∀ u < (s.obs.val[s.rayidx.val.toNat]!).cnt.val,
    L42.cy ((s.obs.val[s.rayidx.val.toNat]!).site.val[u]!).val.toNat = 0 ∧
    L42.cz ((s.obs.val[s.rayidx.val.toNat]!).site.val[u]!).val.toNat = 0
  c1 : 0 ≤ s.rayidx.val → ((s.obs.val[s.rayidx.val.toNat]!).c1.val[1]!).val = 0 ∧
    ((s.obs.val[s.rayidx.val.toNat]!).c1.val[2]!).val = 0

theorem RayOk.mono {s s' : Srch} (h : RayOk s) (e : s'.rayidx = s.rayidx) (hn : s.nobs.val ≤ s'.nobs.val)
    (ho : ∀ q < s.nobs.val, s'.obs.val[q]! = s.obs.val[q]!) : RayOk s' := by
  have key : 0 ≤ s.rayidx.val → s'.obs.val[s.rayidx.val.toNat]! = s.obs.val[s.rayidx.val.toNat]! := fun h0 =>
    ho _ (by rcases h.rng with h1 | h1 <;> omega)
  refine ⟨by rw [e]; rcases h.rng with h1 | h1 <;> omega, ?_, ?_⟩
  · rw [e]; intro h0; rw [key h0]; exact h.line h0
  · rw [e]; intro h0; rw [key h0]; exact h.c1 h0

theorem rayOk_added {s : Srch} {w : List Nat} {H T t nn : Nat} {p : (Bool × Std.Usize) × Srch}
    (h : Added s w H T t nn p) : RayOk p.2 := by
  have e : p.2.rayidx.val.toNat = s.nobs.val := by rw [h.rayidx]; simp
  refine ⟨Or.inr (by rw [h.rayidx, h.nobs]; omega), ?_, ?_⟩
  · intro _; rw [e]; exact h.ob.line
  · intro _; rw [e]; exact ⟨h.ob.c1y, h.ob.c1z⟩

/-- `Refine.gapOK` with a ray obligation allowed -/
theorem gapOK_ray {s : Srch} {w : List Nat} {H T : Nat} {li np : Std.Usize} {P : List (List Nat)}
    (hN : U2rs.Travel.TNode s w H T) (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hR : PendRel s.obs s.pend li.val np.val P)
    (hG : ∀ ob ∈ P, ∃ x ∈ ob, ∃ p, H ≤ p ∧ p ≤ w.length - T ∧ x = Pv w p)
    (hray : RayOk s) : U2rs.Travel.PreOK s w H T li np ∧ U2rs.Travel.MultiOK s w H T li np := by sorry

/-- `upd_tau_spec` for runs that return: no bound on the tables or the counters -/
theorem upd_tau_pspec (s : Srch) (w : List Nat) (H T : Nat) (t : Std.Usize) (r1 : Std.I32) (nn : Std.Usize)
    (hL : TauNode s w H T) (hs : Survive w) (hτ : TauOK w) (hlen : w.length ≤ 50)
    (ht : t.val = H + T) (ht1 : 1 ≤ t.val) (hr1 : r1.val = (w.length - H - T : Int))
    (hnn : nn.val ≤ 224) (hobl : s.obs.val.length = 224) (hnobs : s.nobs.val ≤ 224) (hpend : t.val < s.pend.val.length)
    (hzr : s.c.tauz = true → s.c.stair = true → ZrHyp s w H T) :
    PSpec (u2rs.search.Search.upd_tau s t r1 nn) (fun p => p.1.1 = true ∧ TauPost s w H T t.val nn p ∧
      p.1.2.val ≤ 224 ∧ p.2.nobs.val ≤ 224) := by sorry

def tauPut (s x : Srch) : Srch :=
  { s with tst := x.tst, tk := x.tk, st := x.st, rayidx := x.rayidx, zr4 := x.zr4, nhi := x.nhi, cdef := x.cdef }

/-- `Refine.upd2Rest` with `-tau 1`: the frame is relative to `tauPut s s5` -/
theorem upd2Rest_tau (s self2 : Srch) (side li e : Std.I32) (t nn2 : Std.Usize) (r1 : Std.I32) (w : List Nat) (H T : Nat)
    (P2 : List (List Nat)) (hI2 : Inv self2) (hFr2 : Update2Frame s self2 t.val)
    (hself2 : self2 = { s with obs := self2.obs, nobs := self2.nobs, pend := self2.pend, gw := self2.gw })
    (hPR2 : PendRel self2.obs self2.pend t.val nn2.val P2)
    (hLt2 : PendLtNobs self2.pend t.val nn2.val self2.nobs.val)
    (hobl : self2.obs.val.length = 224) (ht : t.val < self2.pend.val.length) (hnn2 : nn2.val ≤ 224)
    (hT : TauNode s w H T) (hs : Survive w) (hτ : TauOK w) (hlen : w.length ≤ 50) (htHT : t.val = H + T)
    (hr1 : r1.val = (w.length - H - T : Int)) (hzr : s.c.tauz = true → s.c.stair = true → ZrHyp s w H T) (hray : RayOk s)
    (hcw : s.c.crank = true → U2rs.Face.FaceWord w)
    (hlw : s.c.lib = true → U2rs.Lib.LibWord w ∧ U2rs.Lib.LibNode s w H T)
    (hstep : (side.val = 0 ∧ li.val = (H : Int) - 1 ∧ 1 ≤ H) ∨ (side.val = 1 ∧ li.val = -(T : Int) ∧ 1 ≤ T))
    (hli : -60 ≤ li.val ∧ li.val ≤ 60) (he : e = s.lb.val[(60 + li.val).toNat]!) :
    PSpec (do
      let ((ok3, nn3), self3) ← u2rs.search.Search.upd_crank self2 side li t nn2 e
      if ok3
      then
        let ((ok4, nn4), self4) ← u2rs.search.Search.upd_tau self3 t r1 nn3
        if ok4
        then
          upd2Tail self4 side li t nn4 r1
        else ok (false, self4)
      else ok (false, self3))
    (fun r => ∃ (s5 : Srch) (nn5 : Std.Usize) (Q : List (List Nat)), upd2Tail0 s5 t nn5 r1 = ok r ∧ Inv s5 ∧
      Update2Frame (tauPut s s5) s5 t.val ∧ PendRel s5.obs s5.pend t.val nn5.val (P2 ++ Q) ∧
      PendLtNobs s5.pend t.val nn5.val s5.nobs.val ∧ nn5.val ≤ 224 ∧
      s5 = { tauPut self2 s5 with obs := s5.obs, nobs := s5.nobs, pend := s5.pend } ∧
      RayOk s5 ∧ (s.c.tauz = true → s.c.stair = true → ZrHyp s5 w H T) ∧
      (¬ (s.c.tauz = true ∧ s.c.stair = true) → s5.zr4 = s.zr4 ∧ s5.nhi = s.nhi ∧ s5.cdef = s.cdef) ∧
      ∀ ob ∈ Q, ∃ x, ob = [x] ∧ L42.SP.Gap w H T x) := by sorry

/-- the ray obligation is a new obligation in the sense of `pendRel_gap` -/
example {w H T ob} (h : RayOb w H T ob) : U2rs.Lib.NewOb w H T ob := h.new
end U2rs.Tau
