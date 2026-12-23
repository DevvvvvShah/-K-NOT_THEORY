import U2rs.Proofs.Plane.FaceStep
import U2rs.Proofs.Plane.Closing
import U2rs.Proofs.Travel.Ax1d
import U2rs.Proofs.Refine.Rel2
import U2rs.Proofs.Face.FaceCheck
set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs.Plane
open Lean42.Spec L42 L42.SP
-- PlaneOnly is defined in PlaneUndo.lean; import that file and delete this copy
def PlaneOnly (s x : Srch) : Prop :=
  x = { s with crs := x.crs, cmn := x.cmn, cmx := x.cmx, cdef := x.cdef, badl := x.badl, runm := x.runm }

theorem chainOf_head {w : List Nat} (hw : IsPolygon w) {a H T : Nat} (h : H + T + 2 ≤ w.length) :
    chainOf w a (H + 1) T = chainOf w a H T ++ [crd a (vtx w (H + 1))] := by sorry
theorem chainOf_tail {w : List Nat} (hw : IsPolygon w) {a H T : Nat} (h : H + T + 2 ≤ w.length) :
    chainOf w a H (T + 1) = crd a (vtx w (w.length - T - 1)) :: chainOf w a H T := by sorry

/-- the word hypotheses of the plane rules -/
structure PrimeWord (w : List Nat) : Prop where
  surv : Survive w
  plane : PlaneOK w
  outer : OuterRulesP w
  plane4 : Plane4OK w

/-- the plane bookkeeping of `s` is true of the node `(H, T)` of `w` -/
structure PlaneInv (w : List Nat) (s : Srch) (H T : Nat) : Prop where
  book : Book s (chainS s) (H + T)
  stairB : StairB s (H + T)
  stairW : StairW s w H T
  rep : Rep s w

theorem planeInv_congr {w s s' H T} (h : PlaneInv w s H T)
    (e : (s'.c.stair, s'.zr4, s'.nh, s'.nt, s'.crs, s'.cmn, s'.cmx, s'.cdef, s'.nlo, s'.nhi, s'.badl, s'.runm) =
      (s.c.stair, s.zr4, s.nh, s.nt, s.crs, s.cmn, s.cmx, s.cdef, s.nlo, s.nhi, s.badl, s.runm))
    (hnh : s.nh.val = H) (hnt : s.nt.val = T) (hT : T ≤ 60)
    (hpb : ∀ k : Int, -s.nt.val ≤ k → k ≤ s.nh.val → s'.pb.val[(60 + k).toNat]! = s.pb.val[(60 + k).toNat]!) :
    PlaneInv w s' H T := by sorry

theorem shows_of_rel {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {N : Nat} (hS : Survive w)
    (hN : w.length ≤ 52) (hR : Rel s occ st N) (hG : Good w occ st) : Shows s w st.H st.T := by sorry

theorem faceRng_of_rel {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {N : Nat} (hS : Survive w)
    (hN : w.length ≤ 50) (hR : Rel s occ st N) (hG : Good w occ st) {kn dir : Int}
    (hd : (dir = 1 ∧ kn = s.nh.val) ∨ (dir = -1 ∧ kn = -s.nt.val)) : FaceRng s kn dir := by sorry

theorem cdef_le {w : List Nat} {s : Srch} {H T : Nat} (h : PlaneInv w s H T) (hH : H + T < w.length)
    (hc : ∀ a, a < 3 → chainS s a = chainOf w a H T) {q : Nat} (hq : q < 3) :
    (s.cdef.val[q]!).val ≤ U2rs.Travel.gq w H T q := by sorry

theorem planeState_of_inv {w : List Nat} {s : Srch} {H T : Nat} (h : PlaneInv w s H T) (hH : H + T < w.length)
    (hc : ∀ a, a < 3 → chainS s a = chainOf w a H T) {q : Nat} (hq : q < 3) :
    U2rs.Travel.PlaneState s w H T q := by sorry

theorem planeInv_face {w : List Nat} (hw : PrimeWord w) (hN : w.length ≤ 50) {s : Srch} {occ : _root_.Array Bool}
    {st : L42.St} {side r : Std.I32} {x} (hp : s.c.prime = true) (hside : side = 0#i32 ∨ side = 1#i32)
    (hR : Rel s occ st w.length) (hG : Good w occ st) (hI : PlaneInv w s st.H st.T)
    (hr : r.val = (w.length - st.H - st.T : Int) + 1)
    (h : u2rs.search.Search.step_face s side r = ok x) : x.1.1 = true ∧ PlaneInv w x.2 st.H st.T := by sorry

theorem planeInv_step {w : List Nat} (hw : PrimeWord w) (hN : w.length ≤ 50) {s s1 s2 : Srch}
    {occ : _root_.Array Bool} {st : L42.St} {side d t r from_p i1 nx : Std.I32} {i0 au : Std.Usize}
    {pv : u2rs.search.PrimeSave} {sv : u2rs.search.StepSave} (x : u2rs.search.Stats)
    (hp : s.c.prime = true) (hst : s.c.stair = true) (hR : Rel s occ st w.length) (hG : Good w occ st)
    (hol : s.occ.val.length = 131072) (hcl : s.cinf.val.length = 131072)
    (hI : PlaneInv w s st.H st.T) (hge : st.H + st.T + 2 ≤ w.length)
    (hd : 0 ≤ d.val ∧ d.val < 6) (hau : au.val = d.val.toNat / 2)
    (hr : r.val = (w.length - st.H - st.T : Int)) {H T : Nat}
    (hstep : (side = 0#i32 ∧ H = st.H + 1 ∧ T = st.T ∧ dir w st.H = d.val.toNat) ∨
      (side = 1#i32 ∧ H = st.H ∧ T = st.T + 1 ∧ dir w (w.length - st.T - 1) = rev d.val.toNat))
    (hfrom : u2rs.search.Search.step_from s side = ok from_p)
    (hnx : nx.val = from_p.val + Geometry.delta d.val.toNat)
    (hin : u2rs.search.Search.step_prime_in s side d au from_p r = ok (pv, s1)) :
    pv.ok = true ∧ (u2rs.search.Search.step_push { s1 with st := x } side d t nx au = ok (sv, s2) →
      PlaneInv w s2 H T) := by sorry

theorem start_plane {s s' : Srch} (h : u2rs.search.Search.start s = ok s') :
    (∀ a, a < 3 → ∀ i, i < 64 → ((s'.crs.val[a]!).val[i]!).val = 0) ∧
    (∀ a, a < 3 → ∀ i, i < 64 → badN s' a i = 0) ∧
    (∀ a, a < 3 → (s'.cmn.val[a]!).val = 0 ∧ (s'.cmx.val[a]!).val = 0 ∧ (s'.cdef.val[a]!).val = 0 ∧
      (s'.nlo.val[a]!).val = 1000 ∧ (s'.nhi.val[a]!).val = -1000) ∧
    (∀ sd, sd < 2 → ∀ b, b < 3 → ((s'.runm.val[sd]!).val[b]!).val = 0) ∧ s'.zr4.val = 0 := by sorry

theorem planeInv_root {w : List Nat} (hw : PrimeWord w) {s s' : Srch} (h : u2rs.search.Search.start s = ok s')
    (hnh : s'.nh.val = 0) (hnt : s'.nt.val = 0) (hpb : (s'.pb.val[60]!).val = 14368) : PlaneInv w s' 0 0 := by sorry

/-- what the node invariant says of the plane fields, for every option -/
def PlaneAt (w : List Nat) (s : Srch) (H T : Nat) : Prop :=
  (s.c.prime = false → ∀ q < 3, (s.cdef.val[q]!).val ≤ 0) ∧ (s.c.prime = true → PlaneInv w s H T)

theorem planeAt_congr {w s s' H T} (h : PlaneAt w s H T) (hp : s'.c.prime = s.c.prime)
    (e : (s'.c.stair, s'.zr4, s'.nh, s'.nt, s'.crs, s'.cmn, s'.cmx, s'.cdef, s'.nlo, s'.nhi, s'.badl, s'.runm) =
      (s.c.stair, s.zr4, s.nh, s.nt, s.crs, s.cmn, s.cmx, s.cdef, s.nlo, s.nhi, s.badl, s.runm))
    (hnh : s.nh.val = H) (hnt : s.nt.val = T) (hT : T ≤ 60)
    (hpb : ∀ k : Int, -s.nt.val ≤ k → k ≤ s.nh.val → s'.pb.val[(60 + k).toNat]! = s.pb.val[(60 + k).toNat]!) :
    PlaneAt w s' H T := by sorry

theorem planeAt_cdef {w s H T} (h : PlaneAt w s H T) (hH : H + T < w.length)
    (hc : ∀ a, a < 3 → chainS s a = chainOf w a H T) : ∀ q < 3, (s.cdef.val[q]!).val ≤ U2rs.Travel.gq w H T q := by sorry

theorem planeAt_step {w : List Nat} (hN : w.length ≤ 50) {s s1 s2 : Srch}
    {occ : _root_.Array Bool} {st : L42.St} {side d t r from_p nx : Std.I32} {au : Std.Usize}
    {pv : u2rs.search.PrimeSave} {sv : u2rs.search.StepSave} (x : u2rs.search.Stats)
    (hw : s.c.prime = true → PrimeWord w) (hst : s.c.prime = true → s.c.stair = true)
    (hR : Rel s occ st w.length) (hG : Good w occ st)
    (hol : s.occ.val.length = 131072) (hcl : s.cinf.val.length = 131072)
    (hI : PlaneAt w s st.H st.T) (hge : st.H + st.T + 2 ≤ w.length)
    (hd : 0 ≤ d.val ∧ d.val < 6) (hau : au.val = d.val.toNat / 2)
    (hr : r.val = (w.length - st.H - st.T : Int)) {H T : Nat}
    (hstep : (side = 0#i32 ∧ H = st.H + 1 ∧ T = st.T ∧ dir w st.H = d.val.toNat) ∨
      (side = 1#i32 ∧ H = st.H ∧ T = st.T + 1 ∧ dir w (w.length - st.T - 1) = rev d.val.toNat))
    (hfrom : u2rs.search.Search.step_from s side = ok from_p)
    (hnx : nx.val = from_p.val + Geometry.delta d.val.toNat)
    (hin : u2rs.search.Search.step_prime_in s side d au from_p r = ok (pv, s1)) :
    pv.ok = true ∧ PlaneOnly s s1 ∧
      (u2rs.search.Search.step_push { s1 with st := x } side d t nx au = ok (sv, s2) → PlaneAt w s2 H T) := by sorry

theorem planeAt_face {w : List Nat} (hS : Survive w) (hN : w.length ≤ 50) {s : Srch} {occ : _root_.Array Bool}
    {st : L42.St} {side r : Std.I32} {x} (hwf : s.c.face = true → U2rs.Face.FaceWord w)
    (hw : s.c.prime = true → PrimeWord w) (h4 : s.c.plane4 = s.c.prime) (hside : side = 0#i32 ∨ side = 1#i32)
    (hR : Rel s occ st w.length) (hInv : Inv s) (hG : Good w occ st) (hI : PlaneAt w s st.H st.T)
    (hr : r.val = (w.length - st.H - st.T : Int) + 1)
    (h : u2rs.search.Search.step_face s side r = ok x) : x.1.1 = true ∧ PlaneAt w x.2 st.H st.T := by
  by_cases hp : s.c.prime = true
  · obtain ⟨a, b⟩ := planeInv_face (hw hp) hN hp hside hR hG (hI.2 hp) hr h
    exact ⟨a, fun h0 => by sorry, fun _ => b⟩
  · sorry
end U2rs.Plane
