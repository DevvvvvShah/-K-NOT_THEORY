import U2rs.Proofs.Tau.Ray
/-! # `update2` at a node of the word: the whole of it but the walk, with `-tau 1`

`upd2Mid_head_pre`, `upd2Mid_tail_pre`: the curtain and corner stages, then `Tau.upd2Rest_tau`. -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow u2rs

namespace U2rs

set_option maxHeartbeats 1000000 in
theorem upd2Mid_head_pre (s : Srch) (hI : Inv s) (st : L42.St) (occ : _root_.Array Bool)
    (nx d : Nat) (P_filt P1 P2 : List (List Nat))
    (li nxr ofa ola r1 : Std.I32) (t nn : Std.Usize)
    (a : Std.Array Bool 58#usize) (v : alloc.vec.Vec (Std.Array Std.I32 224#usize))
    (hd6 : d < 6) (hli : li.val = st.H) (hnx : nxr.val = nx)
    (hnh : s.nh.val = st.H + 1) (hnt : s.nt.val = st.T) (hHT : st.H + st.T ≤ maxN% - 1)
    (ht_eq : t.val = st.H + st.T + 1)
    (hlb_new : (s.lb.val[(60 + (st.H : Int)).toNat]!).val = (d : Int))
    (hbL : st.backL.length = st.H + st.T) (hbV : st.backV.length = st.H + st.T + 1)
    (hlet : ∀ p < st.H + st.T, (s.lb.val[(60 + (st.H : Int) - 1 - p).toNat]!).val = (st.backL[p]! : Int))
    (hsm : ∀ p < st.H + st.T, st.backL[p]! < 6)
    (hpos : ∀ p ≤ st.H + st.T, (s.pb.val[(60 + (st.H : Int) - p).toNat]!).val = (st.backV[p]! : Int))
    (hcor : 1 ≤ st.H → (s.lb.val[(60 + (st.H : Int) - 1).toNat]!).val = (st.hd.headD 0 : Int) ∧
      st.hd.headD 0 < 6 ∧ (s.pb.val[(60 + (st.H : Int) - 1).toNat]!).val = (st.hp.getD 1 0 : Int))
    (hnxp : (s.pb.val[(60 + (st.H : Int) + 1).toNat]!).val = (nx : Int))
    (hocc : ∀ p < 131072, ((s.occ.val[p]!).val ≠ 0 ↔ L42.occ' occ nx p = true))
    (halw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true))
    (hla : (ola.val = 1048576 ∧ ∀ p < st.H + st.T, ax st.backL[p]! ≠ ax d) ∨
      (∃ p < st.H + st.T, ola.val = (st.H : Int) - 1 - p ∧ ax st.backL[p]! = ax d ∧
        ∀ p' < p, ax st.backL[p']! ≠ ax d))
    (hv_len : v.val.length = s.pend.val.length)
    (hv_old : ∀ j, j ≠ t.val → v.val[j]! = s.pend.val[j]!)
    (ht_pend : t.val < s.pend.val.length)
    (hobl : s.obs.val.length = 224) (hnn_room : nn.val ≤ 224)
    (hPR0 : PendRel s.obs v t.val nn.val P_filt)
    (hLt0 : PendLtNobs v t.val nn.val s.nobs.val)
    (hcurt : L42.addCurtain occ nx d false st.backL st.backV P_filt = some P1)
    (hpsi : L42.addCorner occ nx
      (if st.H ≥ 1 then L42.cornerSite (st.hd.headD 0) d (st.hp.getD 1 0) nx else none) P1 = some P2)
    (w : List Nat)
    (hcw : s.c.crank = true → U2rs.Face.FaceWord w ∧ U2rs.Face.FaceNode s w (st.H + 1) (st.T))
    (hlw : s.c.lib = true → U2rs.Lib.LibWord w ∧ U2rs.Lib.LibNode s w (st.H + 1) (st.T))
    (htau : s.c.tau = 1#i32) (hTN : U2rs.Tau.TauNode s w (st.H + 1) (st.T)) (hs : Lean42.Spec.Survive w)
    (hτ : Lean42.Spec.TauOK w) (hlen : w.length ≤ maxN%) (hr1 : r1.val = (w.length - (st.H + 1) - (st.T) : Int))
    (hzr : s.c.tauz = true → s.c.stair = true → U2rs.Tau.ZrHyp s w (st.H + 1) (st.T)) (hray : U2rs.Tau.RayOk s)
    (hts : U2rs.Tau.TstAt s (st.H + st.T)) :
    PSpec (upd2Mid s 0#i32 li nxr ofa ola r1 t a v nn)
      (fun r => ∃ (s5 : Srch) (nn5 : Std.Usize) (Q : List (List Nat)), upd2Tail0 s5 t nn5 r1 = ok r ∧ Inv s5 ∧
        Update2Frame (U2rs.Tau.tauPut s s5) s5 t.val ∧ PendRel s5.obs s5.pend t.val nn5.val (P2 ++ Q) ∧
        PendLtNobs s5.pend t.val nn5.val s5.nobs.val ∧ nn5.val ≤ 224 ∧
        s5 = { U2rs.Tau.tauPut s s5 with obs := s5.obs, nobs := s5.nobs, pend := s5.pend, gw := { s.gw with wi_ok := a } } ∧
        U2rs.Tau.RayOk s5 ∧ (s.c.tauz = true → s.c.stair = true → U2rs.Tau.ZrHyp s5 w (st.H + 1) (st.T)) ∧
        U2rs.Tau.TstAt s5 t.val ∧
        ∀ ob ∈ Q, ∃ x, ob = [x] ∧ L42.SP.Gap w (st.H + 1) (st.T) x) := by
  unfold upd2Mid
  have hI0 : Inv { s with pend := v, gw := { s.gw with wi_ok := a } } :=
    { occ_len := hI.occ_len, cinf_len := hI.cinf_len, allowed_len := hI.allowed_len
      n_rng := hI.n_rng, nh_rng := hI.nh_rng, nt_rng := hI.nt_rng, nht_rng := hI.nht_rng
      cnt_rng := hI.cnt_rng, pos_ok := hI.pos_ok, pos_dist := hI.pos_dist
      nobs_rng := hI.nobs_rng }
  have hFr0 : Update2Frame s { s with pend := v, gw := { s.gw with wi_ok := a } } t.val :=
    { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
      nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
      cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
      obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
      pend_len := hv_len, pend_old := hv_old, npend_old := fun _ _ => rfl }
  have hPR0' : PendRel ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).obs
      ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pend t.val nn.val P_filt := hPR0
  have hLt0' : PendLtNobs ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pend
      t.val nn.val ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nobs.val := hLt0
  have hobl0 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).obs.val.length = 224 := hobl
  have ht0_pend : t.val < ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pend.val.length := by show t.val < v.val.length; omega
  have hnh0 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nh.val = st.H + 1 := hnh
  have hnt0 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nt.val = st.T := hnt
  have hlet0 : ∀ p < st.H + st.T, (({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).lb.val[(60 + (st.H : Int) - 1 - p).toNat]!).val = (st.backL[p]! : Int) := hlet
  have hpos0 : ∀ p ≤ st.H + st.T, (({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pb.val[(60 + (st.H : Int) - p).toNat]!).val = (st.backV[p]! : Int) := hpos
  have hocc0 : ∀ p < 131072, ((({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).occ.val[p]!).val ≠ 0 ↔ L42.occ' occ nx p = true) := hocc
  have halw0 : ∀ p, p < 131072 → ((({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).allowed.val[p]!).val ≠ 0 ↔ allowedR p = true) := halw
  have hlb0 : (({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).lb.val[(60 + (st.H : Int)).toNat]!).val = (d : Int) := hlb_new
  have hnobs0_eq : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nobs.val = s.nobs.val := rfl
  have heq0 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch) = withPend s v a := rfl
  generalize ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch) = s0 at heq0 hI0 hFr0 hPR0' hLt0' hobl0 ht0_pend hnh0 hnt0 hlet0 hpos0 hocc0 halw0 hlb0 hnobs0_eq ⊢
  refine PSpec.bind_spec (lt_spec s0 li (by omega)) ?_
  intro e he_eq
  have he : e.val = d := by
    rw [he_eq, hli]
    exact hlb0
  refine PSpec.bind (fun x1 hx1 => ?_)
  have h1 := upd_curtain_head hI0 st occ nx d P_filt P1 li ofa ola e t nn
    hd6 he hli hnh0 hnt0 hHT hbL hbV hlet0 hsm hpos0 hocc0 halw0 hla
    (by omega) ht0_pend hcurt x1 hx1
  obtain ⟨⟨ok1, nn1⟩, self1⟩ := x1
  obtain ⟨hok1, hAdd1, hm1⟩ := h1
  dsimp only at hok1 hAdd1 hm1
  subst hok1
  simp only [Std.uncurry_apply_pair, ite_true]
  have hI1 : Inv self1 := hAdd1.inv hI0 (by rw [hAdd1.2.1]; omega)
  have hFr01 : Update2Frame s0 self1 t.val := hAdd1.frame
  have hFr1 : Update2Frame s self1 t.val := hFr0.trans hFr01
  obtain ⟨hPR1, hLt1⟩ := hAdd1.pendRel hPR0' hLt0' (addCurtain_sub hcurt)
  refine PSpec.bind (fun x2 hx2 => ?_)
  have h2 := upd_psi_head hI1 st occ nx d P1 P2 li nxr e t nn1
    hd6 he hli hnx (by rw [hFr1.nh]; exact hnh) (by rw [hFr1.nt]; exact hnt) hHT
    (by rw [hFr1.lb, hFr1.pb]; exact hcor) (by rw [hFr1.pb]; exact hnxp)
    (by rw [hFr1.occ]; exact hocc) (by rw [hFr1.allowed]; exact halw)
    (by rw [hFr1.obs_len]; omega)
    (by rw [hFr1.pend_len]; exact ht_pend) hpsi x2 hx2
  obtain ⟨⟨ok2, nn2⟩, self2⟩ := x2
  obtain ⟨hok2, hAdd2, hm2⟩ := h2
  dsimp only at hok2 hAdd2 hm2
  subst hok2
  simp only [Std.uncurry_apply_pair, ite_true]
  have hI2 : Inv self2 := hAdd2.inv hI1 (by rw [hAdd2.2.1, hFr1.obs_len]; omega)
  have hFr2 : Update2Frame s self2 t.val := hFr1.trans hAdd2.frame
  obtain ⟨hPR2, hLt2⟩ := hAdd2.pendRel hPR1 hLt1 (addCorner_sub hpsi)
  have e1 := hAdd1.1
  have e2 := hAdd2.1
  have c2 : self2.c = s.c := hFr2.c
  have hself2 : self2 = { s with obs := self2.obs, nobs := self2.nobs, pend := self2.pend, gw := self2.gw } := by
    have h1 := e1
    have h2 := e2
    generalize self2.obs = x1 at h2 ⊢
    generalize self2.nobs = x2 at h2 ⊢
    generalize self2.pend = x3 at h2 ⊢
    generalize self1.obs = y1 at h1 h2
    generalize self1.nobs = y2 at h1 h2
    generalize self1.pend = y3 at h1 h2
    subst h2 h1 heq0
    rfl
  refine (U2rs.Tau.upd2Rest_tau s self2 0#i32 li e t nn2 r1 w (st.H + 1) (st.T) P2 hI2 hFr2 hself2 hPR2 hLt2
    (by rw [hFr2.obs_len]; exact hobl) (by rw [hFr2.pend_len]; exact ht_pend) (by omega) hTN hs hτ hlen (by omega) hr1
    hzr hray htau (by rw [show t.val - 1 = st.H + st.T by omega]; exact hts) (fun hc => (hcw hc).1) hlw (Or.inl ⟨by simp, by omega, by omega⟩) (by omega) (by rw [he_eq, heq0]; rfl)).mono ?_
  rintro r ⟨s5, nn5, Q', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, h11⟩
  refine ⟨s5, nn5, Q', h1, h2, h3, h4, h5, h6, ?_, h8, h10, h9, h11⟩
  have g : self2.gw = { s.gw with wi_ok := a } := by
    have q1 : self1.gw = s0.gw := by
      have k := congrArg (fun z : search.Search => z.gw) e1
      exact k
    have q2 : self2.gw = self1.gw := by
      have k := congrArg (fun z : search.Search => z.gw) e2
      exact k
    rw [q2, q1, heq0]; rfl
  have c := h7
  rw [hself2] at c
  refine c.trans ?_
  simp only [U2rs.Tau.tauPut, g]

set_option maxHeartbeats 1000000 in
theorem upd2Mid_tail_pre (s : Srch) (hI : Inv s) (st : L42.St) (occ : _root_.Array Bool)
    (nx d : Nat) (P_filt P1 P2 : List (List Nat))
    (li nxr ofa ola r1 : Std.I32) (t nn : Std.Usize)
    (a : Std.Array Bool 58#usize) (v : alloc.vec.Vec (Std.Array Std.I32 224#usize))
    (hd6 : d < 6) (hli : li.val = -((st.T : Int) + 1)) (hnx : nxr.val = nx)
    (hnh : s.nh.val = st.H) (hnt : s.nt.val = st.T + 1) (hHT : st.H + st.T ≤ maxN% - 1)
    (ht_eq : t.val = st.H + st.T + 1)
    (hlb_new : (s.lb.val[(60 - ((st.T : Int) + 1)).toNat]!).val = (d : Int))
    (hfL : st.fwdL.length = st.H + st.T) (hfV : st.fwdV.length = st.H + st.T + 1)
    (hlet : ∀ p < st.H + st.T, (s.lb.val[(60 - (st.T : Int) + p).toNat]!).val = (st.fwdL[p]! : Int))
    (hsm : ∀ p < st.H + st.T, st.fwdL[p]! < 6)
    (hpos : ∀ p ≤ st.H + st.T, (s.pb.val[(60 - (st.T : Int) + p).toNat]!).val = (st.fwdV[p]! : Int))
    (hcor : 1 ≤ st.T → (s.lb.val[(60 - (st.T : Int)).toNat]!).val = (st.td.headD 0 : Int) ∧
      st.td.headD 0 < 6 ∧ (s.pb.val[(60 - (st.T : Int) + 1).toNat]!).val = (st.tp.getD 1 0 : Int))
    (hnxp : (s.pb.val[(60 - ((st.T : Int) + 1)).toNat]!).val = (nx : Int))
    (hocc : ∀ p < 131072, ((s.occ.val[p]!).val ≠ 0 ↔ L42.occ' occ nx p = true))
    (halw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true))
    (hla : (ofa.val = 1048576 ∧ ∀ p < st.H + st.T, ax st.fwdL[p]! ≠ ax d) ∨
      (∃ p < st.H + st.T, ofa.val = -(st.T : Int) + p ∧ ax st.fwdL[p]! = ax d ∧
        ∀ p' < p, ax st.fwdL[p']! ≠ ax d))
    (hv_len : v.val.length = s.pend.val.length)
    (hv_old : ∀ j, j ≠ t.val → v.val[j]! = s.pend.val[j]!)
    (ht_pend : t.val < s.pend.val.length)
    (hobl : s.obs.val.length = 224) (hnn_room : nn.val ≤ 224)
    (hPR0 : PendRel s.obs v t.val nn.val P_filt)
    (hLt0 : PendLtNobs v t.val nn.val s.nobs.val)
    (hcurt : L42.addCurtain occ nx d true st.fwdL st.fwdV P_filt = some P1)
    (hpsi : L42.addCorner occ nx
      (if st.T ≥ 1 then L42.cornerSite d (st.td.headD 0) nx (st.tp.getD 1 0) else none) P1 = some P2)
    (w : List Nat)
    (hcw : s.c.crank = true → U2rs.Face.FaceWord w ∧ U2rs.Face.FaceNode s w (st.H) (st.T + 1))
    (hlw : s.c.lib = true → U2rs.Lib.LibWord w ∧ U2rs.Lib.LibNode s w (st.H) (st.T + 1))
    (htau : s.c.tau = 1#i32) (hTN : U2rs.Tau.TauNode s w (st.H) (st.T + 1)) (hs : Lean42.Spec.Survive w)
    (hτ : Lean42.Spec.TauOK w) (hlen : w.length ≤ maxN%) (hr1 : r1.val = (w.length - (st.H) - (st.T + 1) : Int))
    (hzr : s.c.tauz = true → s.c.stair = true → U2rs.Tau.ZrHyp s w (st.H) (st.T + 1)) (hray : U2rs.Tau.RayOk s)
    (hts : U2rs.Tau.TstAt s (st.H + st.T)) :
    PSpec (upd2Mid s 1#i32 li nxr ofa ola r1 t a v nn)
      (fun r => ∃ (s5 : Srch) (nn5 : Std.Usize) (Q : List (List Nat)), upd2Tail0 s5 t nn5 r1 = ok r ∧ Inv s5 ∧
        Update2Frame (U2rs.Tau.tauPut s s5) s5 t.val ∧ PendRel s5.obs s5.pend t.val nn5.val (P2 ++ Q) ∧
        PendLtNobs s5.pend t.val nn5.val s5.nobs.val ∧ nn5.val ≤ 224 ∧
        s5 = { U2rs.Tau.tauPut s s5 with obs := s5.obs, nobs := s5.nobs, pend := s5.pend, gw := { s.gw with wi_ok := a } } ∧
        U2rs.Tau.RayOk s5 ∧ (s.c.tauz = true → s.c.stair = true → U2rs.Tau.ZrHyp s5 w (st.H) (st.T + 1)) ∧
        U2rs.Tau.TstAt s5 t.val ∧
        ∀ ob ∈ Q, ∃ x, ob = [x] ∧ L42.SP.Gap w (st.H) (st.T + 1) x) := by
  unfold upd2Mid
  have hI0 : Inv { s with pend := v, gw := { s.gw with wi_ok := a } } :=
    { occ_len := hI.occ_len, cinf_len := hI.cinf_len, allowed_len := hI.allowed_len
      n_rng := hI.n_rng, nh_rng := hI.nh_rng, nt_rng := hI.nt_rng, nht_rng := hI.nht_rng
      cnt_rng := hI.cnt_rng, pos_ok := hI.pos_ok, pos_dist := hI.pos_dist
      nobs_rng := hI.nobs_rng }
  have hFr0 : Update2Frame s { s with pend := v, gw := { s.gw with wi_ok := a } } t.val :=
    { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
      nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
      cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
      obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
      pend_len := hv_len, pend_old := hv_old, npend_old := fun _ _ => rfl }
  have hPR0' : PendRel ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).obs
      ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pend t.val nn.val P_filt := hPR0
  have hLt0' : PendLtNobs ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pend
      t.val nn.val ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nobs.val := hLt0
  have hobl0 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).obs.val.length = 224 := hobl
  have ht0_pend : t.val < ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pend.val.length := by show t.val < v.val.length; omega
  have hnh0 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nh.val = st.H := hnh
  have hnt0 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nt.val = st.T + 1 := hnt
  have hlet0 : ∀ p < st.H + st.T, (({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).lb.val[(60 - (st.T : Int) + p).toNat]!).val = (st.fwdL[p]! : Int) := hlet
  have hpos0 : ∀ p ≤ st.H + st.T, (({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pb.val[(60 - (st.T : Int) + p).toNat]!).val = (st.fwdV[p]! : Int) := hpos
  have hocc0 : ∀ p < 131072, ((({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).occ.val[p]!).val ≠ 0 ↔ L42.occ' occ nx p = true) := hocc
  have halw0 : ∀ p, p < 131072 → ((({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).allowed.val[p]!).val ≠ 0 ↔ allowedR p = true) := halw
  have hlb0 : (({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).lb.val[(60 - ((st.T : Int) + 1)).toNat]!).val = (d : Int) := hlb_new
  have hnobs0_eq : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nobs.val = s.nobs.val := rfl
  have heq0 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch) = withPend s v a := rfl
  generalize ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch) = s0 at heq0 hI0 hFr0 hPR0' hLt0' hobl0 ht0_pend hnh0 hnt0 hlet0 hpos0 hocc0 halw0 hlb0 hnobs0_eq ⊢
  refine PSpec.bind_spec (lt_spec s0 li (by omega)) ?_
  intro e he_eq
  have he : e.val = d := by
    rw [he_eq]
    rw [show (60 + li.val).toNat = (60 - ((st.T : Int) + 1)).toNat by omega]
    exact hlb0
  refine PSpec.bind (fun x1 hx1 => ?_)
  have h1 := upd_curtain_tail hI0 st occ nx d P_filt P1 li ofa ola e t nn
    hd6 he hli hnh0 hnt0 hHT hfL hfV hlet0 hsm hpos0 hocc0 halw0 hla
    (by omega) ht0_pend hcurt x1 hx1
  obtain ⟨⟨ok1, nn1⟩, self1⟩ := x1
  obtain ⟨hok1, hAdd1, hm1⟩ := h1
  dsimp only at hok1 hAdd1 hm1
  subst hok1
  simp only [Std.uncurry_apply_pair, ite_true]
  have hI1 : Inv self1 := hAdd1.inv hI0 (by rw [hAdd1.2.1]; omega)
  have hFr1 : Update2Frame s self1 t.val := hFr0.trans hAdd1.frame
  obtain ⟨hPR1, hLt1⟩ := hAdd1.pendRel hPR0' hLt0' (addCurtain_sub hcurt)
  refine PSpec.bind (fun x2 hx2 => ?_)
  have h2 := upd_psi_tail hI1 st occ nx d P1 P2 li nxr e t nn1
    hd6 he hli hnx (by rw [hFr1.nh]; exact hnh) (by rw [hFr1.nt]; exact hnt) hHT
    (by rw [hFr1.lb, hFr1.pb]; exact hcor) (by rw [hFr1.pb]; exact hnxp)
    (by rw [hFr1.occ]; exact hocc) (by rw [hFr1.allowed]; exact halw)
    (by rw [hFr1.obs_len]; omega)
    (by rw [hFr1.pend_len]; exact ht_pend) hpsi x2 hx2
  obtain ⟨⟨ok2, nn2⟩, self2⟩ := x2
  obtain ⟨hok2, hAdd2, hm2⟩ := h2
  dsimp only at hok2 hAdd2 hm2
  subst hok2
  simp only [Std.uncurry_apply_pair, ite_true]
  have hI2 : Inv self2 := hAdd2.inv hI1 (by rw [hAdd2.2.1, hFr1.obs_len]; omega)
  have hFr2 : Update2Frame s self2 t.val := hFr1.trans hAdd2.frame
  obtain ⟨hPR2, hLt2⟩ := hAdd2.pendRel hPR1 hLt1 (addCorner_sub hpsi)
  have e1 := hAdd1.1
  have e2 := hAdd2.1
  have c2 : self2.c = s.c := hFr2.c
  have hself2 : self2 = { s with obs := self2.obs, nobs := self2.nobs, pend := self2.pend, gw := self2.gw } := by
    have h1 := e1
    have h2 := e2
    generalize self2.obs = x1 at h2 ⊢
    generalize self2.nobs = x2 at h2 ⊢
    generalize self2.pend = x3 at h2 ⊢
    generalize self1.obs = y1 at h1 h2
    generalize self1.nobs = y2 at h1 h2
    generalize self1.pend = y3 at h1 h2
    subst h2 h1 heq0
    rfl
  refine (U2rs.Tau.upd2Rest_tau s self2 1#i32 li e t nn2 r1 w (st.H) (st.T + 1) P2 hI2 hFr2 hself2 hPR2 hLt2
    (by rw [hFr2.obs_len]; exact hobl) (by rw [hFr2.pend_len]; exact ht_pend) (by omega) hTN hs hτ hlen (by omega) hr1
    hzr hray htau (by rw [show t.val - 1 = st.H + st.T by omega]; exact hts) (fun hc => (hcw hc).1) hlw (Or.inr ⟨by simp, by omega, by omega⟩) (by omega) (by rw [he_eq, heq0]; rfl)).mono ?_
  rintro r ⟨s5, nn5, Q', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, h11⟩
  refine ⟨s5, nn5, Q', h1, h2, h3, h4, h5, h6, ?_, h8, h10, h9, h11⟩
  have g : self2.gw = { s.gw with wi_ok := a } := by
    have q1 : self1.gw = s0.gw := by
      have k := congrArg (fun z : search.Search => z.gw) e1
      exact k
    have q2 : self2.gw = self1.gw := by
      have k := congrArg (fun z : search.Search => z.gw) e2
      exact k
    rw [q2, q1, heq0]; rfl
  have c := h7
  rw [hself2] at c
  refine c.trans ?_
  simp only [U2rs.Tau.tauPut, g]

end U2rs
