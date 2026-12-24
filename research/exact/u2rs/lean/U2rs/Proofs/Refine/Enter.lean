import U2rs.Proofs.Refine.WsLen
import U2rs.Proofs.Refine.Step
import U2rs.Proofs.Refine.Upd2Tau
import U2rs.Proofs.Tau.Plane

/-! # `step_body` at the letter of `w` enters the child node of `w` -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace U2rs.Refine
open U2rs

theorem nodeInv_st {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} (h : NodeInv w s occ st)
    (x : u2rs.search.Stats) : NodeInv w { s with st := x } occ st :=
  { good := h.good, rel := rel_congr h.rel rfl, inv := inv_congr h.inv rfl h.inv.nobs_rng
    tinv := h.tinv, oinv := h.oinv, la := h.la, fa := h.fa, cfg := h.cfg, word := h.word, wsl := h.wsl,
    plane := U2rs.Plane.planeAt_congr h.plane rfl rfl h.rel.hH h.rel.hT (by have := h.rel.hHT; omega) (fun _ _ _ => rfl), clean := h.clean.congr rfl rfl, obs_len := h.obs_len
    pend_len := h.pend_len, nobs := h.nobs, npend := h.npend, pend := h.pend, lt := h.lt, nodup := h.nodup
    ray := h.ray.mono rfl (le_refl _) (fun _ _ => rfl), tst := h.tst, gw := h.gw, wi := h.wi, ends := h.ends }

theorem nodeCore_planeOnly {w : List Nat} {s s1 : Srch} {occ : _root_.Array Bool} {st : L42.St}
    (h : NodeCore w s occ st) (e : U2rs.Plane.PlaneOnly s s1) : NodeCore w s1 occ st := by
  unfold U2rs.Plane.PlaneOnly at e
  generalize s1.crs = a1 at e
  generalize s1.cmn = a2 at e
  generalize s1.cmx = a3 at e
  generalize s1.cdef = a4 at e
  generalize s1.badl = a5 at e
  generalize s1.runm = a6 at e
  subst e
  exact { good := h.good, rel := rel_congr h.rel rfl, inv := inv_congr h.inv rfl h.inv.nobs_rng
          tinv := h.tinv, oinv := h.oinv, la := h.la, fa := h.fa, cfg := h.cfg, word := h.word, wsl := h.wsl
          clean := h.clean.congr rfl rfl, obs_len := h.obs_len, pend_len := h.pend_len, nobs := h.nobs
          npend := h.npend, pend := h.pend, lt := h.lt, nodup := h.nodup, ray := h.ray.mono rfl (le_refl _) (fun _ _ => rfl), tst := h.tst, gw := h.gw, wi := h.wi
          ends := h.ends }

theorem nodeCore_st {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} (h : NodeCore w s occ st)
    (x : u2rs.search.Stats) : NodeCore w { s with st := x } occ st :=
  { good := h.good, rel := rel_congr h.rel rfl, inv := inv_congr h.inv rfl h.inv.nobs_rng
    tinv := h.tinv, oinv := h.oinv, la := h.la, fa := h.fa, cfg := h.cfg, word := h.word, wsl := h.wsl
    clean := h.clean.congr rfl rfl, obs_len := h.obs_len, pend_len := h.pend_len, nobs := h.nobs
    npend := h.npend, pend := h.pend, lt := h.lt, nodup := h.nodup, ray := h.ray.mono rfl (le_refl _) (fun _ _ => rfl), tst := h.tst, gw := h.gw, wi := h.wi
    ends := h.ends }

theorem clean_push {s s2 : Srch} {n : Nat} (h : CinfClean s) (hn : n < 131072)
    (e : s2.cinf.val = s.cinf.val.set n (s.cinf.val[n]! ||| 128#u8)) (ec : s2.cobl = s.cobl) : CinfClean s2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [e, List.length_set]; exact h1, fun p hp => ?_, by rw [ec]; exact h3, by rw [ec]; exact h4⟩
  rw [e, gsetv _ _ _ _ (by omega)]
  split
  · exact u8_or128_low _ (h2 n hn)
  · exact h2 p hp

/-- `pre1_ok` accepts at a child of a node of the representative word: the obligations of the parent have their sites
in the closed gap of the child -/
theorem pre1_accepts {w : List Nat} {s s2 : Srch} {occ0 occ1 : _root_.Array Bool} {st st1 : L42.St}
    (hS : Lean42.Spec.Survive w) (hN : w.length ≤ maxN%) (hI : NodeCore w s occ0 st) (hc : Opts s2.c)
    (hR : Rel s2 occ1 st1 w.length) (hG : L42.SP.Good w occ1 st1) (hsub : st.H ≤ st1.H ∧ st1.H ≤ st.H + 1 ∧ st.T ≤ st1.T ∧
      st1.T ≤ st.T + 1) (hobs : s2.obs = s.obs) (hpend : s2.pend = s.pend) (hnpend : s2.npend = s.npend)
    (hray : U2rs.Tau.RayOk s2)
    (hhd : s2.hd.val = (st1.hdE : Int)) (htl : s2.tl.val = (st1.tlE : Int))
    (s1 : Srch) (e1 : s1 = { s2 with nlo := s1.nlo, nhi := s1.nhi, cdef := s1.cdef, gw := s1.gw, st := s1.st })
    (hcd : ∀ q < 3, (s1.cdef.val[q]!).val ≤ U2rs.Travel.gq w st1.H st1.T q)
    (i n : Std.Usize) (b1 : Bool) (hi : i.val = st.H + st.T) (hn : n = s1.npend.val[i.val]!)
    (h : u2rs.search.Search.pre1_ok s1 i n = ok b1) : b1 = true := by
  have N := tnode_of hS hN hR hG hhd htl
  have hN1 : U2rs.Travel.TNode s1 w st1.H st1.T := by
    rw [e1]; exact ⟨N.surv, N.lenMax, N.gap, N.hn, N.hhd, N.htl, N.hcnt⟩
  have hge : st.H + st.T + 1 ≤ w.length := by have := hI.good.gap; omega
  have en : n.val = (s.npend.val[st.H + st.T]!).val := by
    rw [hn, e1, hi]; show (s2.npend.val[st.H + st.T]!).val = _; rw [hnpend]
  have hPR : PendRel s1.obs s1.pend i.val n.val st.pend := by
    have e2 : s1.obs = s.obs := by rw [e1]; exact hobs
    have e3 : s1.pend = s.pend := by rw [e1]; exact hpend
    rw [e2, e3, hi, en]; exact hI.pend
  have hgap : ∀ ob ∈ st.pend, ∃ x ∈ ob, ∃ p, st1.H ≤ p ∧ p ≤ w.length - st1.T ∧ x = L42.SP.Pv w p := by
    intro ob hob
    obtain ⟨x, hx, p, hp1, hp2, hxp⟩ := hI.good.pend ob hob
    have := hG.gap
    exact ⟨x, hx, p, by omega, by omega, hxp⟩
  have hpl : s1.pend.val.length = 58 := by
    have e3 : s1.pend = s.pend := by rw [e1]; exact hpend
    rw [e3]; exact hI.pend_len
  obtain ⟨hpre, -⟩ := U2rs.Tau.gapOK_ray (li := i) (np := n) (P := st.pend) hN1 (by omega)
    (by rw [en]; exact le_trans hI.npend (by omega)) hPR hgap (hray.mono (by rw [e1]) (by rw [e1]) (fun q _ => by rw [e1]))
  have hs := U2rs.Travel.pre1_ok_spec s1 w st1.H st1.T i n hN1 hpre
    (fun _ => hcd)
  rw [h, WP.spec_ok] at hs
  exact hs

/-- the node of `w` stays a node when one-site obligations of the gap are added to the pending list, and its
obligations pass the obligation tests -/
theorem good_ext {w : List Nat} {occ : _root_.Array Bool} {nx : Nat} {st : L42.St} {Q : List (List Nat)}
    (hS : Lean42.Spec.Survive w) (hN : w.length ≤ maxN%) (hnx : nx < occ.size)
    (hG : L42.SP.Good w (occ.set! nx true) st)
    (hQ : ∀ ob ∈ Q, ∃ x, ob = [x] ∧ L42.SP.Gap w st.H st.T x) :
    L42.SP.Good w (occ.set! nx true) { st with pend := st.pend ++ Q } ∧
      (st.pend ++ Q).all (L42.fine occ nx st.hdE st.tlE (w.length - st.H - st.T)) = true ∧
      L42.aotOk w.length st.c st.hdE st.tlE (st.pend ++ Q) = true := by
  have hpend : ∀ ob ∈ st.pend ++ Q, ∃ x ∈ ob, L42.SP.Gap w st.H st.T x := by
    intro ob hob
    rcases List.mem_append.1 hob with h | h
    · exact hG.pend ob h
    · obtain ⟨x, rfl, hx⟩ := hQ ob h
      exact ⟨x, List.mem_singleton.2 rfl, hx⟩
  have hhd : st.hdE = L42.SP.Pv w st.H := by
    unfold L42.St.hdE; rw [hG.hp]; simp [L42.SP.hpW, List.range_succ]
  have htl : st.tlE = L42.SP.Pv w (w.length - st.T) := by
    unfold L42.St.tlE; rw [hG.tp]
    simp [L42.SP.tpW, List.range_succ_eq_map]
  have eocc : L42.occ' occ nx = L42.occAt (occ.set! nx true) := by
    funext p
    unfold L42.occ' L42.occAt
    rw [getD_set _ _ _ hnx]
    by_cases hpn : p = nx <;> simp [hpn]
  refine ⟨⟨hG.gap, hG.hp, hG.hd, hG.tp, hG.td, hG.c, hpend, hG.size, hG.occ⟩, ?_, ?_⟩
  · rw [hhd, htl, show w.length - st.H - st.T = w.length - st.T - st.H by omega]
    exact List.all_eq_true.2 fun ob hob =>
      L42.SP.fine_gap hS (by omega) (by rw [eocc]; exact hG.occ) hG.gap (hpend ob hob)
  · rw [hhd, htl, hG.c]
    exact L42.SP.aotOk_gap hS (by omega) hG.gap _ hpend

set_option maxHeartbeats 1000000 in
/-- `update2` after a head push with the letter `dn` of `w`; `sC` is the pushed state, `s` the parent -/
theorem upd_head (W : WalkFacts) {w : List Nat} {s sC s3 : Srch} {occ : _root_.Array Bool} {st st1 : L42.St}
    {dn : Nat} {nx li ofa ola r1 : Std.I32} {b : Bool}
    (hS : Lean42.Spec.Survive w) (hN : w.length ≤ maxN%) (hI : NodeCore w s occ st) (hge : st.H + st.T + 2 ≤ w.length)
    (hd6 : dn < 6) (hnx : nx.val = (L42.mv st.hdE dn : Int)) (hnxlt : L42.mv st.hdE dn < 131072)
    (hends : 2 ≤ st.H + 1 + st.T → 1 ≤ st.T)
    (hst : L42.headStep occ w.length st dn (w.length - st.H - st.T) false false false = some st1)
    (hG : L42.SP.Good w (occ.set! st1.hdE true) st1)
    (hRC : Rel sC (occ.set! (L42.mv st.hdE dn) true) st1 w.length) (hIC : Inv sC) (laC : LaOk sC st1) (faC : FaOk sC st1)
    (hcC : Opts sC.c) (hwC : WordHyps sC.c w) (hτ : Lean42.Spec.TauOK w) (cc : sC.c = s.c) (ct : sC.tst = s.tst) (hwsC : sC.ws.val.length = 58) (hplC : U2rs.Plane.PlaneAt w sC st1.H st1.T)
    (hclC : CinfClean sC) (c2 : sC.obs = s.obs) (c3 : sC.nobs = s.nobs)
    (c4 : sC.pend = s.pend) (c5 : sC.npend = s.npend) (c8 : sC.rayidx = s.rayidx) (c9 : sC.zr4 = s.zr4) (hgwC : GwReach sC.gw)
    (xhd : sC.hd.val = (st1.hdE : Int)) (xtl : sC.tl.val = (st1.tlE : Int))
    (hli : li = s.nh) (hola : ola = s.la.val[ax dn]!) (hr1 : r1.val = (w.length - st.H - st.T - 1 : Int))
    (hupd : u2rs.search.Search.update2 sC 0#i32 li nx ofa ola r1 = ok (b, s3)) :
    b = true ∧ (∃ st1x : L42.St, st1x.H = st1.H ∧ st1x.T = st1.T ∧ NodeInv w s3 (occ.set! st1.hdE true) st1x) ∧
      Keep sC s3 ∧
      ∀ j : Nat, j < 58 → j ≠ st.H + st.T + 1 → wiRow s3.gw j = wiRow sC.gw j := by
  obtain ⟨-, -, P1, P2, hcurt, hpsi, hP2, hfine, haot, eH, eT, ehp, ehd, etp, etd, ec⟩ := headStep_parts hst
  have ehdE : st1.hdE = L42.mv st.hdE dn := by unfold L42.St.hdE; rw [ehp]; rfl
  have etlE : st1.tlE = st.tlE := by unfold L42.St.tlE; rw [etp]
  have hsz : occ.size = 131072 := hI.good.size
  rw [ehdE] at hG
  have hso : L42.TreeL42.stepOpt ⟨w.length, 0, 1, 0, 1, 0, 0, false, false, false⟩ 0 (w.length - 1 - st.H - st.T) occ st dn = some st1 := by
    unfold L42.TreeL42.stepOpt
    rw [if_pos (by decide), show w.length - 1 - st.H - st.T + 1 = w.length - st.H - st.T by omega]; exact hst
  have hT1 := L42.TreeL42.stepOpt_TInv hI.tinv hd6 hso
  have hO1 := U2rsLeaf.stepOpt_OInv _ 0 _ occ st st1 dn hI.tinv hI.oinv hd6 hso
  have hnd1 := U2rsLeaf.stepOpt_PendNodup _ 0 _ occ st st1 dn hI.tinv hI.oinv (fun ob h => (hI.nodup ob h).2) hd6 hso
  rw [if_pos (by decide), ehdE] at hO1
  have hbLlen : st.backL.length = st.H + st.T := lside_len hI.rel 0
  generalize hnxn : L42.mv st.hdE dn = nxn at *
  -- the first loop
  rw [update2_eq_pre] at hupd
  have hnpv : (sC.npend.val[st.H + st.T]!).val ≤ 224 := by rw [c5]; exact hI.npend
  have hnbv : sC.nobs.val ≤ 224 := by rw [c3]; exact hI.nobs
  have hpdl : sC.pend.val.length = 58 := by rw [c4]; exact hI.pend_len
  have hobl : sC.obs.val.length = 224 := by rw [c2]; exact hI.obs_len
  have hCnh := hRC.hH
  have hCnt := hRC.hT
  obtain ⟨⟨t1, a, v, nn⟩, -, ⟨ht1, ha, hvl, hvo, hnn, hPR0, hLt0⟩, hupd⟩ := step_ok
    (upd2Pre_spec sC st.H st.T nxn st.pend (st.pend.filter fun ob => !(ob.contains nxn)) nx hnx hnxlt
      (by rw [hCnh, hCnt, eH, eT]; push_cast; ring) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [c2, c4, c5]; exact hI.pend)
      (by rw [c3, c4, c5]; exact hI.lt)
      (fun ob h1 h2 => mem_filter_not_contains h1 h2)) hupd
  dsimp only at ht1 ha hvl hvo hnn hPR0 hLt0 hupd
  have hbVlen : st.backV.length = st.H + st.T + 1 := by
    unfold L42.St.backV
    rw [List.length_append, List.length_drop, List.length_reverse, hI.rel.hp_len, hI.rel.tp_len]; omega
  have hbL1 : st1.backL = dn :: st.backL := backL_cons_hd ehd etd
  have hbV1 : st1.backV = nxn :: st.backV := by unfold L42.St.backV; rw [ehp, etp]; rfl
  have h6 : 6 ≤ w.length := by have := hcC.n.1; have := hRC.hN; omega
  have hch : ∀ a, a < 3 → U2rs.Plane.chainS sC a = U2rs.Plane.chainOf w a st1.H st1.T :=
    fun a ha => U2rs.Plane.chain_of_rel hRC hG hS (by omega) ha
  have hPI := hplC.2 hcC.prime
  have hTN : U2rs.Tau.TauNode sC w st1.H st1.T :=
    have N := tnode_of hS hN hRC hG xhd xtl
    { toFaceNode := U2rs.Face.faceNode_of_rel hRC hIC hG rfl, hd := N.hhd, tl := N.htl }
  have hZ := U2rs.Tau.zrHyp_of_inv (hwC.prime hcC.prime) h6 hPI hch
  have hrayC : U2rs.Tau.RayOk sC := hI.ray.mono c8 (by rw [c3]) (fun q _ => by rw [c2])
  have htsC : U2rs.Tau.TstAt sC (st.H + st.T) := hI.tst.congr c9 (by rw [ct])
  obtain ⟨s4, nn4, Q, e4, hI4, hF4, hPR4, hLt4, hnn4, he4, hray4, hz4, hts4, hQ⟩ := upd2Mid_head_pre sC hIC st occ nxn dn
    (st.pend.filter fun ob => !(ob.contains nxn)) P1 P2 li nx ofa ola r1 t1 nn a v hd6
    (by rw [hli]; exact hI.rel.hH) hnx (by rw [hCnh, eH]; push_cast; rfl) (by rw [hCnt, eT]) (by omega) ht1
    (by have := hRC.backL_get 0 (by omega)
        rw [hbL1, eH, show 60 + (st.H + 1) - 1 - 0 = (60 + (st.H : Int)).toNat by omega] at this; exact this)
    hbLlen hbVlen
    (by intro p hp
        have := hRC.backL_get (p + 1) (by omega)
        rw [hbL1, eH, show 60 + (st.H + 1) - 1 - (p + 1) = (60 + (st.H : Int) - 1 - p).toNat by omega,
          List.getElem!_cons_succ] at this
        exact this)
    (by intro p hp
        exact backL_small hI.rel p hp)
    (by intro p hp
        have := backV_get hRC (p + 1) (by omega)
        rw [hbV1, eH, show 60 + (st.H + 1) - (p + 1) = (60 + (st.H : Int) - p).toNat by omega,
          List.getElem!_cons_succ] at this
        exact this)
    (by intro h1
        have l1 := hI.rel.hd_len
        have l2 := hI.rel.hp_len
        have a1 := hRC.hd (st.H - 1) (by omega)
        have a2 := hRC.hp (st.H - 1) (by omega)
        rw [ehd, eH, show st.H + 1 - 1 - (st.H - 1) = 0 + 1 by omega, List.getElem!_cons_succ] at a1
        rw [ehp, eH, show st.H + 1 - (st.H - 1) = 1 + 1 by omega, List.getElem!_cons_succ] at a2
        have b1 : st.hd.headD 0 = st.hd[0]! := by 
          cases hh : st.hd with
          | nil => rw [hh] at l1; simp at l1; omega
          | cons x xs => rfl
        have b2 : st.hp.getD 1 0 = st.hp[1]! := by
          rw [gb _ _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [show (60 + (st.H : Int) - 1).toNat = 60 + (st.H - 1) by omega, a1, b1]
        · rw [b1, gb _ _ (by omega)]; exact hI.rel.hd_small _ (List.getElem_mem _)
        · rw [show (60 + (st.H : Int) - 1).toNat = 60 + (st.H - 1) by omega, a2, b2])
    (by have := backV_get hRC 0 (by omega)
        rw [hbV1, eH, show 60 + (st.H + 1) - 0 = (60 + (st.H : Int) + 1).toNat by omega] at this; exact this)
    (by intro p hp
        rw [hRC.occR p hp, getD_set _ _ _ (by omega)]
        unfold L42.occ' L42.occAt
        by_cases hpn : p = nxn <;> simp [hpn])
    hRC.alw
    (laOk_to_hla hI.la hd6 hola) hvl hvo (by omega) hobl (by omega)
    hPR0 hLt0 hcurt hpsi w
    (fun hc => ⟨hwC.crank hc, by
      have h := U2rs.Face.faceNode_of_rel hRC hIC hG rfl
      rwa [eH, eT] at h⟩)
    (fun hc => ⟨hwC.lib hc, by
      have h := U2rs.Lib.libNode_of_rel hRC hIC hG rfl
      rwa [eH, eT] at h⟩)
    hcC.tau (by rw [← eH, ← eT]; exact hTN) hS hτ hN (by rw [hr1]; push_cast; ring)
    (fun _ _ => by rw [← eH, ← eT]; exact hZ) hrayC htsC _ hupd
  have hPA4 : U2rs.Plane.PlaneAt w (U2rs.Tau.tauPut sC s4) st1.H st1.T := by
    refine ⟨fun h => absurd (show sC.c.prime = false from h) (by rw [hcC.prime]; decide), fun _ => ?_⟩
    have g : s4.gw = { sC.gw with wi_ok := a } := by
      have k := congrArg (fun z : Srch => z.gw) he4
      exact k
    refine U2rs.Tau.inv_of_zrHyp_tauPut (self2 := { sC with obs := s4.obs, nobs := s4.nobs, pend := s4.pend, gw := s4.gw })
      hPI (by rw [eH, eT]; exact hz4 hcC.tauz hcC.stair) rfl ?_ hch
    refine he4.trans ?_
    simp only [U2rs.Tau.tauPut, g]
  have hupd := e4
  rw [show st.H + 1 = st1.H from eH.symm, show st.T = st1.T from eT.symm] at hQ
  obtain ⟨hGx, hfx, hax⟩ := good_ext (occ := occ) (nx := nxn) hS hN (by omega) hG hQ
  have hends1 : 2 ≤ st1.H + st1.T → 1 ≤ st1.H ∧ 1 ≤ st1.T := by
    rw [eH, eT]; intro h; exact ⟨by omega, hends (by omega)⟩
  obtain ⟨r1b, r2b, r3b, r4b⟩ := tail_node W (s2 := U2rs.Tau.tauPut sC s4) (st1 := { st1 with pend := st1.pend ++ Q }) (P2 := P2 ++ Q) hS hN (by omega) hGx
    { hRC with } hT1 hO1
    (fun ob hob => by
      rcases List.mem_append.1 hob with h | h
      · exact hnd1 ob h
      · obtain ⟨x, rfl, -⟩ := hQ ob h
        exact ⟨by simp, by simp⟩)
    laC faC hcC hwC
    (hclC.congr rfl rfl) hobl hpdl xhd xtl
    hray4 (by show U2rs.Tau.TstAt s4 (st1.H + st1.T); rw [show st1.H + st1.T = t1.val by omega]; exact hts4) hgwC hends1 (by show t1.val = st1.H + st1.T; omega) (by show st1.H + st1.T + 1 ≤ w.length; omega)
    (by show 1 ≤ st1.H + st1.T; omega) hwsC hPA4 hI4 hF4 hPR4 hLt4 (by omega) hI4.nobs_rng
    (by rw [show (U2rs.Tau.tauPut sC s4).gw = sC.gw from rfl, ← ha]; exact he4) (fun ob hob => by
      rcases List.mem_append.1 hob with h | h
      · exact List.mem_append_left _ (hP2 ob h)
      · exact List.mem_append_right _ h)
    hfx hax (by show r1.val = (w.length - st1.H - st1.T : Int); rw [hr1, eH, eT]; push_cast; ring) hupd
  refine ⟨r1b, ⟨{ st1 with pend := st1.pend ++ Q }, rfl, rfl, by rw [ehdE]; exact r2b⟩, r3b, fun j hj hne => r4b j hj (by omega)⟩

set_option maxHeartbeats 1000000 in
/-- the tests after a head push with the letter of `w` -/
theorem tests_head (W : WalkFacts) {w : List Nat} {s s2 s3 : Srch} {occ : _root_.Array Bool} {st st1 : L42.St}
    {d t r nx : Std.I32} {au : Std.Usize} {sv : u2rs.search.StepSave} {b fchg : Bool}
    (hS : Lean42.Spec.Survive w) (hN : w.length ≤ maxN%) (hI : NodeCore w s occ st) (hτ : Lean42.Spec.TauOK w) (hge : st.H + st.T + 2 ≤ w.length)
    (hd : d.val = (Lean42.Spec.dir w st.H : Int)) (hau : au.val = ax (Lean42.Spec.dir w st.H))
    (hnx : nx.val = (L42.mv st.hdE (Lean42.Spec.dir w st.H) : Int))
    (ht : t.val = (st.H + st.T : Int)) (hr : r.val = (w.length - st.H - st.T : Int))
    (hends : 2 ≤ st.H + 1 + st.T → 1 ≤ st.T)
    (hst : L42.headStep occ w.length st (Lean42.Spec.dir w st.H) (w.length - st.H - st.T) false false false = some st1)
    (hG : L42.SP.Good w (occ.set! st1.hdE true) st1)
    (hpush : u2rs.search.Search.step_push s 0#i32 d t nx au = ok (sv, s2))
    (hPA : U2rs.Plane.PlaneAt w s2 st1.H st1.T)
    (htests : u2rs.search.Search.step_tests s2 0#i32 d t r nx sv = ok ((b, fchg), s3)) :
    b = true ∧ (∃ st1x : L42.St, st1x.H = st1.H ∧ st1x.T = st1.T ∧ NodeInv w s3 (occ.set! st1.hdE true) st1x) ∧
      Keep s2 s3 ∧
      ∀ j : Nat, j < 58 → j ≠ st.H + st.T + 1 → wiRow s3.gw j = wiRow s.gw j := by
  have hd6 : Lean42.Spec.dir w st.H < 6 := L42.SP.dir_lt hS.1.2.1 _
  have hwi : s.gw.wi_ok.val[st.H + st.T]! = true →
      (s.gw.wi_dead.val[st.H + st.T]!).val.testBit (Lean42.Spec.dir w st.H) = false := hI.wi
  obtain ⟨-, -, P1, P2, -, -, -, -, -, eH, eT, ehp, ehd, etp, etd, ec⟩ := headStep_parts hst
  generalize Lean42.Spec.dir w st.H = dn at hd hau hnx hst hd6 hwi eH eT ehp ehd etp etd ec
  have ehdE : st1.hdE = L42.mv st.hdE dn := by unfold L42.St.hdE; rw [ehp]; rfl
  have etlE : st1.tlE = st.tlE := by unfold L42.St.tlE; rw [etp]
  have P := push_inv s 0#i32 d t nx au hI.inv.occ_len hI.inv.cinf_len hpush
  have X := push_extra s 0#i32 d t nx au hpush
  obtain ⟨kc, ka, kobs, knobs, kpend, knpend, kgw, kst, kout, kray, -⟩ := push_keeps P.frame
  dsimp only at kc ka kobs knobs kpend knpend kgw kst kout kray
  obtain ⟨⟨ho, hci, hnh, hnt, hli, hpb⟩, hB, -, -⟩ := P.head rfl
  dsimp only at ho hci hnh hnt hli hpb
  have hsz : occ.size = 131072 := hI.good.size
  have hG0 := hG
  rw [ehdE] at hG
  set nxn := L42.mv st.hdE dn with hnxn
  have hnxlt : nxn < 131072 := by have := P.nx_rng; omega
  have hR2 : Rel s2 (occ.set! nxn true) st1 w.length :=
    rel_push_head hI.rel hsz (by omega) hI.inv.occ_len hI.inv.cinf_len P X hd hd6 hnx hau eH eT ehp ehd etp etd ec
  have hla1 : LaOk s2 st1 := laOk_push_head hI.la hB hI.rel.hH hau hd6 eH eT (backL_cons_hd ehd etd)
  have hbLlen : st.backL.length = st.H + st.T := lside_len hI.rel 0
  have hfLlen : st.fwdL.length = st.H + st.T := lside_len hI.rel 1
  have hfa1 : FaOk s2 st1 := faOk_push_head hI.fa hB hI.rel.hH (by omega) hau hd6 eH eT hfLlen (fwdL_append_hd ehd etd)
  have hcfg2 : Opts s2.c := by rw [kc]; exact hI.cfg
  have hcl2 : CinfClean s2 := clean_push hI.clean hnxlt (by rw [hci, hnx]; rfl) (by rw [show s2 = _ from P.frame])
  have hI2 : Inv s2 := inv_of_good hS hN hG hR2 (by rw [ho, List.length_set]; exact hI.inv.occ_len)
    (by rw [hci, List.length_set]; exact hI.inv.cinf_len) (by rw [ka]; exact hI.inv.allowed_len)
    (by rw [knobs]; exact hI.inv.nobs_rng)
  -- the tests before `update2`
  have hHT := hR2.hHT
  have hPAg : ∀ (y : Srch) g z, y.nh = s2.nh → y.nt = s2.nt → U2rs.Plane.PlaneAt w y st1.H st1.T →
      U2rs.Plane.PlaneAt w { y with gw := g, st := z } st1.H st1.T := fun y g z h1 h2 h =>
    U2rs.Plane.planeAt_congr h rfl rfl (by rw [h1]; exact hR2.hH) (by rw [h2]; exact hR2.hT) (by omega) (fun _ _ _ => rfl)
  obtain ⟨nlo, nhi, cdef, q, o, l, u, x, r1, hr1, hQ, hupd⟩ := tests_inv
    (Q := fun y => y.nh = s2.nh ∧ y.nt = s2.nt ∧ U2rs.Plane.PlaneAt w y st1.H st1.T)
    (fun y g z h => ⟨h.1, h.2.1, hPAg y g z h.1 h.2.1 h.2.2⟩) (T := st.H + st.T) (n := dn) hcfg2 (by rw [ht]; push_cast; rfl) hd (by omega)
    (fun _ => by rw [kgw]; exact hwi)
    (fun x hx => by
      have hwd : WordHyps s2.c w := by rw [kc]; exact hI.word
      have hfp := U2rs.Plane.planeAt_face hS hN hwd.face hwd.prime (hcfg2.plane4.trans hcfg2.prime.symm) (Or.inl rfl) hR2 hI2 hG hPA
        (by rw [hr, eH, eT]; push_cast; ring) hx
      obtain ⟨nlo, nhi, cdef, e, -⟩ := U2rs.Plane.face_frame_any hx
      exact ⟨hfp.1, by rw [e], by rw [e], hfp.2⟩)
    (fun s1 e1 hq i n b1 hi hn h => pre1_accepts hS hN hI hcfg2 hR2 hG (by omega) kobs kpend knpend (hI.ray.mono kray (by rw [knobs]) (fun q _ => by rw [kobs]))
      (by rw [X.hd, hR2.hH, show (60 + (st1.H : Int)).toNat = 60 + st1.H by omega]; exact hR2.hdE_eq)
      (by rw [X.tl, hR2.hT, show (60 - (st1.T : Int)).toNat = 60 - st1.T by omega]; exact hR2.tlE_eq)
      s1 e1 (U2rs.Plane.planeAt_cdef hq.2.2 (by have := hG.gap; omega)
        (fun a ha => U2rs.Plane.chain_of_rel (rel_congr hR2 (by rw [e1])) hG hS (by omega) ha))
      i n b1 hi hn h) htests
  have xhd : s2.hd.val = (st1.hdE : Int) := by
    rw [X.hd, hR2.hH, show (60 + (st1.H : Int)).toNat = 60 + st1.H by omega]; exact hR2.hdE_eq
  have xtl : s2.tl.val = (st1.tlE : Int) := by
    rw [X.tl, hR2.hT, show (60 - (st1.T : Int)).toNat = 60 - st1.T by omega]; exact hR2.tlE_eq
  obtain ⟨f1, f2, f3, f4⟩ := upd_head W
    (sC := { s2 with nlo := nlo, nhi := nhi, cdef := cdef, gw := { s2.gw with cand_row := q, cand_off := o, cand_len := l, cand_t := u }, st := x })
    hS hN hI hge hd6 hnx hnxlt hends hst hG0 (rel_congr hR2 rfl)
    (inv_congr hI2 rfl hI2.nobs_rng) hla1 hfa1 hcfg2 (by show WordHyps s2.c w; rw [kc]; exact hI.word) hτ kc (by show s2.tst = s.tst; rw [show s2 = _ from P.frame])
    (by show s2.ws.val.length = 58; rw [U2rs.Ws.push_len hpush]; exact hI.wsl) (U2rs.Plane.planeAt_congr hQ.2.2 rfl rfl hR2.hH hR2.hT (by omega) (fun _ _ _ => rfl)) (hcl2.congr rfl rfl) kobs knobs kpend knpend kray (by show s2.zr4 = s.zr4; rw [show s2 = _ from P.frame])
    (GwReach.cand q o l u (by rw [kgw]; exact hI.gw)) xhd xtl hli (by rw [hB.2.2.2.2, hau])
    (by rw [hr1, hr]) hupd
  exact ⟨f1, f2, f3, fun j hj hne => by rw [f4 j hj hne]; show wiRow s2.gw j = _; rw [kgw]⟩

set_option maxHeartbeats 1000000 in
/-- `update2` after a tail push with the letter `dn` of `w`; `sC` is the pushed state, `s` the parent -/
theorem upd_tail (W : WalkFacts) {w : List Nat} {s sC s3 : Srch} {occ : _root_.Array Bool} {st st1 : L42.St}
    {dn : Nat} {nx li ofa ola r1 : Std.I32} {b : Bool}
    (hS : Lean42.Spec.Survive w) (hN : w.length ≤ maxN%) (hI : NodeCore w s occ st) (hge : st.H + st.T + 2 ≤ w.length)
    (hd6 : dn < 6) (hnx : nx.val = (L42.back st.tlE dn : Int)) (hnxlt : L42.back st.tlE dn < 131072)
    (hends : 2 ≤ st.H + 1 + st.T → 1 ≤ st.H)
    (hst : L42.tailStep occ w.length st dn (w.length - st.H - st.T) false false false = some st1)
    (hG : L42.SP.Good w (occ.set! st1.tlE true) st1)
    (hRC : Rel sC (occ.set! (L42.back st.tlE dn) true) st1 w.length) (hIC : Inv sC) (laC : LaOk sC st1) (faC : FaOk sC st1)
    (hcC : Opts sC.c) (hwC : WordHyps sC.c w) (hτ : Lean42.Spec.TauOK w) (cc : sC.c = s.c) (ct : sC.tst = s.tst) (hwsC : sC.ws.val.length = 58) (hplC : U2rs.Plane.PlaneAt w sC st1.H st1.T)
    (hclC : CinfClean sC) (c2 : sC.obs = s.obs) (c3 : sC.nobs = s.nobs)
    (c4 : sC.pend = s.pend) (c5 : sC.npend = s.npend) (c8 : sC.rayidx = s.rayidx) (c9 : sC.zr4 = s.zr4) (hgwC : GwReach sC.gw)
    (xhd : sC.hd.val = (st1.hdE : Int)) (xtl : sC.tl.val = (st1.tlE : Int))
    (hli : li.val = -(s.nt.val + 1)) (hofa : ofa = s.fa.val[ax dn]!) (hr1 : r1.val = (w.length - st.H - st.T - 1 : Int))
    (hupd : u2rs.search.Search.update2 sC 1#i32 li nx ofa ola r1 = ok (b, s3)) :
    b = true ∧ (∃ st1x : L42.St, st1x.H = st1.H ∧ st1x.T = st1.T ∧ NodeInv w s3 (occ.set! st1.tlE true) st1x) ∧
      Keep sC s3 ∧
      ∀ j : Nat, j < 58 → j ≠ st.H + st.T + 1 → wiRow s3.gw j = wiRow sC.gw j := by
  obtain ⟨-, -, P1, P2, hcurt, hpsi, hP2, hfine, haot, eH, eT, ehp, ehd, etp, etd, ec⟩ := tailStep_parts hst
  have ehdE : st1.hdE = st.hdE := by unfold L42.St.hdE; rw [ehp]
  have etlE : st1.tlE = L42.back st.tlE dn := by unfold L42.St.tlE; rw [etp]; rfl
  have hsz : occ.size = 131072 := hI.good.size
  rw [etlE] at hG
  have hso : L42.TreeL42.stepOpt ⟨w.length, 0, 1, 0, 1, 0, 0, false, false, false⟩ 1 (w.length - 1 - st.H - st.T) occ st dn = some st1 := by
    unfold L42.TreeL42.stepOpt
    rw [if_neg (by decide), show w.length - 1 - st.H - st.T + 1 = w.length - st.H - st.T by omega]; exact hst
  have hT1 := L42.TreeL42.stepOpt_TInv hI.tinv hd6 hso
  have hO1 := U2rsLeaf.stepOpt_OInv _ 1 _ occ st st1 dn hI.tinv hI.oinv hd6 hso
  have hnd1 := U2rsLeaf.stepOpt_PendNodup _ 1 _ occ st st1 dn hI.tinv hI.oinv (fun ob h => (hI.nodup ob h).2) hd6 hso
  rw [if_neg (by decide), etlE] at hO1
  have hfLlen : st.fwdL.length = st.H + st.T := lside_len hI.rel 1
  generalize hnxn : L42.back st.tlE dn = nxn at *
  -- the first loop
  rw [update2_eq_pre] at hupd
  have hnpv : (sC.npend.val[st.H + st.T]!).val ≤ 224 := by rw [c5]; exact hI.npend
  have hnbv : sC.nobs.val ≤ 224 := by rw [c3]; exact hI.nobs
  have hpdl : sC.pend.val.length = 58 := by rw [c4]; exact hI.pend_len
  have hobl : sC.obs.val.length = 224 := by rw [c2]; exact hI.obs_len
  have hCnh := hRC.hH
  have hCnt := hRC.hT
  obtain ⟨⟨t1, a, v, nn⟩, -, ⟨ht1, ha, hvl, hvo, hnn, hPR0, hLt0⟩, hupd⟩ := step_ok
    (upd2Pre_spec sC st.H st.T nxn st.pend (st.pend.filter fun ob => !(ob.contains nxn)) nx hnx hnxlt
      (by rw [hCnh, hCnt, eH, eT]; push_cast; ring) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [c2, c4, c5]; exact hI.pend)
      (by rw [c3, c4, c5]; exact hI.lt)
      (fun ob h1 h2 => mem_filter_not_contains h1 h2)) hupd
  dsimp only at ht1 ha hvl hvo hnn hPR0 hLt0 hupd
  have hfVlen : st.fwdV.length = st.H + st.T + 1 := by
    unfold L42.St.fwdV
    rw [List.length_append, List.length_drop, List.length_reverse, hI.rel.hp_len, hI.rel.tp_len]; omega
  have hfL1 : st1.fwdL = dn :: st.fwdL := fwdL_cons_td ehd etd
  have hfV1 : st1.fwdV = nxn :: st.fwdV := by unfold L42.St.fwdV; rw [ehp, etp]; rfl
  have h6 : 6 ≤ w.length := by have := hcC.n.1; have := hRC.hN; omega
  have hch : ∀ a, a < 3 → U2rs.Plane.chainS sC a = U2rs.Plane.chainOf w a st1.H st1.T :=
    fun a ha => U2rs.Plane.chain_of_rel hRC hG hS (by omega) ha
  have hPI := hplC.2 hcC.prime
  have hTN : U2rs.Tau.TauNode sC w st1.H st1.T :=
    have N := tnode_of hS hN hRC hG xhd xtl
    { toFaceNode := U2rs.Face.faceNode_of_rel hRC hIC hG rfl, hd := N.hhd, tl := N.htl }
  have hZ := U2rs.Tau.zrHyp_of_inv (hwC.prime hcC.prime) h6 hPI hch
  have hrayC : U2rs.Tau.RayOk sC := hI.ray.mono c8 (by rw [c3]) (fun q _ => by rw [c2])
  have htsC : U2rs.Tau.TstAt sC (st.H + st.T) := hI.tst.congr c9 (by rw [ct])
  obtain ⟨s4, nn4, Q, e4, hI4, hF4, hPR4, hLt4, hnn4, he4, hray4, hz4, hts4, hQ⟩ := upd2Mid_tail_pre sC hIC st occ nxn dn
    (st.pend.filter fun ob => !(ob.contains nxn)) P1 P2 li nx ofa ola r1 t1 nn a v hd6
    (by rw [hli, hI.rel.hT]) hnx (by rw [hCnh, eH]) (by rw [hCnt, eT]; push_cast; rfl) (by omega) ht1
    (by have := hRC.fwdL_get 0 (by omega)
        rw [hfL1, eT, show 60 - (st.T + 1) + 0 = (60 - ((st.T : Int) + 1)).toNat by omega] at this; exact this)
    hfLlen hfVlen
    (by intro p hp
        have := hRC.fwdL_get (p + 1) (by omega)
        rw [hfL1, eT, show 60 - (st.T + 1) + (p + 1) = (60 - (st.T : Int) + p).toNat by omega,
          List.getElem!_cons_succ] at this
        exact this)
    (by intro p hp
        exact fwdL_small hI.rel p hp)
    (by intro p hp
        have := fwdV_get hRC (p + 1) (by omega)
        rw [hfV1, eT, show 60 - (st.T + 1) + (p + 1) = (60 - (st.T : Int) + p).toNat by omega,
          List.getElem!_cons_succ] at this
        exact this)
    (by intro h1
        have l1 := hI.rel.td_len
        have l2 := hI.rel.tp_len
        have a1 := hRC.td st.T h1 (by omega)
        have a2 := hRC.tp (st.T - 1) (by omega)
        rw [etd, eT, show st.T + 1 - st.T = 0 + 1 by omega, List.getElem!_cons_succ] at a1
        rw [etp, eT, show st.T + 1 - (st.T - 1) = 1 + 1 by omega, List.getElem!_cons_succ] at a2
        have b1 : st.td.headD 0 = st.td[0]! := by
          cases hh : st.td with
          | nil => rw [hh] at l1; simp at l1; omega
          | cons x xs => rfl
        have b2 : st.tp.getD 1 0 = st.tp[1]! := by
          rw [gb _ _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [show (60 - (st.T : Int)).toNat = 60 - st.T by omega, a1, b1]
        · rw [b1, gb _ _ (by omega)]; exact hI.rel.td_small _ (List.getElem_mem _)
        · rw [show (60 - (st.T : Int) + 1).toNat = 60 - (st.T - 1) by omega, a2, b2])
    (by have := fwdV_get hRC 0 (by omega)
        rw [hfV1, eT, show 60 - (st.T + 1) + 0 = (60 - ((st.T : Int) + 1)).toNat by omega] at this; exact this)
    (by intro p hp
        rw [hRC.occR p hp, getD_set _ _ _ (by omega)]
        unfold L42.occ' L42.occAt
        by_cases hpn : p = nxn <;> simp [hpn])
    hRC.alw
    (faOk_to_hla hI.fa hd6 hofa) hvl hvo (by omega) hobl (by omega)
    hPR0 hLt0 hcurt hpsi w
    (fun hc => ⟨hwC.crank hc, by
      have h := U2rs.Face.faceNode_of_rel hRC hIC hG rfl
      rwa [eH, eT] at h⟩)
    (fun hc => ⟨hwC.lib hc, by
      have h := U2rs.Lib.libNode_of_rel hRC hIC hG rfl
      rwa [eH, eT] at h⟩)
    hcC.tau (by rw [← eH, ← eT]; exact hTN) hS hτ hN (by rw [hr1]; push_cast; ring)
    (fun _ _ => by rw [← eH, ← eT]; exact hZ) hrayC htsC _ hupd
  have hPA4 : U2rs.Plane.PlaneAt w (U2rs.Tau.tauPut sC s4) st1.H st1.T := by
    refine ⟨fun h => absurd (show sC.c.prime = false from h) (by rw [hcC.prime]; decide), fun _ => ?_⟩
    have g : s4.gw = { sC.gw with wi_ok := a } := by
      have k := congrArg (fun z : Srch => z.gw) he4
      exact k
    refine U2rs.Tau.inv_of_zrHyp_tauPut (self2 := { sC with obs := s4.obs, nobs := s4.nobs, pend := s4.pend, gw := s4.gw })
      hPI (by rw [eH, eT]; exact hz4 hcC.tauz hcC.stair) rfl ?_ hch
    refine he4.trans ?_
    simp only [U2rs.Tau.tauPut, g]
  have hupd := e4
  rw [show st.H = st1.H from eH.symm, show st.T + 1 = st1.T from eT.symm] at hQ
  obtain ⟨hGx, hfx, hax⟩ := good_ext (occ := occ) (nx := nxn) hS hN (by omega) hG hQ
  have hends1 : 2 ≤ st1.H + st1.T → 1 ≤ st1.H ∧ 1 ≤ st1.T := by
    rw [eH, eT]; intro h; exact ⟨hends (by omega), by omega⟩
  obtain ⟨r1b, r2b, r3b, r4b⟩ := tail_node W (s2 := U2rs.Tau.tauPut sC s4) (st1 := { st1 with pend := st1.pend ++ Q }) (P2 := P2 ++ Q) hS hN (by omega) hGx
    { hRC with } hT1 hO1
    (fun ob hob => by
      rcases List.mem_append.1 hob with h | h
      · exact hnd1 ob h
      · obtain ⟨x, rfl, -⟩ := hQ ob h
        exact ⟨by simp, by simp⟩)
    laC faC hcC hwC
    (hclC.congr rfl rfl) hobl hpdl xhd xtl
    hray4 (by show U2rs.Tau.TstAt s4 (st1.H + st1.T); rw [show st1.H + st1.T = t1.val by omega]; exact hts4) hgwC hends1 (by show t1.val = st1.H + st1.T; omega) (by show st1.H + st1.T + 1 ≤ w.length; omega)
    (by show 1 ≤ st1.H + st1.T; omega) hwsC hPA4 hI4 hF4 hPR4 hLt4 (by omega) hI4.nobs_rng
    (by rw [show (U2rs.Tau.tauPut sC s4).gw = sC.gw from rfl, ← ha]; exact he4) (fun ob hob => by
      rcases List.mem_append.1 hob with h | h
      · exact List.mem_append_left _ (hP2 ob h)
      · exact List.mem_append_right _ h)
    hfx hax (by show r1.val = (w.length - st1.H - st1.T : Int); rw [hr1, eH, eT]; push_cast; ring) hupd
  refine ⟨r1b, ⟨{ st1 with pend := st1.pend ++ Q }, rfl, rfl, by rw [etlE]; exact r2b⟩, r3b, fun j hj hne => r4b j hj (by omega)⟩

set_option maxHeartbeats 1000000 in
/-- the tests after a tail push with the letter of `w` -/
theorem tests_tail (W : WalkFacts) {w : List Nat} {s s2 s3 : Srch} {occ : _root_.Array Bool} {st st1 : L42.St}
    {e : Nat} {d t r nx : Std.I32} {au : Std.Usize} {sv : u2rs.search.StepSave} {b fchg : Bool}
    (hS : Lean42.Spec.Survive w) (hN : w.length ≤ maxN%) (hI : NodeCore w s occ st) (hτ : Lean42.Spec.TauOK w) (hge : st.H + st.T + 2 ≤ w.length)
    (hd : (d ^^^ 1#i32).val = (e : Int)) (hd6 : e < 6) (hd0 : 0 ≤ d.val) (hau : au.val = ax e)
    (hnx : nx.val = (L42.back st.tlE e : Int))
    (ht : t.val = (st.H + st.T : Int)) (hr : r.val = (w.length - st.H - st.T : Int))
    (hends : 2 ≤ st.H + 1 + st.T → 1 ≤ st.H)
    (hst : L42.tailStep occ w.length st e (w.length - st.H - st.T) false false false = some st1)
    (hG : L42.SP.Good w (occ.set! st1.tlE true) st1)
    (hpush : u2rs.search.Search.step_push s 1#i32 d t nx au = ok (sv, s2))
    (hPA : U2rs.Plane.PlaneAt w s2 st1.H st1.T)
    (htests : u2rs.search.Search.step_tests s2 1#i32 d t r nx sv = ok ((b, fchg), s3)) :
    b = true ∧ (∃ st1x : L42.St, st1x.H = st1.H ∧ st1x.T = st1.T ∧ NodeInv w s3 (occ.set! st1.tlE true) st1x) ∧
      Keep s2 s3 ∧
      ∀ j : Nat, j < 58 → j ≠ st.H + st.T + 1 → wiRow s3.gw j = wiRow s.gw j := by
  have hwi : s.gw.wi_ok.val[st.H + st.T]! = true →
      (s.gw.wi_dead.val[st.H + st.T]!).val.testBit (Lean42.Spec.dir w st.H) = false := hI.wi
  obtain ⟨-, -, P1, P2, -, -, -, -, -, eH, eT, ehp, ehd, etp, etd, ec⟩ := tailStep_parts hst
  have ehdE : st1.hdE = st.hdE := by unfold L42.St.hdE; rw [ehp]
  have etlE : st1.tlE = L42.back st.tlE e := by unfold L42.St.tlE; rw [etp]; rfl
  have P := push_inv s 1#i32 d t nx au hI.inv.occ_len hI.inv.cinf_len hpush
  have X := push_extra s 1#i32 d t nx au hpush
  obtain ⟨kc, ka, kobs, knobs, kpend, knpend, kgw, kst, kout, kray, -⟩ := push_keeps P.frame
  dsimp only at kc ka kobs knobs kpend knpend kgw kst kout kray
  obtain ⟨hB, -, -⟩ := P.tail (by decide)
  obtain ⟨ho, hci, hnt, hnh, hli, hpb, -, -, -, hofa, -⟩ := id hB
  dsimp only at ho hci hnh hnt hli hpb
  have hsz : occ.size = 131072 := hI.good.size
  have hG0 := hG
  rw [etlE] at hG
  set nxn := L42.back st.tlE e with hnxn
  have hnxlt : nxn < 131072 := by have := P.nx_rng; omega
  have hR2 : Rel s2 (occ.set! nxn true) st1 w.length :=
    rel_push_tail hI.rel hsz (by omega) hI.inv.occ_len hI.inv.cinf_len P X hd hd6 hnx hau eH eT ehp ehd etp etd ec
  have hbLlen : st.backL.length = st.H + st.T := lside_len hI.rel 0
  have hla1 : LaOk s2 st1 := laOk_push_tail hI.la hB hI.rel.hT (by omega) hau hd6 eH eT hbLlen (backL_append_td ehd etd)
  have hfLlen : st.fwdL.length = st.H + st.T := lside_len hI.rel 1
  have hfa1 : FaOk s2 st1 := faOk_push_tail hI.fa hB hI.rel.hT hau hd6 eH eT (fwdL_cons_td ehd etd)
  have hcfg2 : Opts s2.c := by rw [kc]; exact hI.cfg
  have hcl2 : CinfClean s2 := clean_push hI.clean hnxlt (by rw [hci, hnx]; rfl) (by rw [show s2 = _ from P.frame])
  have hI2 : Inv s2 := inv_of_good hS hN hG hR2 (by rw [ho, List.length_set]; exact hI.inv.occ_len)
    (by rw [hci, List.length_set]; exact hI.inv.cinf_len) (by rw [ka]; exact hI.inv.allowed_len)
    (by rw [knobs]; exact hI.inv.nobs_rng)
  -- the tests before `update2`
  have hHT := hR2.hHT
  have hPAg : ∀ (y : Srch) g z, y.nh = s2.nh → y.nt = s2.nt → U2rs.Plane.PlaneAt w y st1.H st1.T →
      U2rs.Plane.PlaneAt w { y with gw := g, st := z } st1.H st1.T := fun y g z h1 h2 h =>
    U2rs.Plane.planeAt_congr h rfl rfl (by rw [h1]; exact hR2.hH) (by rw [h2]; exact hR2.hT) (by omega) (fun _ _ _ => rfl)
  obtain ⟨nlo, nhi, cdef, q, o, l, u, x, r1, hr1, hQ, hupd⟩ := tests_inv
    (Q := fun y => y.nh = s2.nh ∧ y.nt = s2.nt ∧ U2rs.Plane.PlaneAt w y st1.H st1.T)
    (fun y g z h => ⟨h.1, h.2.1, hPAg y g z h.1 h.2.1 h.2.2⟩) (T := st.H + st.T) (n := d.val.toNat) hcfg2 (by rw [ht]; push_cast; rfl) (by omega) (by omega)
    (fun h => absurd h (by decide))
    (fun x hx => by
      have hwd : WordHyps s2.c w := by rw [kc]; exact hI.word
      have hfp := U2rs.Plane.planeAt_face hS hN hwd.face hwd.prime (hcfg2.plane4.trans hcfg2.prime.symm) (Or.inr rfl) hR2 hI2 hG hPA
        (by rw [hr, eH, eT]; push_cast; ring) hx
      obtain ⟨nlo, nhi, cdef, e, -⟩ := U2rs.Plane.face_frame_any hx
      exact ⟨hfp.1, by rw [e], by rw [e], hfp.2⟩)
    (fun s1 e1 hq i n b1 hi hn h => pre1_accepts hS hN hI hcfg2 hR2 hG (by omega) kobs kpend knpend (hI.ray.mono kray (by rw [knobs]) (fun q _ => by rw [kobs]))
      (by rw [X.hd, hR2.hH, show (60 + (st1.H : Int)).toNat = 60 + st1.H by omega]; exact hR2.hdE_eq)
      (by rw [X.tl, hR2.hT, show (60 - (st1.T : Int)).toNat = 60 - st1.T by omega]; exact hR2.tlE_eq)
      s1 e1 (U2rs.Plane.planeAt_cdef hq.2.2 (by have := hG.gap; omega)
        (fun a ha => U2rs.Plane.chain_of_rel (rel_congr hR2 (by rw [e1])) hG hS (by omega) ha))
      i n b1 hi hn h) htests
  have xhd : s2.hd.val = (st1.hdE : Int) := by
    rw [X.hd, hR2.hH, show (60 + (st1.H : Int)).toNat = 60 + st1.H by omega]; exact hR2.hdE_eq
  have xtl : s2.tl.val = (st1.tlE : Int) := by
    rw [X.tl, hR2.hT, show (60 - (st1.T : Int)).toNat = 60 - st1.T by omega]; exact hR2.tlE_eq
  obtain ⟨f1, f2, f3, f4⟩ := upd_tail W
    (sC := { s2 with nlo := nlo, nhi := nhi, cdef := cdef, gw := { s2.gw with cand_row := q, cand_off := o, cand_len := l, cand_t := u }, st := x })
    hS hN hI hge hd6 hnx hnxlt hends hst hG0 (rel_congr hR2 rfl)
    (inv_congr hI2 rfl hI2.nobs_rng) hla1 hfa1 hcfg2 (by show WordHyps s2.c w; rw [kc]; exact hI.word) hτ kc (by show s2.tst = s.tst; rw [show s2 = _ from P.frame])
    (by show s2.ws.val.length = 58; rw [U2rs.Ws.push_len hpush]; exact hI.wsl) (U2rs.Plane.planeAt_congr hQ.2.2 rfl rfl hR2.hH hR2.hT (by omega) (fun _ _ _ => rfl)) (hcl2.congr rfl rfl) kobs knobs kpend knpend kray (by show s2.zr4 = s.zr4; rw [show s2 = _ from P.frame])
    (GwReach.cand q o l u (by rw [kgw]; exact hI.gw)) xhd xtl hli (by rw [hofa, hau])
    (by rw [hr1, hr]) hupd
  exact ⟨f1, f2, f3, fun j hj hne => by rw [f4 j hj hne]; show wiRow s2.gw j = _; rw [kgw]⟩

end U2rs.Refine
