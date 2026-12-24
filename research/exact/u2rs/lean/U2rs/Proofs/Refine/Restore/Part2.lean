import U2rs.Proofs.Refine.TourWGen
import U2rs.Proofs.Refine.OblKeep
import U2rs.Proofs.Refine.AotKGen
import U2rs.Proofs.Refine.LeafNode
import U2rs.Proofs.Tau.Frame
import U2rs.Proofs.Plane.Undo
import U2rs.Proofs.Refine.Restore.Part1

/-! Part 2 of 3 of `U2rs.Proofs.Refine.Restore` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
namespace U2rs
namespace Refine
open U2rs U2rs.Main

/-- **the frame of `step_tests`** (`Main.TestsFrame`), from any clean state of the campaign -/
theorem tests_frame {s : Srch} {side d t r nx : Std.I32} {sv : u2rs.search.StepSave}
    {b fchg : Bool} {s' : Srch} (hc : Opts s.c) (hcl : CinfClean s) (hg : GwReach s.gw)
    (h0 : 0 ≤ s.nh.val) (h1 : 0 ≤ s.nt.val) (hn : sv.nobs = s.nobs) (hz : sv.svcd = s.cdef) (hzr : sv.szr4 = s.zr4)
    (hts : U2rs.Tau.TstAt s ((s.nh.val + s.nt.val).toNat - 1))
    (h : u2rs.search.Search.step_tests s side d t r nx sv = ok ((b, fchg), s')) :
    TestsFrame s sv fchg s' ∧ s'.collected = s.collected ∧ s'.code = s.code ∧ U2rs.Plane.PlaneKeep s s' ∧
      (∀ j : Nat, j ≠ (s.nh.val + s.nt.val).toNat → s'.tst.val[j]! = s.tst.val[j]!) ∧
      (b = true → U2rs.Tau.TstAt s' (s.nh.val + s.nt.val).toNat) := by
  obtain ⟨nlo, nhi, cdef, q, o, l, u, x, sC, eC, hcd, hcase⟩ := tests_any hc h
  have cC : Core { s with cdef := cdef } sC := by rw [eC]; rfl
  have tC : Tabs s sC := by rw [eC]; rfl
  have nC : sC.npend = s.npend := by rw [eC]
  have gC : GwReach sC.gw := by rw [eC]; exact GwReach.cand q o l u hg
  -- it is enough to know the kept fields, the obligations, the counters and the tau state
  have fin : ∀ {T : Nat} (x : Srch), (T : Int) = s.nh.val + s.nt.val →
      Core (U2rs.Tau.tauPut { s with cdef := cdef } x) s' → (s'.zr4 = s.zr4 → s'.cdef = cdef) →
      OblKeep s.nobs.val T s s' → (∀ j, j ≠ T → s'.npend.val[j]! = s.npend.val[j]!) →
      (∀ j : Nat, j ≠ T → s'.tst.val[j]! = s.tst.val[j]!) → (b = true → U2rs.Tau.TstAt s' T) →
      TestsFrame s sv fchg s' ∧ s'.collected = s.collected ∧ s'.code = s.code ∧ U2rs.Plane.PlaneKeep s s' ∧
        (∀ j : Nat, j ≠ (s.nh.val + s.nt.val).toNat → s'.tst.val[j]! = s.tst.val[j]!) ∧
        (b = true → U2rs.Tau.TstAt s' (s.nh.val + s.nt.val).toNat) := by
    intro T x hT a hcdz k n rows hok
    have hTn : (s.nh.val + s.nt.val).toNat = T := by omega
    unfold Core U2rs.Tau.tauPut at a
    simp only [Prod.mk.injEq] at a
    obtain ⟨a1, a2, a3, a4, acb, a5, a6, a7, a8, a9, a10, a11, a12, -, -, -, a16, a17, a18, a19, a20, a21,
      b1, b2, b3, b4, b5, -⟩ := a
    refine ⟨?_, a20, a21, ⟨b1, b2, b3, b4, b5⟩, fun j hj => rows j (by omega), fun h => by rw [hTn]; exact hok h⟩
    exact {
      c := a1, allowed := a2, occ := a3, cinf := a4, cobl := acb, nh := a7, nt := a8, cnt := a9, fa := a10, la := a11
      replay_len := a16, replay := a17, collect_on := a18, split_depth := a19
      nobs_mono := by rw [hn]; exact k.nobs
      obs_len := k.obs_len
      obs_old := fun o h1 h2 ho => by
        have := k.obs_old o (by rw [← hn]; exact ho)
        rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
        exact Option.some.inj this
      pend_len := k.pend_len
      pend_old := fun j hj => by
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, k.pend_old j (by omega)]
      npend_old := fun j hj => n j (by omega)
      pb := a5, lb := a6
      out_mono := fun v hv => by rw [a12]; exact hv
      cdef := fun h e => by rw [hcdz (by rw [e, hzr]), hz]; exact hcd h }
  -- a state that keeps everything but `cdef`
  have fin1 : ∀ {T : Nat}, (T : Int) = s.nh.val + s.nt.val → Core { s with cdef := cdef } s' →
      OblKeep s.nobs.val T s s' → (∀ j, j ≠ T → s'.npend.val[j]! = s.npend.val[j]!) → b = false →
      TestsFrame s sv fchg s' ∧ s'.collected = s.collected ∧ s'.code = s.code ∧ U2rs.Plane.PlaneKeep s s' ∧
        (∀ j : Nat, j ≠ (s.nh.val + s.nt.val).toNat → s'.tst.val[j]! = s.tst.val[j]!) ∧
        (b = true → U2rs.Tau.TstAt s' (s.nh.val + s.nt.val).toNat) := by
    intro T hT a k n hb
    have a' := a
    unfold Core at a'
    simp only [Prod.mk.injEq] at a'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcd', -, -, -, -, -, -, -, -, -, -, -, htst⟩ := a'
    refine fin { s with cdef := cdef } hT a (fun _ => hcd') k n (fun _ _ => by rw [htst])
      (fun h => absurd h (by rw [hb]; decide))
  have k0 : OblKeep s.nobs.val (s.nh.val + s.nt.val).toNat s s :=
    ⟨rfl, fun _ _ => rfl, le_refl _, rfl, fun _ _ => rfl⟩
  have hT0 : (((s.nh.val + s.nt.val).toNat : Nat) : Int) = s.nh.val + s.nt.val := by omega
  rcases hcase with ⟨hbf, rfl⟩ | ⟨r1, hu⟩
  · exact fin1 hT0 cC (k0.tabs tC) (fun j _ => by rw [nC]) hbf
  · have c0 := cC
    unfold Core at c0
    simp only [Prod.mk.injEq] at c0
    rw [update2_eq_pre] at hu
    obtain ⟨⟨t1, a, v, nn⟩, hpre, hu⟩ := ok_bind_inv hu
    obtain ⟨ht1, -⟩ := pre_any (by rw [c0.2.2.2.2.2.2.2.1]; exact h0) (by rw [c0.2.2.2.2.2.2.2.2.1]; exact h1) hpre
    rw [c0.2.2.2.2.2.2.2.1, c0.2.2.2.2.2.2.2.2.1] at ht1
    change (t1.val : Int) = s.nh.val + s.nt.val at ht1
    have hp := pre_pend hpre
    dsimp only at hu
    have k1 : OblKeep s.nobs.val t1.val s sC := by
      have : (s.nh.val + s.nt.val).toNat = t1.val := by omega
      rw [← this]; exact k0.tabs tC
    let s0 : Srch := { sC with pend := v, gw := { sC.gw with wi_ok := a } }
    have g0 : GwReach s0.gw := GwReach.mark a gC
    have ks0 : OblKeep s.nobs.val t1.val s s0 :=
      ⟨k1.obs_len, k1.obs_old, k1.nobs, hp.1.trans k1.pend_len, fun j hj => (hp.2 j hj).trans (k1.pend_old j hj)⟩
    have cs0 : Core { s with cdef := cdef } s0 := cC
    have R0 : Core s0 s0 ∧ s0.npend = s0.npend := ⟨rfl, rfl⟩
    have done : ∀ {y : Srch}, ok (false, y) = ok (b, s') → Core s0 y → y.npend = s0.npend →
        OblKeep s.nobs.val t1.val s y →
        TestsFrame s sv fchg s' ∧ s'.collected = s.collected ∧ s'.code = s.code ∧ U2rs.Plane.PlaneKeep s s' ∧
        (∀ j : Nat, j ≠ (s.nh.val + s.nt.val).toNat → s'.tst.val[j]! = s.tst.val[j]!) ∧
        (b = true → U2rs.Tau.TstAt s' (s.nh.val + s.nt.val).toNat) := by
      intro y hy a b' c
      have h' := Aeneas.Std.Result.ok_injective hy
      rw [Prod.mk.injEq] at h'
      rw [h'.2] at a b' c
      exact fin1 ht1 (cs0.trans a) c (fun j _ => by rw [b']; show sC.npend.val[j]! = _; rw [nC]) h'.1.symm
    unfold upd2Mid at hu
    obtain ⟨e, -, hu⟩ := ok_bind_inv hu
    obtain ⟨⟨⟨ok1, nn1⟩, s1⟩, h1c, hu⟩ := ok_bind_inv hu
    have q1 : Core s0 s1 ∧ s1.npend = s0.npend := (Pre.upd_curtain_k (core_cl s0) _ _ _ _ _ _ _ _ (by exact R0) _ h1c).2
    have o1 := curtain_obl (by exact ks0) h1c
    change (if ok1 = true then _ else ok (false, s1)) = _ at hu
    cases ok1 with
    | false =>
      rw [if_neg (by decide)] at hu
      exact done hu q1.1 q1.2 o1
    | true =>
      rw [if_pos rfl] at hu
      obtain ⟨⟨⟨ok2, nn2⟩, s2⟩, h2c, hu⟩ := ok_bind_inv hu
      have q2 : Core s0 s2 ∧ s2.npend = s0.npend := (Pre.upd_psi_k (core_cl s0) _ _ _ _ _ _ _ (by exact q1) _ h2c).2
      have o2 := psi_obl o1 h2c
      change (if ok2 = true then _ else ok (false, s2)) = _ at hu
      cases ok2 with
      | false =>
        rw [if_neg (by decide)] at hu
        exact done hu q2.1 q2.2 o2
      | true =>
        rw [if_pos rfl] at hu
        obtain ⟨⟨⟨ok3, nn3⟩, s3⟩, h3c, hu⟩ := ok_bind_inv hu
        have q3 : Core s0 s3 ∧ s3.npend = s0.npend := (Pre.upd_crank_k (core_cl s0) _ _ _ _ _ _ (by exact q2) _ h3c).2
        have o3 := crank_obl o2 h3c
        have p3 : PreKeep s0 s3 := by
          have p1 : PreKeep s0 s1 := curtain_keep (by exact rfl) h1c
          have p2 : PreKeep s0 s2 := (Pre.upd_psi_k (preKeep_cl s0) _ _ _ _ _ _ _ p1 _ h2c).2
          exact (Pre.upd_crank_k (preKeep_cl s0) _ _ _ _ _ _ p2 _ h3c).2
        change (if ok3 = true then _ else ok (false, s3)) = _ at hu
        cases ok3 with
        | false =>
          rw [if_neg (by decide)] at hu
          exact done hu q3.1 q3.2 o3
        | true =>
        rw [if_pos rfl] at hu
        have w3 := cs0.trans q3.1
        unfold Core at w3
        simp only [Prod.mk.injEq] at w3
        have hc3 : Opts s3.c := by rw [w3.1]; exact hc
        obtain ⟨⟨⟨ok4, nn4⟩, y4⟩, h4c, hu⟩ := ok_bind_inv hu
        have A := upd_tau_any hc3.tau h4c
        have w3f := A.frame
        have w3' := w3
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, z3, -, cd3, -, -, -, -, -, -, -, -, -, -, -, tst3⟩ := w3'
        have c3eq : s3.c = s.c := w3.1
        have I := A.inv (by
          have et : t1.val - 1 = (s.nh.val + s.nt.val).toNat - 1 := by omega
          rw [et]
          exact hts.congr z3 (by rw [tst3]))
        have cy : Core (U2rs.Tau.tauPut { s with cdef := cdef } y4) y4 := by
          have w := w3
          unfold Core U2rs.Tau.tauPut
          simp only [Prod.mk.injEq] at w ⊢
          rw [w3f]
          simp only [U2rs.Tau.tauPut]
          simp [w]
        have cdz : y4.zr4 = s.zr4 → y4.cdef = cdef := by
          intro e
          rw [I.2 (by rw [e, z3]), cd3]
        have rows4 : ∀ j : Nat, j ≠ t1.val → y4.tst.val[j]! = s.tst.val[j]! := fun j hj => by
          rw [A.rows j hj, tst3]
        have o4' := A.obl _ _ o3
        have n4 : y4.npend = s0.npend := by rw [w3f]; exact q3.2
        have p4' : PreKeep s0 y4 := by
          unfold PreKeep at p3 ⊢
          rw [w3f]; exact p3
        -- from here on the tau state stays
        have done4 : Core y4 s' → s'.npend = y4.npend → OblKeep s.nobs.val t1.val s s' →
            TestsFrame s sv fchg s' ∧ s'.collected = s.collected ∧ s'.code = s.code ∧ U2rs.Plane.PlaneKeep s s' ∧
        (∀ j : Nat, j ≠ (s.nh.val + s.nt.val).toNat → s'.tst.val[j]! = s.tst.val[j]!) ∧
        (b = true → U2rs.Tau.TstAt s' (s.nh.val + s.nt.val).toNat) := by
          intro cz nz oz
          have c := cz
          unfold Core at c
          simp only [Prod.mk.injEq] at c
          obtain ⟨cc, -, -, -, -, -, -, -, -, -, -, -, -, zz, -, zc, -, -, -, -, -, -, -, -, -, -, -, zt⟩ := c
          refine fin y4 ht1 (cy.trans cz) (fun e => by rw [zc]; exact cdz (zz ▸ e)) oz
            (fun j _ => by rw [nz, n4]; show sC.npend.val[j]! = _; rw [nC])
            (fun j hj => by rw [zt]; exact rows4 j hj) (fun _ => I.1.congr zz (by rw [zt]))
        change (if ok4 = true then _ else ok (false, y4)) = _ at hu
        cases ok4 with
        | false =>
          rw [if_neg (by decide)] at hu
          have h' := Aeneas.Std.Result.ok_injective hu
          rw [Prod.mk.injEq] at h'
          rw [h'.2] at done4 o4'
          exact done4 (by rw [← h'.2]; exact rfl) (by rw [← h'.2]) o4'
        | true =>
        rw [if_pos rfl] at hu
        unfold upd2Tail at hu
        obtain ⟨⟨⟨ok5, nn5⟩, s4⟩, h5c, hu⟩ := ok_bind_inv hu
        have q4 : Core y4 s4 ∧ s4.npend = y4.npend :=
          (Pre.upd_lib_k (core_cl y4) _ _ _ _ _ (by exact ⟨rfl, rfl⟩) _ h5c).2
        have o4 := lib_obl o4' h5c
        have p4 : PreKeep s0 s4 := (Pre.upd_lib_k (preKeep_cl s0) _ _ _ _ _ p4' _ h5c).2
        change (if ok5 = true then _ else ok (false, s4)) = _ at hu
        cases ok5 with
        | false =>
          rw [if_neg (by decide)] at hu
          have h' := Aeneas.Std.Result.ok_injective hu
          rw [Prod.mk.injEq] at h'
          rw [h'.2] at q4 o4
          exact done4 q4.1 q4.2 o4
        | true =>
        rw [if_pos rfl] at hu
        have p4c := p4
        unfold PreKeep at p4c
        simp only [Prod.mk.injEq] at p4c
        have a0 : s0.c = s.c ∧ s0.cinf = s.cinf ∧ s0.cobl = s.cobl := by
          show sC.c = s.c ∧ sC.cinf = s.cinf ∧ sC.cobl = s.cobl
          rw [eC]; exact ⟨rfl, rfl, rfl⟩
        have hc4 : Opts s4.c := by rw [p4c.1.trans a0.1]; exact hc
        have cl4 : CinfClean s4 := hcl.congr (p4c.2.1.trans a0.2.1) (p4c.2.2.1.trans a0.2.2)
        have g4 : GwReach s4.gw := by rw [p4c.2.2.2.2.2]; exact g0
        obtain ⟨z1, z2, z3'⟩ := tail_frame hc4 cl4 g4 hu
        have np : ∀ j, j ≠ t1.val → s'.npend.val[j]! = s.npend.val[j]! := fun j hj => by
          rw [z3' j hj, q4.2, n4]; show sC.npend.val[j]! = _; rw [nC]
        have c := q4.1.trans z1
        have c' := c
        unfold Core at c'
        simp only [Prod.mk.injEq] at c'
        obtain ⟨cc, -, -, -, -, -, -, -, -, -, -, -, -, zz, -, zc, -, -, -, -, -, -, -, -, -, -, -, zt⟩ := c'
        exact fin y4 ht1 (cy.trans c) (fun e => by rw [zc]; exact cdz (zz ▸ e)) (o4.tabs z2) np
          (fun j hj => by rw [zt]; exact rows4 j hj) (fun _ => I.1.congr zz (by rw [zt]))

/-! ## The recursion -/

theorem collect_gw {s s' : Srch} {t : Std.I32} (h : u2rs.search.Search.collect_word s t = ok s') :
    s'.gw = s.gw ∧ s'.code = s.code ∧ U2rs.Plane.PlaneKeep s s' ∧ s'.tst = s.tst ∧
      ∃ v, s'.collected.val = s.collected.val ++ [v] := by
  unfold u2rs.search.Search.collect_word at h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨⟨s1, v1⟩, hl, h⟩ := ok_bind_inv h
  have e : s1 = s := collect_word_loop_state _ _ _ _ hl
  obtain ⟨v2, hv2, h⟩ := ok_bind_inv h
  rw [← Aeneas.Std.Result.ok_injective h]
  rw [e] at hv2 ⊢
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, v1, push_ok_val hv2⟩

/-- what the recursion needs of a state -/
structure PreOk (s : Srch) : Prop where
  node : NodeOk s
  cfg : Opts s.c
  gw : GwReach s.gw
  /-- between walks `cinf` has no scratch bits and `cobl` is zero -/
  walkClean : CinfClean s
  tst : U2rs.Tau.TstAt s (s.nh.val + s.nt.val).toNat

/-- what an `ok` run keeps -/
structure Kept (s s' : Srch) : Prop where
  res : DfsRestore s s'
  gw : GwReach s'.gw
  rows : ∀ j : Nat, j < 58 → (j : Int) ≤ s.nh.val + s.nt.val → wiRow s'.gw j = wiRow s.gw j
  log : Log s s'
  plane : U2rs.Plane.PlaneKeep s s'
  /-- the rows of the tau state of this depth and above -/
  tst : ∀ j : Nat, (j : Int) ≤ s.nh.val + s.nt.val → s'.tst.val[j]! = s.tst.val[j]!

theorem Kept.refl {s : Srch} (h : GwReach s.gw) : Kept s s :=
  ⟨DfsRestore.refl s, h, fun _ _ _ => rfl, Log.refl s, U2rs.Plane.PlaneKeep.refl s, fun _ _ => rfl⟩

theorem Kept.pre {s s' : Srch} (h : Kept s s') (hs : PreOk s) : PreOk s' :=
  ⟨hs.node.restore h.res, by rw [h.res.c]; exact hs.cfg, h.gw, hs.walkClean.congr h.res.cinf h.res.cobl, by
    rw [h.res.nh, h.res.nt]
    exact hs.tst.congr h.res.zr4 (h.tst _ (by have := hs.node.nh0; have := hs.node.nt0; omega))⟩

theorem Kept.trans {a b c : Srch} (h1 : Kept a b) (h2 : Kept b c) : Kept a c :=
  ⟨h1.res.trans h2.res, h2.gw, fun j hj hle => (h2.rows j hj (by rw [h1.res.nh, h1.res.nt]; exact hle)).trans (h1.rows j hj hle),
    h1.log.trans ⟨h1.res.nh, h1.res.nt⟩ h2.log, h1.plane.trans h2.plane,
    fun j hle => (h2.tst j (by rw [h1.res.nh, h1.res.nt]; exact hle)).trans (h1.tst j hle)⟩

end Refine
end U2rs
