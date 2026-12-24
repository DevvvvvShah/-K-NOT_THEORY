import U2rs.Proofs.Refine.TourWGen
import U2rs.Proofs.Refine.OblKeep
import U2rs.Proofs.Refine.AotKGen
import U2rs.Proofs.Refine.LeafNode
import U2rs.Proofs.Plane.Undo

/-! # Every `ok` run of the search restores its state

`tests_frame`: the frame of `step_tests` (`Main.TestsFrame`), from any clean state of the campaign.
`treeFacts`: `step_body`, `dfs`, `dfs_from` restore the state and keep the walk rows of the nodes above. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Refine
open U2rs U2rs.Main

/-- the fields that no test may change -/
def Core (s s' : Srch) : Prop :=
  (s'.c, s'.allowed, s'.occ, s'.cinf, s'.cobl, s'.pb, s'.lb, s'.nh, s'.nt, s'.cnt, s'.fa, s'.la, s'.out, s'.zr4, s'.rayidx,
    s'.cdef, s'.replay_len, s'.replay, s'.collect_on, s'.split_depth, s'.collected, s'.code,
    s'.crs, s'.cmn, s'.cmx, s'.badl, s'.runm) =
  (s.c, s.allowed, s.occ, s.cinf, s.cobl, s.pb, s.lb, s.nh, s.nt, s.cnt, s.fa, s.la, s.out, s.zr4, s.rayidx,
    s.cdef, s.replay_len, s.replay, s.collect_on, s.split_depth, s.collected, s.code,
    s.crs, s.cmn, s.cmx, s.badl, s.runm)

theorem Core.trans {a b c : Srch} (h1 : Core a b) (h2 : Core b c) : Core a c := Eq.trans h2 h1

/-- the obligation tables are the same -/
def Tabs (s s' : Srch) : Prop := (s'.obs, s'.nobs, s'.pend) = (s.obs, s.nobs, s.pend)

theorem OblKeep.tabs {n0 t : Nat} {s0 x y : Srch} (h : OblKeep n0 t s0 x) (e : Tabs x y) : OblKeep n0 t s0 y := by
  unfold Tabs at e
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  exact ⟨by rw [e1]; exact h.obs_len, by rw [e1]; exact h.obs_old, by rw [e2]; exact h.nobs,
    by rw [e3]; exact h.pend_len, by rw [e3]; exact h.pend_old⟩

theorem core_cl (s : Srch) : Pre.Cl (fun x => Core s x ∧ x.npend = s.npend) := by
  intro a b ⟨ha, hn⟩ hb
  unfold Pre.H at hb
  unfold Core at ha ⊢
  simp only [Prod.mk.injEq] at ha hb ⊢
  simp_all

theorem aotK {s s' : Srch} {t nn : Std.Usize} {b : Bool} (h : u2rs.search.Search.aot_ok s t nn = ok (b, s')) :
    Core s s' ∧ Tabs s s' ∧ s'.npend = s.npend ∧ s'.gw = s.gw := by
  have h1 := (AotK.aot_ok_k (AotK.cl_H s) s t nn rfl (b, s') h).2
  change AotK.H s s' at h1
  unfold AotK.H at h1
  unfold Core Tabs
  simp only [Prod.mk.injEq] at h1 ⊢
  simp_all

/-- the tail of `update2` from any clean state -/
theorem tail_frame {s4 s' : Srch} {t nn4 : Std.Usize} {r1 : Std.I32} {b : Bool} (hc : Opts s4.c)
    (hcl : CinfClean s4) (hg : GwReach s4.gw) (h : upd2Tail0 s4 t nn4 r1 = ok (b, s')) :
    Core s4 s' ∧ Tabs s4 s' ∧ ∀ j, j ≠ t.val → s'.npend.val[j]! = s4.npend.val[j]! := by
  unfold upd2Tail0 at h
  obtain ⟨a1, ha1, h⟩ := ok_bind_inv h
  have np : ∀ j, j ≠ t.val → a1.val[j]! = s4.npend.val[j]! := by
    intro j hj
    rw [(arr_update_inv ha1).2, Std.Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_set_ne (fun e => hj e.symm)]
  obtain ⟨y, -, h⟩ := ok_bind_inv h
  cases y with
  | false =>
    rw [if_neg (by decide)] at h
    have h' := Aeneas.Std.Result.ok_injective h
    rw [Prod.mk.injEq] at h'
    rw [← h'.2]; exact ⟨rfl, rfl, np⟩
  | true =>
    rw [if_pos rfl, if_pos hc.aot] at h
    obtain ⟨⟨b1, s5⟩, h5, h⟩ := ok_bind_inv h
    obtain ⟨k1, k2, k3, k4⟩ := aotK h5
    have k1' : Core s4 s5 := k1
    have k2' : Tabs s4 s5 := k2
    have np5 : ∀ j, j ≠ t.val → s5.npend.val[j]! = s4.npend.val[j]! := by
      intro j hj; rw [k3]; exact np j hj
    have c5 : s5.c = s4.c ∧ s5.cinf = s4.cinf ∧ s5.cobl = s4.cobl := by
      unfold Core at k1'; simp only [Prod.mk.injEq] at k1'; exact ⟨k1'.1, k1'.2.2.2.1, k1'.2.2.2.2.1⟩
    have hc5 : Opts s5.c := by rw [c5.1]; exact hc
    have cl5 : CinfClean s5 := hcl.congr c5.2.1 c5.2.2
    have g5 : GwReach s5.gw := by rw [k4]; exact hg
    change (if b1 = true then _ else ok (false, s5)) = _ at h
    cases b1 with
    | false =>
      rw [if_neg (by decide)] at h
      have h' := Aeneas.Std.Result.ok_injective h
      rw [Prod.mk.injEq] at h'
      rw [← h'.2]; exact ⟨k1', k2', np5⟩
    | true =>
      rw [if_pos rfl] at h
      obtain ⟨⟨x, back⟩, -, h⟩ := ok_bind_inv h
      have c5' : s5.c = s4.c := c5.1
      -- the walk, on a state with the fields of `s5`
      have walk : ∀ sT : Srch, Core s4 sT → Tabs s4 sT → (∀ j, j ≠ t.val → sT.npend.val[j]! = s4.npend.val[j]!) →
          sT.cinf = s4.cinf → sT.cobl = s4.cobl → sT.c = s4.c → GwReach sT.gw →
          (if sT.c.walk = true then (if r1 >= sT.c.walk_lo then (if r1 <= sT.c.walk_hi then (do
              let (b3, s8) ← u2rs.gw3.Search.gwalk3 sT r1 t nn4
              if b3 then ok (false, s8) else ok (true, s8)) else ok (true, sT)) else ok (true, sT))
            else ok (true, sT)) = ok (b, s') →
          Core s4 s' ∧ Tabs s4 s' ∧ ∀ j, j ≠ t.val → s'.npend.val[j]! = s4.npend.val[j]! := by
        intro sT k1 k2 kn kci kco kc kg h
        rw [if_pos (by rw [kc]; exact hc.walk)] at h
        by_cases hlo : r1 ≥ sT.c.walk_lo
        · rw [if_pos hlo] at h
          by_cases hhi : r1 ≤ sT.c.walk_hi
          · rw [if_pos hhi] at h
            obtain ⟨⟨b2, s6⟩, hw, h⟩ := ok_bind_inv h
            have e : s6 = s' := by
              change (if b2 = true then ok (false, s6) else ok (true, s6)) = _ at h
              split at h <;> (have h' := Aeneas.Std.Result.ok_injective h; rw [Prod.mk.injEq] at h'; exact h'.2)
            rw [e] at hw
            have hf := gwalk3_frame kg (hcl.congr kci kco) hw
            rw [hf]; exact ⟨k1, k2, kn⟩
          · rw [if_neg hhi] at h
            have h' := Aeneas.Std.Result.ok_injective h
            rw [Prod.mk.injEq] at h'
            rw [← h'.2]; exact ⟨k1, k2, kn⟩
        · rw [if_neg hlo] at h
          have h' := Aeneas.Std.Result.ok_injective h
          rw [Prod.mk.injEq] at h'
          rw [← h'.2]; exact ⟨k1, k2, kn⟩
      -- the states before the walk
      have direct := walk { s5 with nwit := back 0#usize } k1' k2' np5 c5.2.1 c5.2.2 c5' g5
      change (if s5.c.tour = true then _ else _) = _ at h
      by_cases ht : s5.c.tour = true
      · rw [if_pos ht] at h
        by_cases h2 : nn4 >= 2#usize
        · rw [if_pos h2] at h
          obtain ⟨⟨b2, s7⟩, hto, h⟩ := ok_bind_inv h
          have hH := (U2rs.TourW.tour_ok_k (U2rs.TourW.cl_H { s5 with nwit := back 0#usize }) _ _ _ _ _ _
            (U2rs.TourW.H.refl _) _ hto).2
          have e7 : s7 = { s5 with nwit := s7.nwit, ws := s7.ws, scr := s7.scr, tour_giveup := s7.tour_giveup } := by
            change U2rs.TourW.H _ s7 at hH
            unfold U2rs.TourW.H at hH
            simp only [Prod.mk.injEq] at hH
            clear walk direct
            cases s5; cases s7; dsimp only at hH ⊢
            simp only [u2rs.search.Search.mk.injEq]
            simp only [hH, and_self, true_and]
          cases b2 with
          | false =>
            change ok (false, s7) = _ at h
            have h' := Aeneas.Std.Result.ok_injective h
            rw [Prod.mk.injEq] at h'
            rw [← h'.2, e7]; exact ⟨k1', k2', np5⟩
          | true =>
            change (if true = true then _ else _) = _ at h
            rw [if_pos rfl] at h
            refine walk s7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
            all_goals rw [e7]
            exacts [k1', k2', np5, c5.2.1, c5.2.2, c5', g5]
        · rw [if_neg h2] at h
          exact direct h
      · rw [if_neg ht] at h
        exact direct h

/-- the filter loop of `update2` writes row `t` only -/
theorem pre_pend {s : Srch} {nx : Std.I32} {t : Std.Usize} {a v nn} (h : upd2Pre s nx = ok (t, a, v, nn)) :
    At s.pend v t.val := by
  unfold upd2Pre at h
  obtain ⟨i, -, h⟩ := ok_bind_inv h
  obtain ⟨t', -, h⟩ := ok_bind_inv h
  obtain ⟨a', -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨⟨v', nn'⟩, hl, h⟩ := ok_bind_inv h
  have h' := Aeneas.Std.Result.ok_injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨e1, -, e3, -⟩ := h'
  rw [← e1, ← e3]
  unfold u2rs.search.Search.update2_loop at hl
  refine loop_ok_inv _ (fun x => At s.pend x.1 t'.val) (fun r => At s.pend r.1 t'.val) ?_ _ (v', nn') (At.refl _ _) hl
  clear hl h e1 e3
  rintro ⟨v1, n1, a1⟩ cf hv hb
  dsimp only at hv hb
  unfold u2rs.search.Search.update2_loop.body at hb
  split at hb
  · obtain ⟨_, -, hb⟩ := ok_bind_inv hb
    obtain ⟨_, -, hb⟩ := ok_bind_inv hb
    obtain ⟨_, -, hb⟩ := ok_bind_inv hb
    obtain ⟨_, -, hb⟩ := ok_bind_inv hb
    obtain ⟨sat, -, hb⟩ := ok_bind_inv hb
    split at hb
    · obtain ⟨_, -, hb⟩ := ok_bind_inv hb
      rw [← Aeneas.Std.Result.ok_injective hb]; exact hv
    · obtain ⟨⟨a51, f⟩, m, hb⟩ := ok_bind_inv hb
      obtain ⟨a52, -, hb⟩ := ok_bind_inv hb
      obtain ⟨_, -, hb⟩ := ok_bind_inv hb
      obtain ⟨_, -, hb⟩ := ok_bind_inv hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      show At s.pend (f a52) t'.val
      rw [show ∀ z, f z = _ from mut_eq m]; exact hv.set
  · rw [← Aeneas.Std.Result.ok_injective hb]; exact hv

/-- **the frame of `step_tests`** (`Main.TestsFrame`), from any clean state of the campaign -/
theorem tests_frame {s : Srch} {side d t r nx : Std.I32} {sv : u2rs.search.StepSave}
    {b fchg : Bool} {s' : Srch} (hc : Opts s.c) (hcl : CinfClean s) (hg : GwReach s.gw)
    (h0 : 0 ≤ s.nh.val) (h1 : 0 ≤ s.nt.val) (hn : sv.nobs = s.nobs) (hz : sv.svcd = s.cdef)
    (h : u2rs.search.Search.step_tests s side d t r nx sv = ok ((b, fchg), s')) :
    TestsFrame s sv fchg s' ∧ s'.collected = s.collected ∧ s'.code = s.code ∧ U2rs.Plane.PlaneKeep s s' := by
  obtain ⟨nlo, nhi, cdef, q, o, l, u, x, sC, eC, hcd, hcase⟩ := tests_any hc h
  have cC : Core { s with cdef := cdef } sC := by rw [eC]; rfl
  have tC : Tabs s sC := by rw [eC]; rfl
  have nC : sC.npend = s.npend := by rw [eC]
  have gC : GwReach sC.gw := by rw [eC]; exact GwReach.cand q o l u hg
  -- it is enough to know the kept fields, the obligations and the counters
  have fin : ∀ {T : Nat}, (T : Int) = s.nh.val + s.nt.val → Core { s with cdef := cdef } s' →
      OblKeep s.nobs.val T s s' → (∀ j, j ≠ T → s'.npend.val[j]! = s.npend.val[j]!) →
      TestsFrame s sv fchg s' ∧ s'.collected = s.collected ∧ s'.code = s.code ∧ U2rs.Plane.PlaneKeep s s' := by
    intro T hT a k n
    unfold Core at a
    simp only [Prod.mk.injEq] at a
    obtain ⟨a1, a2, a3, a4, acb, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21,
      b1, b2, b3, b4, b5⟩ := a
    refine ⟨?_, a20, a21, ⟨b1, b2, b3, b4, b5⟩⟩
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
      cdef := fun h _ => by rw [a15, hz]; exact hcd h }
  have k0 : OblKeep s.nobs.val (s.nh.val + s.nt.val).toNat s s :=
    ⟨rfl, fun _ _ => rfl, le_refl _, rfl, fun _ _ => rfl⟩
  have hT0 : (((s.nh.val + s.nt.val).toNat : Nat) : Int) = s.nh.val + s.nt.val := by omega
  rcases hcase with ⟨-, rfl⟩ | ⟨r1, hu⟩
  · exact fin hT0 cC (k0.tabs tC) (fun j _ => by rw [nC])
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
    have done : ∀ {y : Srch}, y = s' → Core s0 y → y.npend = s0.npend → OblKeep s.nobs.val t1.val s y →
        TestsFrame s sv fchg s' ∧ s'.collected = s.collected ∧ s'.code = s.code ∧ U2rs.Plane.PlaneKeep s s' := by
      intro y hy a b c
      rw [← hy]; rw [← hy] at fin
      exact fin ht1 (cs0.trans a) c (fun j _ => by rw [b]; show sC.npend.val[j]! = _; rw [nC])
    unfold upd2Mid at hu
    obtain ⟨e, -, hu⟩ := ok_bind_inv hu
    obtain ⟨⟨⟨ok1, nn1⟩, s1⟩, h1c, hu⟩ := ok_bind_inv hu
    have q1 : Core s0 s1 ∧ s1.npend = s0.npend := (Pre.upd_curtain_k (core_cl s0) _ _ _ _ _ _ _ _ (by exact R0) _ h1c).2
    have o1 := curtain_obl (by exact ks0) h1c
    change (if ok1 = true then _ else ok (false, s1)) = _ at hu
    cases ok1 with
    | false =>
      rw [if_neg (by decide)] at hu
      have h' := Aeneas.Std.Result.ok_injective hu
      rw [Prod.mk.injEq] at h'
      exact done h'.2 q1.1 q1.2 o1
    | true =>
      rw [if_pos rfl] at hu
      obtain ⟨⟨⟨ok2, nn2⟩, s2⟩, h2c, hu⟩ := ok_bind_inv hu
      have q2 : Core s0 s2 ∧ s2.npend = s0.npend := (Pre.upd_psi_k (core_cl s0) _ _ _ _ _ _ _ (by exact q1) _ h2c).2
      have o2 := psi_obl o1 h2c
      change (if ok2 = true then _ else ok (false, s2)) = _ at hu
      cases ok2 with
      | false =>
        rw [if_neg (by decide)] at hu
        have h' := Aeneas.Std.Result.ok_injective hu
        rw [Prod.mk.injEq] at h'
        exact done h'.2 q2.1 q2.2 o2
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
          have h' := Aeneas.Std.Result.ok_injective hu
          rw [Prod.mk.injEq] at h'
          exact done h'.2 q3.1 q3.2 o3
        | true =>
        rw [if_pos rfl] at hu
        have w3 := cs0.trans q3.1
        unfold Core at w3
        simp only [Prod.mk.injEq] at w3
        have hc3 : Opts s3.c := by rw [w3.1]; exact hc
        obtain ⟨y4, h4c, hu⟩ := ok_bind_inv hu
        have e4 := ok_post (upd_tau_off s3 t1 r1 nn3 (by rw [hc3.tau]; rfl)) h4c
        subst e4
        change (if true = true then _ else ok (false, s3)) = ok (b, s') at hu
        rw [if_pos rfl] at hu
        unfold upd2Tail at hu
        obtain ⟨⟨⟨ok5, nn5⟩, s4⟩, h5c, hu⟩ := ok_bind_inv hu
        have q4 : Core s0 s4 ∧ s4.npend = s0.npend := (Pre.upd_lib_k (core_cl s0) _ _ _ _ _ (by exact q3) _ h5c).2
        have o4 := lib_obl o3 h5c
        have p4 : PreKeep s0 s4 := (Pre.upd_lib_k (preKeep_cl s0) _ _ _ _ _ p3 _ h5c).2
        change (if ok5 = true then _ else ok (false, s4)) = _ at hu
        cases ok5 with
        | false =>
          rw [if_neg (by decide)] at hu
          have h' := Aeneas.Std.Result.ok_injective hu
          rw [Prod.mk.injEq] at h'
          exact done h'.2 q4.1 q4.2 o4
        | true =>
        rw [if_pos rfl] at hu
        have w4 := cs0.trans q4.1
        unfold Core at w4
        simp only [Prod.mk.injEq] at w4
        have hc4 : Opts s4.c := by rw [w4.1]; exact hc
        have cl4 : CinfClean s4 := hcl.congr w4.2.2.2.1 w4.2.2.2.2.1
        have g4 : GwReach s4.gw := by
          have p4' := p4
          unfold PreKeep at p4'
          simp only [Prod.mk.injEq] at p4'
          rw [p4'.2.2.2.2.2]; exact g0
        obtain ⟨z1, z2, z3⟩ := tail_frame hc4 cl4 g4 hu
        refine fin ht1 ((cs0.trans q4.1).trans z1) (o4.tabs z2) (fun j hj => ?_)
        rw [z3 j hj, q4.2]; show sC.npend.val[j]! = _; rw [nC]

/-! ## The recursion -/

theorem collect_gw {s s' : Srch} {t : Std.I32} (h : u2rs.search.Search.collect_word s t = ok s') :
    s'.gw = s.gw ∧ s'.code = s.code ∧ U2rs.Plane.PlaneKeep s s' ∧
      ∃ v, s'.collected.val = s.collected.val ++ [v] := by
  unfold u2rs.search.Search.collect_word at h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨⟨s1, v1⟩, hl, h⟩ := ok_bind_inv h
  have e : s1 = s := collect_word_loop_state _ _ _ _ hl
  obtain ⟨v2, hv2, h⟩ := ok_bind_inv h
  rw [← Aeneas.Std.Result.ok_injective h]
  rw [e] at hv2 ⊢
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, v1, push_ok_val hv2⟩

/-- what the recursion needs of a state -/
structure PreOk (s : Srch) : Prop where
  node : NodeOk s
  cfg : Opts s.c
  gw : GwReach s.gw
  /-- between walks `cinf` has no scratch bits and `cobl` is zero -/
  walkClean : CinfClean s

/-- what an `ok` run keeps -/
structure Kept (s s' : Srch) : Prop where
  res : DfsRestore s s'
  gw : GwReach s'.gw
  rows : ∀ j : Nat, j < 58 → (j : Int) ≤ s.nh.val + s.nt.val → wiRow s'.gw j = wiRow s.gw j
  log : Log s s'
  plane : U2rs.Plane.PlaneKeep s s'

theorem Kept.refl {s : Srch} (h : PreOk s) : Kept s s := ⟨DfsRestore.refl s, h.gw, fun _ _ _ => rfl, Log.refl s, U2rs.Plane.PlaneKeep.refl s⟩

theorem Kept.pre {s s' : Srch} (h : Kept s s') (hs : PreOk s) : PreOk s' :=
  ⟨hs.node.restore h.res, by rw [h.res.c]; exact hs.cfg, h.gw, hs.walkClean.congr h.res.cinf h.res.cobl⟩

theorem Kept.trans {a b c : Srch} (h1 : Kept a b) (h2 : Kept b c) : Kept a c :=
  ⟨h1.res.trans h2.res, h2.gw, fun j hj hle => (h2.rows j hj (by rw [h1.res.nh, h1.res.nt]; exact hle)).trans (h1.rows j hj hle),
    h1.log.trans ⟨h1.res.nh, h1.res.nt⟩ h2.log, h1.plane.trans h2.plane⟩

set_option maxHeartbeats 2000000 in
/-- every `ok` run of `step_body`, `dfs`, `dfs_from` keeps the state (the campaign form of `Main.dfs_restore_sound`,
without assumptions) -/
theorem kept_sound :
    (∀ s side d t r s', (side = 0#i32 ∨ side = 1#i32) → t.val = s.nh.val + s.nt.val → PreOk s →
      u2rs.search.Search.step_body s side d t r = ok s' → Kept s s') ∧
    (∀ s s', PreOk s → u2rs.search.Search.dfs s = ok s' → Kept s s') ∧
    (∀ s side t r d s', (side = 0#i32 ∨ side = 1#i32) → t.val = s.nh.val + s.nt.val → PreOk s →
      u2rs.search.Search.dfs_from s side t r d = ok s' → Kept s s') := by
  let M1 (f1 : Srch → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result Srch) : Prop :=
    ∀ s side d t r s', (side = 0#i32 ∨ side = 1#i32) → t.val = s.nh.val + s.nt.val → PreOk s → f1 s side d t r = ok s' → Kept s s'
  let M2 (f2 : Srch → Result Srch) : Prop :=
    ∀ s s', PreOk s → f2 s = ok s' → Kept s s'
  let M3 (f3 : Srch → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result Srch) : Prop :=
    ∀ s side t r d s', (side = 0#i32 ∨ side = 1#i32) → t.val = s.nh.val + s.nt.val → PreOk s → f3 s side t r d = ok s' → Kept s s'
  have hadm1 : Lean.Order.admissible M1 := by
    have h : Lean.Order.admissible (fun f1 : Srch → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result Srch =>
        ∀ s side d t r y, f1 s side d t r = ok y → (side = 0#i32 ∨ side = 1#i32) → t.val = s.nh.val + s.nt.val → PreOk s → Kept s y) :=
      Lean.Order.admissible_pi_apply _ fun s => Lean.Order.admissible_pi_apply _ fun side =>
      Lean.Order.admissible_pi_apply _ fun d => Lean.Order.admissible_pi_apply _ fun t =>
      Lean.Order.admissible_pi_apply _ fun r =>
        admissible_result_ok (fun s' => (side = 0#i32 ∨ side = 1#i32) → (t : Std.I32).val = s.nh.val + s.nt.val → PreOk s → Kept s s')
    intro c hc hP s side d t r y hside ht hN hok
    exact h c hc (fun f hf s side d t r y hok hside ht hN => hP f hf s side d t r y hside ht hN hok) s side d t r y hok hside ht hN
  have hadm2 : Lean.Order.admissible M2 := by
    have h : Lean.Order.admissible (fun f2 : Srch → Result Srch =>
        ∀ s y, f2 s = ok y → PreOk s → Kept s y) :=
      Lean.Order.admissible_pi_apply _ fun s => admissible_result_ok (fun s' => PreOk s → Kept s s')
    intro c hc hP s y hN hok
    exact h c hc (fun f hf s y hok hN => hP f hf s y hN hok) s y hok hN
  have hadm3 : Lean.Order.admissible M3 := by
    have h : Lean.Order.admissible (fun f3 : Srch → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result Srch =>
        ∀ s side t r d y, f3 s side t r d = ok y → (side = 0#i32 ∨ side = 1#i32) → t.val = s.nh.val + s.nt.val → PreOk s → Kept s y) :=
      Lean.Order.admissible_pi_apply _ fun s => Lean.Order.admissible_pi_apply _ fun side =>
      Lean.Order.admissible_pi_apply _ fun t => Lean.Order.admissible_pi_apply _ fun r =>
      Lean.Order.admissible_pi_apply _ fun d =>
        admissible_result_ok (fun s' => (side = 0#i32 ∨ side = 1#i32) → (t : Std.I32).val = s.nh.val + s.nt.val → PreOk s → Kept s s')
    intro c hc hP s side t r d y hside ht hN hok
    exact h c hc (fun f hf s side t r d y hok hside ht hN => hP f hf s side t r d y hside ht hN hok) s side t r d y hok hside ht hN
  refine u2rs.search.Search.step_body.mutual_fixpoint_induct M1 M2 M3 hadm1 hadm2 hadm3 ?_ ?_ ?_
  · intro f2 ihDfs s side d t r s' hside htn hP hok
    have hN := hP.node
    obtain ⟨b, hprune, hok⟩ := bind_eq_ok hok
    by_cases hb : b = true
    · rw [hb] at hprune
      rw [if_pos hb] at hok
      obtain ⟨from_p, hfrom, hok⟩ := bind_eq_ok hok
      obtain ⟨i0, hi0, hok⟩ := bind_eq_ok hok
      obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
      obtain ⟨nx, hnx, hok⟩ := bind_eq_ok hok
      obtain ⟨i2, _, hok⟩ := bind_eq_ok hok
      obtain ⟨au, _, hok⟩ := bind_eq_ok hok
      obtain ⟨⟨pv, s0⟩, hpin, hok⟩ := bind_eq_ok hok
      obtain ⟨hPO, hcut, hout⟩ := U2rs.Plane.prime_in_inv hpin
      obtain ⟨hnxlt, hfree, hallow⟩ := prune_free s side d t r from_p i1 nx i0 hprune hfrom hi0 hi1 hnx hN.occ_len
      change (if pv.ok = true then _ else ok s0) = ok s' at hok
      by_cases hpv : pv.ok = true
      swap
      · rw [if_neg hpv, hcut (by simpa using hpv)] at hok
        rw [← Aeneas.Std.Result.ok_injective hok]; exact Kept.refl hP
      rw [if_pos hpv] at hok
      replace hout := hout hpv
      obtain ⟨st_n, _, hok⟩ := bind_eq_ok hok
      -- after `step_prime_in` only the plane fields differ
      unfold U2rs.Plane.PlaneOnly at hPO
      generalize s0.crs = a1 at hPO
      generalize s0.cmn = a2 at hPO
      generalize s0.cmx = a3 at hPO
      generalize s0.cdef = a4 at hPO
      generalize s0.badl = a5 at hPO
      generalize s0.runm = a6 at hPO
      subst hPO
      obtain ⟨⟨sv, s2⟩, hpush, hok⟩ := bind_eq_ok hok
      obtain ⟨⟨⟨ok1, fchg⟩, s3⟩, htests, hok⟩ := bind_eq_ok hok
      obtain ⟨s4, hrec, hok⟩ := bind_eq_ok hok
      obtain ⟨s5, hpop, hok⟩ := bind_eq_ok hok
      let s1 : Srch := { s with crs := a1, cmn := a2, cmx := a3, cdef := a4, badl := a5, runm := a6, st := st_n }
      have hN1 : NodeOk s1 := hN.congr rfl rfl rfl rfl rfl rfl
      have hfree1 : s1.occ.val[nx.val.toNat]! = 0#u8 := hfree
      have hcin1 : (s1.cinf.val[nx.val.toNat]!).val < 128 := hN.clear _ hnxlt hfree hallow
      have P := push_inv s1 side d t nx au hN1.occ_len hN1.cinf_len hpush
      obtain ⟨kc, ka, -, kn, -, -, kg, -, -, -, -, -, -, -, -, kcl⟩ := push_keeps P.frame
      have kcode := (push_extra s1 side d t nx au hpush).code
      have ksv := P.save
      have kcd : s2.cdef = s1.cdef := by have := P.frame; unfold PushFrame at this; rw [show s2 = _ from this]
      have hc2 : Opts s2.c := by rw [show s2.c = s.c from kc]; exact hP.cfg
      have hg2 : GwReach s2.gw := by rw [show s2.gw = s.gw from kg]; exact hP.gw
      have key : s2.occ.val = s1.occ.val.set nx.val.toNat 1#u8 ∧
          s2.cinf.val = s1.cinf.val.set nx.val.toNat (s1.cinf.val[nx.val.toNat]! ||| 128#u8) ∧
          0 ≤ s2.nh.val ∧ 0 ≤ s2.nt.val ∧ s2.nh.val + s2.nt.val = s.nh.val + s.nt.val + 1 := by
        have h0 := hN1.nh0; have h1 := hN1.nt0
        rcases hside with hs | hs
        · have A := (P.head hs).1
          obtain ⟨a1, a2, a3, a4, -⟩ := A
          dsimp only at a1 a2 a3 a4 h0 h1
          refine ⟨a1, a2, by omega, by rw [a4]; exact h1, ?_⟩
          rw [a3, a4]; show s.nh.val + 1 + s.nt.val = _; ring
        · have A := (P.tail (by rw [hs]; decide)).1
          obtain ⟨a1, a2, a3, a4, -⟩ := A
          dsimp only at a1 a2 a3 a4 h0 h1
          refine ⟨a1, a2, by rw [a4]; exact h0, by omega, ?_⟩
          rw [a3, a4]; show s.nh.val + (s.nt.val + 1) = _; ring
      obtain ⟨ko, kci, kh, kt, ksum⟩ := key
      have hcl2 : CinfClean s2 := clean_push (s := s1) (hP.walkClean.congr rfl rfl) hnxlt kci
        (by rw [show s2 = _ from P.frame])
      obtain ⟨hT, tco, tcd, tpl⟩ := tests_frame hc2 hcl2 hg2 kh kt (ksv.1.trans kn.symm) (ksv.2.2.2.1.trans kcd.symm) htests
      obtain ⟨hg3, hr3⟩ := tests_gw hc2 hcl2 hg2 kh kt htests
      have hN3 : NodeOk s3 := by
        refine ⟨by rw [hT.occ, ko, List.length_set]; exact hN.occ_len,
          by rw [hT.cinf]; exact hcl2.len,
          by rw [hT.allowed, ka]; exact hN.allowed_len, ?_, by rw [hT.cinf]; exact hcl2.bytes,
          by rw [hT.nh]; exact kh, by rw [hT.nt]; exact kt, by rw [hT.c, kc]; exact hN.scope⟩
        intro p hp h0 ha
        rw [hT.occ, ko] at h0
        rw [hT.allowed, ka] at ha
        rw [hT.cinf, kci]
        by_cases hpn : p = nx.val.toNat
        · subst hpn
          rw [gsetv _ _ _ _ (by rw [hN1.occ_len]; exact hp), if_pos rfl] at h0
          exact absurd h0 (by decide)
        · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (fun e => hpn e.symm),
            ← List.getElem!_eq_getElem?_getD] at h0 ⊢
          exact hN.clear p hp h0 ha
      have hP3 : PreOk s3 := ⟨hN3, by rw [hT.c]; exact hc2, hg3, hcl2.congr hT.cinf hT.cobl⟩
      have hF34 : Kept s3 s4 := by
        change (if ok1 = true then _ else ok s3) = ok s4 at hrec
        split at hrec
        · obtain ⟨i3, _, hrec⟩ := bind_eq_ok hrec
          split at hrec
          · split at hrec
            · have e := collect_gw hrec
              obtain ⟨e1, e2, ep, v, e3⟩ := e
              exact ⟨collect_restore s3 t s4 hrec, by rw [e1]; exact hg3, fun j _ _ => by rw [e1],
                ⟨by rw [e3]; exact List.prefix_append _ _, fun i _ => by rw [e2]⟩, ep⟩
            · exact ihDfs s3 s4 hP3 hrec
          · exact ihDfs s3 s4 hP3 hrec
        · rw [← Aeneas.Std.Result.ok_injective hrec]; exact Kept.refl hP3
      have hR15 := push_pop_restore s1 side d t nx au sv s2 fchg s3 s4 s5 hside hN1 hfree1 hcin1 hpush hT hF34.res hpop
      have h5c : s5.c = s.c := hR15.c
      -- the plane fields of `s5` are those after `step_prime_in`, so `step_prime_out` puts back those of `s`
      have pk15 : U2rs.Plane.PlaneKeep s1 s5 := by
        have k12 : U2rs.Plane.PlaneKeep s1 s2 := by
          have := P.frame; unfold PushFrame at this; rw [show s2 = _ from this]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        have k45 : U2rs.Plane.PlaneKeep s4 s5 := by
          have := (pop_inv s4 side au nx sv fchg (by rw [hF34.res.occ]; exact hN3.occ_len)
            (by rw [hF34.res.cinf]; exact hN3.cinf_len) hpop).2
          unfold PopFrame at this
          rw [show s5 = _ from this]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact ((k12.trans tpl).trans hF34.plane).trans k45
      have e5 : s' = U2rs.Plane.putPlane s s5 :=
        hout s5 s' h5c ⟨⟨pk15.crs, pk15.cmn, pk15.cmx, hR15.cdef⟩, pk15.badl, pk15.runm⟩ hok
      have g5 : s5.gw = s4.gw ∧ s5.collected = s4.collected ∧ s5.code = s4.code := by
        have := (pop_inv s4 side au nx sv fchg (by rw [hF34.res.occ]; exact hN3.occ_len)
          (by rw [hF34.res.cinf]; exact hN3.cinf_len) hpop).2
        unfold PopFrame at this
        rw [show s5 = _ from this]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨g5, g6, g7⟩ := g5
      have hst : DfsRestore { s with crs := a1, cmn := a2, cmx := a3, cdef := a4, badl := a5, runm := a6 } s1 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
         fun _ _ _ => rfl, fun _ h => h⟩
      rw [e5]
      have logs : Log s s5 := by
        refine ⟨?_, fun i hi => ?_⟩
        · rw [g6, show s.collected = s3.collected by rw [tco, kcl]]; exact hF34.log.collected
        · have ev : (IScalar.hcast UScalarTy.Usize t).val = t.val.toNat := by
            have hs : lift (IScalar.hcast UScalarTy.Usize t) ⦃ r => r.val = t.val.toNat ⦄ := by
              have h0 := hN.nh0; have h1 := hN.nt0
              step*; omega
            rw [lift] at hs; simpa [WP.spec_ok] using hs
          rw [g7, hF34.log.code i (by rw [hT.nh, hT.nt, ksum]; omega), tcd, kcode, Std.Array.set_val_eq,
            List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by rw [ev]; omega)]
      refine ⟨U2rs.Plane.restore_put (s1 := { s with crs := a1, cmn := a2, cmx := a3, cdef := a4, badl := a5, runm := a6 })
          rfl (hst.trans hR15), ?_, fun j hj hle => ?_, ⟨logs.collected, logs.code⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      · show GwReach s5.gw
        rw [g5]; exact hF34.gw
      · show wiRow s5.gw j = wiRow s.gw j
        rw [g5, hF34.rows j hj (by rw [hT.nh, hT.nt, ksum]; omega), hr3 j hj (by rw [ksum]; omega), kg]
    · rw [if_neg hb] at hok
      rw [← Aeneas.Std.Result.ok_injective hok]; exact Kept.refl hP
  · -- Step 2: `dfs`
    intro f3 ihFrom s s' hN hok
    obtain ⟨t, ht, hok⟩ := bind_eq_ok hok
    have htn := iadd_inv ht
    obtain ⟨r, _, hok⟩ := bind_eq_ok hok
    by_cases hr1 : r = 1#i32
    · simp only [hr1, ite_true] at hok
      obtain ⟨res, e, pk⟩ := U2rs.Plane.closing_keeps hok
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      exact ⟨res, by rw [e1]; exact hN.gw, fun j _ _ => by rw [e1], ⟨by rw [e2], fun i _ => by rw [e3]⟩, pk⟩
    · simp only [hr1, ite_false] at hok
      obtain ⟨side, hside, hok⟩ := bind_eq_ok hok
      have hside01 : side = 0#i32 ∨ side = 1#i32 := by
        split at hside
        · simp only [lift, bind_ok] at hside
          split at hside <;> (simp only [ok.injEq] at hside; subst hside; simp)
        · simp only [ok.injEq] at hside; subst hside; left; rfl
      by_cases had : s.c.adapt = 1#i32
      · simp only [had, ite_true] at hok
        by_cases halt : t >= s.c.alt
        · simp only [halt, ite_true] at hok
          by_cases ht2 : t >= 2#i32
          · simp only [ht2, ite_true] at hok
            obtain ⟨c0, _, hok⟩ := bind_eq_ok hok
            obtain ⟨c1, _, hok⟩ := bind_eq_ok hok
            by_cases hc0 : c0 = 0#i32
            · simp only [hc0, ite_true, ok.injEq] at hok; subst hok; exact Kept.refl hN
            · simp only [hc0, ite_false] at hok
              by_cases hc1 : c1 = 0#i32
              · simp only [hc1, ite_true, ok.injEq] at hok; subst hok; exact Kept.refl hN
              · simp only [hc1, ite_false] at hok
                obtain ⟨side1, hside1, hok⟩ := bind_eq_ok hok
                have hside1_01 : side1 = 0#i32 ∨ side1 = 1#i32 := by
                  split at hside1 <;> (simp only [ok.injEq] at hside1; subst hside1; simp)
                exact ihFrom s side1 t r 0#i32 s' hside1_01 htn hN hok
          · simp only [ht2, ite_false] at hok; exact ihFrom s side t r 0#i32 s' hside01 htn hN hok
        · simp only [halt, ite_false] at hok; exact ihFrom s side t r 0#i32 s' hside01 htn hN hok
      · simp only [had, ite_false] at hok; exact ihFrom s side t r 0#i32 s' hside01 htn hN hok
  · intro f1 f3 ihBody ihFrom s side t r d s' hside htn hP hok
    beta_reduce at hok
    by_cases hd6 : d < 6#i32
    · rw [if_pos hd6] at hok
      obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
      obtain ⟨d1, _, hok⟩ := bind_eq_ok hok
      have hF1 : Kept s s1 := by
        by_cases hrep : t < s.replay_len
        · rw [if_pos hrep] at hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · rw [← Aeneas.Std.Result.ok_injective hs1]; exact Kept.refl hP
          · exact ihBody s side d t r s1 hside htn hP hs1
        · rw [if_neg hrep] at hs1
          exact ihBody s side d t r s1 hside htn hP hs1
      exact hF1.trans (ihFrom s1 side t r d1 s' hside (by rw [hF1.res.nh, hF1.res.nt]; exact htn) (hF1.pre hP) hok)
    · rw [if_neg hd6] at hok
      rw [← Aeneas.Std.Result.ok_injective hok]; exact Kept.refl hP

/-- **the frame of the recursion, proved** -/
theorem treeFacts : TreeFacts where
  body := fun s side d t r s' h1 ht h2 h3 h4 hc h => by
    have := kept_sound.1 s side d t r s' h1 ht ⟨h2, h3, h4, hc⟩ h; exact ⟨this.res, this.log⟩
  from_ := fun s side t r d s' h1 ht h2 h3 h4 hc h => by
    have := kept_sound.2.2 s side t r d s' h1 ht ⟨h2, h3, h4, hc⟩ h; exact ⟨this.res, this.log⟩
  dfs := fun s s' h2 h3 h4 hc h => (kept_sound.2.1 s s' ⟨h2, h3, h4, hc⟩ h).res
  plane := fun s side d t r s' h1 ht h2 h3 h4 hc h => (kept_sound.1 s side d t r s' h1 ht ⟨h2, h3, h4, hc⟩ h).plane
  gw := fun s side d t r s' h1 ht h2 h3 h4 hc h => by
    have := kept_sound.1 s side d t r s' h1 ht ⟨h2, h3, h4, hc⟩ h; exact ⟨this.gw, this.rows⟩

end U2rs.Refine
