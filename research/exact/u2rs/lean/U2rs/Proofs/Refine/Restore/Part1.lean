import U2rs.Proofs.Refine.TourWGen
import U2rs.Proofs.Refine.OblKeep
import U2rs.Proofs.Refine.AotKGen
import U2rs.Proofs.Refine.LeafNode
import U2rs.Proofs.Tau.Frame
import U2rs.Proofs.Plane.Undo

/-! Part 1 of 3 of `U2rs.Proofs.Refine.Restore` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
namespace U2rs
namespace Refine
open U2rs U2rs.Main

/-- the fields that no test may change -/
def Core (s s' : Srch) : Prop :=
  (s'.c, s'.allowed, s'.occ, s'.cinf, s'.cobl, s'.pb, s'.lb, s'.nh, s'.nt, s'.cnt, s'.fa, s'.la, s'.out, s'.zr4, s'.rayidx,
    s'.cdef, s'.replay_len, s'.replay, s'.collect_on, s'.split_depth, s'.collected, s'.code,
    s'.crs, s'.cmn, s'.cmx, s'.badl, s'.runm, s'.tst) =
  (s.c, s.allowed, s.occ, s.cinf, s.cobl, s.pb, s.lb, s.nh, s.nt, s.cnt, s.fa, s.la, s.out, s.zr4, s.rayidx,
    s.cdef, s.replay_len, s.replay, s.collect_on, s.split_depth, s.collected, s.code,
    s.crs, s.cmn, s.cmx, s.badl, s.runm, s.tst)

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

/-- what one run of `upd_tau` does with `-tau 1`: `tauPut` and the obligation tables only, rows other than `t` of
the tau state are kept, and `cdef` changes only if `zr4` does -/
structure TauAny (s : Srch) (t : Std.Usize) (s' : Srch) : Prop where
  frame : s' = { U2rs.Tau.tauPut s s' with obs := s'.obs, pend := s'.pend, nobs := s'.nobs }
  rows : ∀ j : Nat, j ≠ t.val → s'.tst.val[j]! = s.tst.val[j]!
  obl : ∀ (n0 : Nat) (s0 : Srch), OblKeep n0 t.val s0 s → OblKeep n0 t.val s0 s'
  inv : U2rs.Tau.TstAt s (t.val - 1) → U2rs.Tau.TstAt s' t.val ∧ (s'.zr4 = s.zr4 → s'.cdef = s.cdef)

theorem upd_tau_any {s s' : Srch} {t nn : Std.Usize} {r1 : Std.I32} {b : Bool × Std.Usize}
    (h1 : s.c.tau = 1#i32) (h : u2rs.search.Search.upd_tau s t r1 nn = ok (b, s')) : TauAny s t s' := by
  have k := U2rs.Tau.upd_tau_shape (by rw [h1]; decide) h
  exact ⟨k.frame, k.rows, k.obl, fun hp => U2rs.Tau.tstAt_step h1 hp h⟩

/-- the walk memory across `step_tests`, from any clean state -/
theorem tests_gw {s : Srch} {side d t r nx : Std.I32} {sv : u2rs.search.StepSave}
    {b fchg : Bool} {s' : Srch} (hc : Opts s.c) (hcl : CinfClean s) (hg : GwReach s.gw)
    (h0 : 0 ≤ s.nh.val) (h1 : 0 ≤ s.nt.val)
    (h : u2rs.search.Search.step_tests s side d t r nx sv = ok ((b, fchg), s')) :
    GwReach s'.gw ∧ ∀ j : Nat, j < 58 → (j : Int) ≠ s.nh.val + s.nt.val → wiRow s'.gw j = wiRow s.gw j := by
  obtain ⟨nlo, nhi, cdef, q, o, l, u, x, sC, eC, -, hcase⟩ := tests_any hc h
  have gC : GwReach sC.gw := by rw [eC]; exact GwReach.cand q o l u hg
  have rC : ∀ j, wiRow sC.gw j = wiRow s.gw j := by intro j; rw [eC]; rfl
  have fC : sC.c = s.c ∧ sC.cinf = s.cinf ∧ sC.cobl = s.cobl ∧ sC.nh = s.nh ∧ sC.nt = s.nt := by
    rw [eC]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨c1, c2, cc, c3, c4⟩ := fC
  rcases hcase with ⟨-, rfl⟩ | ⟨r1, hu⟩
  · exact ⟨gC, fun j _ _ => rC j⟩
  · rw [update2_eq_pre] at hu
    obtain ⟨⟨t1, a, v, nn⟩, hpre, hu⟩ := ok_bind_inv hu
    obtain ⟨ht1, ha⟩ := pre_any (by rw [c3]; exact h0) (by rw [c4]; exact h1) hpre
    dsimp only at hu
    let s0 : Srch := { sC with pend := v, gw := { sC.gw with wi_ok := a } }
    have g0 : GwReach s0.gw := GwReach.mark a gC
    have r0 : ∀ j : Nat, j < 58 → (j : Int) ≠ s.nh.val + s.nt.val → wiRow s0.gw j = wiRow s.gw j := by
      intro j hj hne
      rw [← rC j]
      have e : a.val[j]! = sC.gw.wi_ok.val[j]! := by
        rw [ha, Std.Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
          List.getElem?_set_ne (by rw [c3, c4] at ht1; omega)]
      show (a.val[j]!, sC.gw.wi_dead.val[j]!) = (sC.gw.wi_ok.val[j]!, sC.gw.wi_dead.val[j]!)
      rw [e]
    -- a state with the memory of `s0`
    have fin0 : ∀ y : Srch, y.gw = s0.gw → GwReach y.gw ∧
        ∀ j : Nat, j < 58 → (j : Int) ≠ s.nh.val + s.nt.val → wiRow y.gw j = wiRow s.gw j := by
      intro y hy; rw [hy]; exact ⟨g0, r0⟩
    have pk : ∀ y, PreKeep s0 y → y.c = s.c ∧ y.cinf = s.cinf ∧ y.cobl = s.cobl ∧ y.nh = s.nh ∧ y.nt = s.nt ∧ y.gw = s0.gw := by
      intro y hy
      unfold PreKeep at hy
      simp only [Prod.mk.injEq] at hy
      exact ⟨hy.1.trans c1, hy.2.1.trans c2, hy.2.2.1.trans cc, hy.2.2.2.1.trans c3, hy.2.2.2.2.1.trans c4, hy.2.2.2.2.2⟩
    unfold upd2Mid at hu
    obtain ⟨e, -, hu⟩ := ok_bind_inv hu
    obtain ⟨⟨⟨ok1, nn1⟩, s1⟩, h1c, hu⟩ := ok_bind_inv hu
    have k1 : PreKeep s0 s1 := curtain_keep (by exact rfl) h1c
    change (if ok1 = true then _ else ok (false, s1)) = _ at hu
    cases ok1 with
    | false =>
      rw [if_neg (by decide)] at hu
      have h' := Aeneas.Std.Result.ok_injective hu
      rw [Prod.mk.injEq] at h'
      rw [← h'.2]; exact fin0 s1 (pk s1 k1).2.2.2.2.2
    | true =>
      rw [if_pos rfl] at hu
      obtain ⟨⟨⟨ok2, nn2⟩, s2⟩, h2c, hu⟩ := ok_bind_inv hu
      have k2 : PreKeep s0 s2 := (Pre.upd_psi_k (preKeep_cl s0) _ _ _ _ _ _ _ k1 _ h2c).2
      change (if ok2 = true then _ else ok (false, s2)) = _ at hu
      cases ok2 with
      | false =>
        rw [if_neg (by decide)] at hu
        have h' := Aeneas.Std.Result.ok_injective hu
        rw [Prod.mk.injEq] at h'
        rw [← h'.2]; exact fin0 s2 (pk s2 k2).2.2.2.2.2
      | true =>
        rw [if_pos rfl] at hu
        obtain ⟨p1, p2, pc, p3, p4, p5⟩ := pk s2 k2
        have hc2 : Opts s2.c := by rw [p1]; exact hc
        obtain ⟨⟨⟨ok3, nn3⟩, s3⟩, h3c, hu⟩ := ok_bind_inv hu
        have k3 : PreKeep s0 s3 := (Pre.upd_crank_k (preKeep_cl s0) _ _ _ _ _ _ k2 _ h3c).2
        change (if ok3 = true then _ else ok (false, s3)) = _ at hu
        cases ok3 with
        | false =>
          rw [if_neg (by decide)] at hu
          have h' := Aeneas.Std.Result.ok_injective hu
          rw [Prod.mk.injEq] at h'
          rw [← h'.2]; exact fin0 s3 (pk s3 k3).2.2.2.2.2
        | true =>
        rw [if_pos rfl] at hu
        have hc3 : Opts s3.c := by rw [(pk s3 k3).1]; exact hc
        obtain ⟨⟨⟨ok4, nn4⟩, y4⟩, h4c, hu⟩ := ok_bind_inv hu
        have k3' : PreKeep s0 y4 := by
          have f := (upd_tau_any hc3.tau h4c).frame
          unfold PreKeep at k3 ⊢
          rw [f]; exact k3
        change (if ok4 = true then _ else ok (false, y4)) = ok (b, s') at hu
        cases ok4 with
        | false =>
          rw [if_neg (by decide)] at hu
          have h' := Aeneas.Std.Result.ok_injective hu
          rw [Prod.mk.injEq] at h'
          rw [← h'.2]; exact fin0 y4 (pk y4 k3').2.2.2.2.2
        | true =>
        rw [if_pos rfl] at hu
        unfold upd2Tail at hu
        obtain ⟨⟨⟨ok5, nn5⟩, s4⟩, h5c, hu⟩ := ok_bind_inv hu
        have k4 : PreKeep s0 s4 := (Pre.upd_lib_k (preKeep_cl s0) _ _ _ _ _ k3' _ h5c).2
        change (if ok5 = true then _ else ok (false, s4)) = _ at hu
        cases ok5 with
        | false =>
          rw [if_neg (by decide)] at hu
          have h' := Aeneas.Std.Result.ok_injective hu
          rw [Prod.mk.injEq] at h'
          rw [← h'.2]; exact fin0 s4 (pk s4 k4).2.2.2.2.2
        | true =>
        rw [if_pos rfl] at hu
        obtain ⟨p1, p2, pc, p3, p4, p5⟩ := pk s4 k4
        have hc4 : Opts s4.c := by rw [p1]; exact hc
        rcases tail_any hc4 hu with hgw | ⟨s5, bb, hk5, hw⟩
        · exact fin0 s' (hgw.trans p5)
        · unfold PreKeep at hk5
          simp only [Prod.mk.injEq] at hk5
          obtain ⟨q1, q2, qc, q3, q4, q5⟩ := hk5
          have g5 : GwReach s5.gw := by rw [q5, p5]; exact g0
          have cl5 : CinfClean s5 := hcl.congr (q2.trans p2) (qc.trans pc)
          refine ⟨GwReach.walk g5 cl5 hw, fun j hj hne => ?_⟩
          have hr := gwalk3_rows (by rw [q3, p3]; exact h0) (by rw [q4, p4]; exact h1) hw j hj
            (by rw [q3, q4, p3, p4]; exact hne)
          have : wiRow s'.gw j = wiRow s5.gw j := by unfold wiRow; rw [hr.1, hr.2]
          rw [this, q5, p5]; exact r0 j hj hne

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

end Refine
end U2rs
