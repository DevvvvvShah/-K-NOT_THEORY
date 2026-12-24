import U2rs.Proofs.Refine.TourWGen
import U2rs.Proofs.Refine.OblKeep
import U2rs.Proofs.Refine.AotKGen
import U2rs.Proofs.Refine.LeafNode
import U2rs.Proofs.Tau.Frame
import U2rs.Proofs.Plane.Undo
import U2rs.Proofs.Refine.Restore.Part2

/-! Part 3 of 3 of `U2rs.Proofs.Refine.Restore` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
namespace U2rs
namespace Refine
open U2rs U2rs.Main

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
        rw [← Aeneas.Std.Result.ok_injective hok]; exact Kept.refl hP.gw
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
      have kz : s2.zr4 = s.zr4 ∧ s2.tst = s.tst := by
        have := P.frame; unfold PushFrame at this; rw [show s2 = _ from this]; exact ⟨rfl, rfl⟩
      have eT : (s2.nh.val + s2.nt.val).toNat = (s.nh.val + s.nt.val).toNat + 1 := by
        have := hN.nh0; have := hN.nt0; omega
      have hts2 : U2rs.Tau.TstAt s2 ((s2.nh.val + s2.nt.val).toNat - 1) := by
        rw [eT, Nat.add_sub_cancel]
        exact hP.tst.congr kz.1 (by rw [kz.2])
      obtain ⟨hT, tco, tcd, tpl, trows, tok⟩ := tests_frame hc2 hcl2 hg2 kh kt (ksv.1.trans kn.symm)
        (ksv.2.2.2.1.trans kcd.symm) (ksv.2.2.2.2.1.trans (by rw [show s2 = _ from P.frame])) hts2 htests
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
      have hF34 : Kept s3 s4 := by
        change (if ok1 = true then _ else ok s3) = ok s4 at hrec
        split at hrec
        · rename_i hok1
          have hP3 : PreOk s3 := ⟨hN3, by rw [hT.c]; exact hc2, hg3, hcl2.congr hT.cinf hT.cobl,
            by rw [hT.nh, hT.nt]; exact tok hok1⟩
          obtain ⟨i3, _, hrec⟩ := bind_eq_ok hrec
          split at hrec
          · split at hrec
            · have e := collect_gw hrec
              obtain ⟨e1, e2, ep, et, v, e3⟩ := e
              exact ⟨collect_restore s3 t s4 hrec, by rw [e1]; exact hg3, fun j _ _ => by rw [e1],
                ⟨by rw [e3]; exact List.prefix_append _ _, fun i _ => by rw [e2]⟩, ep, fun _ _ => by rw [et]⟩
            · exact ihDfs s3 s4 hP3 hrec
          · exact ihDfs s3 s4 hP3 hrec
        · rw [← Aeneas.Std.Result.ok_injective hrec]; exact Kept.refl hg3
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
      have g5 : s5.gw = s4.gw ∧ s5.collected = s4.collected ∧ s5.code = s4.code ∧ s5.tst = s4.tst := by
        have := (pop_inv s4 side au nx sv fchg (by rw [hF34.res.occ]; exact hN3.occ_len)
          (by rw [hF34.res.cinf]; exact hN3.cinf_len) hpop).2
        unfold PopFrame at this
        rw [show s5 = _ from this]; exact ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨g5, g6, g7, g8⟩ := g5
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
          rfl (hst.trans hR15), ?_, fun j hj hle => ?_, ⟨logs.collected, logs.code⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
        fun j hle => ?_⟩
      · show GwReach s5.gw
        rw [g5]; exact hF34.gw
      · show wiRow s5.gw j = wiRow s.gw j
        rw [g5, hF34.rows j hj (by rw [hT.nh, hT.nt, ksum]; omega), hr3 j hj (by rw [ksum]; omega), kg]
      · show s5.tst.val[j]! = s.tst.val[j]!
        have := hN.nh0; have := hN.nt0
        rw [g8, hF34.tst j (by rw [hT.nh, hT.nt, ksum]; omega), trows j (by omega), kz.2]
    · rw [if_neg hb] at hok
      rw [← Aeneas.Std.Result.ok_injective hok]; exact Kept.refl hP.gw
  · -- Step 2: `dfs`
    intro f3 ihFrom s s' hN hok
    obtain ⟨t, ht, hok⟩ := bind_eq_ok hok
    have htn := iadd_inv ht
    obtain ⟨r, _, hok⟩ := bind_eq_ok hok
    by_cases hr1 : r = 1#i32
    · simp only [hr1, ite_true] at hok
      obtain ⟨res, e, pk⟩ := U2rs.Plane.closing_keeps hok
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3, e4⟩ := e
      exact ⟨res, by rw [e1]; exact hN.gw, fun j _ _ => by rw [e1], ⟨by rw [e2], fun i _ => by rw [e3]⟩, pk,
        fun _ _ => by rw [e4]⟩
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
            · simp only [hc0, ite_true, ok.injEq] at hok; subst hok; exact Kept.refl hN.gw
            · simp only [hc0, ite_false] at hok
              by_cases hc1 : c1 = 0#i32
              · simp only [hc1, ite_true, ok.injEq] at hok; subst hok; exact Kept.refl hN.gw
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
          · rw [← Aeneas.Std.Result.ok_injective hs1]; exact Kept.refl hP.gw
          · exact ihBody s side d t r s1 hside htn hP hs1
        · rw [if_neg hrep] at hs1
          exact ihBody s side d t r s1 hside htn hP hs1
      exact hF1.trans (ihFrom s1 side t r d1 s' hside (by rw [hF1.res.nh, hF1.res.nt]; exact htn) (hF1.pre hP) hok)
    · rw [if_neg hd6] at hok
      rw [← Aeneas.Std.Result.ok_injective hok]; exact Kept.refl hP.gw

/-- **the frame of the recursion, proved** -/
theorem treeFacts : TreeFacts where
  body := fun s side d t r s' h1 ht h2 h3 h4 hc hz h => by
    have := kept_sound.1 s side d t r s' h1 ht ⟨h2, h3, h4, hc, hz⟩ h; exact ⟨this.res, this.log⟩
  from_ := fun s side t r d s' h1 ht h2 h3 h4 hc hz h => by
    have := kept_sound.2.2 s side t r d s' h1 ht ⟨h2, h3, h4, hc, hz⟩ h; exact ⟨this.res, this.log⟩
  dfs := fun s s' h2 h3 h4 hc hz h => (kept_sound.2.1 s s' ⟨h2, h3, h4, hc, hz⟩ h).res
  plane := fun s side d t r s' h1 ht h2 h3 h4 hc hz h => (kept_sound.1 s side d t r s' h1 ht ⟨h2, h3, h4, hc, hz⟩ h).plane
  gw := fun s side d t r s' h1 ht h2 h3 h4 hc hz h => by
    have := kept_sound.1 s side d t r s' h1 ht ⟨h2, h3, h4, hc, hz⟩ h; exact ⟨this.gw, this.rows, this.tst⟩

end Refine
end U2rs
