import U2rs.Proofs.Refine.GapOK
import U2rs.Proofs.Refine.Node
import U2rs.Proofs.Refine.FaceWGen

/-! # One step of the Rust search at a node of the word `w`

`tests_node`: at the letter of `w` the tests of `step_body` accept, and the state they leave is a node of `w`. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace U2rs.Refine
open U2rs

/-- what the step tests keep, besides `Rel` and `Inv` -/
def Keep (s s' : Srch) : Prop :=
  (s'.c, s'.out, s'.replay_len, s'.replay, s'.collect_on, s'.split_depth, s'.collected, s'.code) =
    (s.c, s.out, s.replay_len, s.replay, s.collect_on, s.split_depth, s.collected, s.code)

theorem Keep.trans {a b c : Srch} (h1 : Keep a b) (h2 : Keep b c) : Keep a c := Eq.trans h2 h1

/-- `step_face` with `-face` and `-plane4` off -/
theorem face_off {s : Srch} {side r : Std.I32} {x} (hf : s.c.face = false) (hp : s.c.plane4 = false)
    (h : u2rs.search.Search.step_face s side r = ok x) : x = ((true, false), s) := by
  unfold u2rs.search.Search.step_face at h
  simp only [hf, hp, Bool.false_eq_true, ite_false] at h
  exact (Aeneas.Std.Result.ok_injective h).symm

theorem u32_shr_bit {x y : Std.U32} {d : Std.I32} {n : Nat} (hd : d.val = (n : Int)) (h : x >>> d = ok y)
    (hb : x.val.testBit n = false) : ¬ (y &&& 1#u32 != 0#u32) = true := by
  have hs : x >>> d ⦃ z => z.val = x.val >>> d.val.toNat ⦄ := by
    have : d.val.toNat < 32 := by
      by_contra hc
      have hu : x >>> d = ok y := h
      simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, UScalar.shiftRight] at hu
      split at hu
      · split at hu
        · rename_i h1 h2; simp at h2; omega
        · simp at hu
      · simp at hu
    step; simp_all
  rw [h, WP.spec_ok] at hs
  have e : y.val % 2 = 0 := by
    rw [hs, hd, Int.toNat_natCast]
    rw [Nat.testBit_eq_decide_div_mod_eq] at hb
    rw [Nat.shiftRight_eq_div_pow]
    simp at hb; omega
  have e2 : y &&& 1#u32 = 0#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    simp [Nat.and_one_is_mod, e]
  rw [e2]; decide

/-- `step_w3inc`: it accepts unless the letter is recorded dead, and only sets the candidate of the walk -/
theorem w3inc_ok {s : Srch} {side d t nx : Std.I32} {n T : Nat} {b : Bool} {s' : Srch} (ht : t.val = (T : Int))
    (hd : d.val = (n : Int)) (hT : T < 58)
    (hw : side = 0#i32 → s.gw.wi_ok.val[T]! = true → (s.gw.wi_dead.val[T]!).val.testBit n = false)
    (h : u2rs.search.Search.step_w3inc s side d t nx = ok (b, s')) :
    b = true ∧ ∃ r o l u, s' = { s with gw := { s.gw with cand_row := r, cand_off := o, cand_len := l, cand_t := u } } := by
  have triv : ∃ r o l u, s = { s with gw := { s.gw with cand_row := r, cand_off := o, cand_len := l, cand_t := u } } :=
    ⟨s.gw.cand_row, s.gw.cand_off, s.gw.cand_len, s.gw.cand_t, rfl⟩
  have fin : ∀ {x : Bool × Srch}, ok x = ok (b, s') → x.1 = b ∧ x.2 = s' := by
    intro x hx; have := Aeneas.Std.Result.ok_injective hx; rw [this]; exact ⟨rfl, rfl⟩
  have hidx : ∀ i : Std.Usize, lift (IScalar.hcast .Usize t) = ok i → i.val = T := by
    intro i hi
    have hi' : IScalar.hcast .Usize t = i := Aeneas.Std.Result.ok_injective hi
    subst hi'
    have : (IScalar.hcast UScalarTy.Usize t).val = t.val.toNat := by
      have hs : lift (IScalar.hcast UScalarTy.Usize t) ⦃ r => r.val = t.val.toNat ⦄ := by step*; omega
      rw [lift] at hs; simpa [WP.spec_ok] using hs
    rw [this, ht]; simp
  unfold u2rs.search.Search.step_w3inc at h
  split at h
  · obtain ⟨i, hi, h⟩ := ok_bind_inv h
    obtain ⟨b0, hb0, h⟩ := ok_bind_inv h
    have eb0 := (arr_index_inv hb0).2
    rw [hidx i hi] at eb0
    split at h
    · rename_i hb0t
      obtain ⟨tu, htu, h⟩ := ok_bind_inv h
      have etu := hidx tu htu
      split at h
      · rename_i hs0
        obtain ⟨i1, hi1, h⟩ := ok_bind_inv h
        obtain ⟨i2, hi2, h⟩ := ok_bind_inv h
        obtain ⟨i3, hi3, h⟩ := ok_bind_inv h
        have ei1 := (arr_index_inv hi1).2
        rw [etu] at ei1
        have hbit := hw hs0 (by rw [← eb0]; exact hb0t)
        rw [← ei1] at hbit
        have hn := u32_shr_bit hd hi2 hbit
        have ei3 : i2 &&& 1#u32 = i3 := Aeneas.Std.Result.ok_injective hi3
        rw [ei3] at hn
        rw [if_neg hn] at h
        obtain ⟨i4, -, h⟩ := ok_bind_inv h
        split at h
        · obtain ⟨a, -, h⟩ := ok_bind_inv h
          obtain ⟨i5, -, h⟩ := ok_bind_inv h
          split at h
          · obtain ⟨i6, -, h⟩ := ok_bind_inv h
            obtain ⟨i7, -, h⟩ := ok_bind_inv h
            obtain ⟨e1, e2⟩ := fin h
            exact ⟨e1.symm, _, _, _, _, e2.symm⟩
          · obtain ⟨e1, e2⟩ := fin h
            subst e2; exact ⟨e1.symm, triv⟩
        · obtain ⟨e1, e2⟩ := fin h
          subst e2; exact ⟨e1.symm, triv⟩
      · obtain ⟨i1, -, h⟩ := ok_bind_inv h
        split at h
        · obtain ⟨a, -, h⟩ := ok_bind_inv h
          obtain ⟨i2, -, h⟩ := ok_bind_inv h
          obtain ⟨i3, -, h⟩ := ok_bind_inv h
          obtain ⟨i4, -, h⟩ := ok_bind_inv h
          split at h
          · obtain ⟨i5, -, h⟩ := ok_bind_inv h
            obtain ⟨i6, -, h⟩ := ok_bind_inv h
            obtain ⟨e1, e2⟩ := fin h
            exact ⟨e1.symm, _, _, _, _, e2.symm⟩
          · obtain ⟨e1, e2⟩ := fin h
            subst e2; exact ⟨e1.symm, triv⟩
        · obtain ⟨e1, e2⟩ := fin h
          subst e2; exact ⟨e1.symm, triv⟩
    · obtain ⟨e1, e2⟩ := fin h
      subst e2; exact ⟨e1.symm, triv⟩
  · obtain ⟨e1, e2⟩ := fin h
    subst e2; exact ⟨e1.symm, triv⟩

/-- `step_face` without `-prime` and `-plane4`, from any state: only `nlo`, `nhi` change -/
theorem face_frame {s : Srch} {side r : Std.I32} {x} (hp : s.c.prime = false) (h4 : s.c.plane4 = false)
    (h : u2rs.search.Search.step_face s side r = ok x) : ∃ nlo nhi, x.2 = { s with nlo := nlo, nhi := nhi } := by
  by_cases hf : s.c.face = true
  swap
  · rw [face_off (by simpa using hf) h4 h]; exact ⟨s.nlo, s.nhi, rfl⟩
  unfold u2rs.search.Search.step_face at h
  simp only [hf, ite_true] at h
  obtain ⟨kn, -, h⟩ := ok_bind_inv h
  obtain ⟨dir, -, h⟩ := ok_bind_inv h
  obtain ⟨⟨⟨o2, ch⟩, s1⟩, hfc, h⟩ := ok_bind_inv h
  have hH : U2rs.FaceW.H s s1 := (U2rs.FaceW.face_check_k (U2rs.FaceW.cl_H s) s kn dir (U2rs.FaceW.H.refl s) _ hfc).2
  have e1 : s1 = { s with nlo := s1.nlo, nhi := s1.nhi } := by
    unfold U2rs.FaceW.H at hH
    simp only [Prod.mk.injEq] at hH
    cases s; cases s1; simp_all
  have hp1 : s1.c.prime = false := by rw [e1]; exact hp
  have : x.2 = s1 := by
    change (if o2 = true then (if ch = true then (if s1.c.prime = true then _ else ok ((o2, ch), s1))
      else ok ((o2, ch), s1)) else ok ((o2, ch), s1)) = ok x at h
    rw [if_neg (show ¬ s1.c.prime = true by rw [hp1]; decide)] at h
    cases o2 <;> cases ch <;> exact (congrArg Prod.snd (Aeneas.Std.Result.ok_injective h)).symm
  exact ⟨s1.nlo, s1.nhi, this.trans e1⟩

/-- `step_tests` of the campaign: the face test accepts, `pre1` are off, `step_w3inc` accepts, and the rest is `update2` -/
theorem tests_inv {s : Srch} {side d t r nx : Std.I32} {sv : u2rs.search.StepSave} {n T : Nat}
    {b fchg : Bool} {s' : Srch} (hc : Opts s.c) (ht : t.val = (T : Int))
    (hd : d.val = (n : Int)) (hT : T < 58)
    (hw : side = 0#i32 → s.gw.wi_ok.val[T]! = true → (s.gw.wi_dead.val[T]!).val.testBit n = false)
    (hface : ∀ x, u2rs.search.Search.step_face s side r = ok x → x.1.1 = true)
    (hpre : ∀ s1 : Srch, s1 = { s with nlo := s1.nlo, nhi := s1.nhi, gw := s1.gw, st := s1.st } →
      ∀ i n b1, i.val = T → n = s1.npend.val[i.val]! → u2rs.search.Search.pre1_ok s1 i n = ok b1 → b1 = true)
    (h : u2rs.search.Search.step_tests s side d t r nx sv = ok ((b, fchg), s')) :
    ∃ nlo nhi q o l u x, ∃ r1 : Std.I32, r1.val = r.val - 1 ∧
      u2rs.search.Search.update2 { s with
        nlo := nlo, nhi := nhi, gw := { s.gw with cand_row := q, cand_off := o, cand_len := l, cand_t := u }, st := x }
        side sv.li nx sv.ofa sv.ola r1 = ok (b, s') := by
  unfold u2rs.search.Search.step_tests at h
  obtain ⟨x0, hx0, h⟩ := ok_bind_inv h
  have hacc := hface x0 hx0
  obtain ⟨nlo, nhi, hfr⟩ := face_frame hc.prime hc.plane4 hx0
  obtain ⟨⟨o0, ch⟩, s0⟩ := x0
  change o0 = true at hacc
  change s0 = _ at hfr
  subst hacc hfr
  dsimp only at h
  obtain ⟨x1, hx1, h⟩ := ok_bind_inv h
  change (if true = true then _ else _) = _ at hx1
  rw [if_pos rfl] at hx1
  obtain ⟨⟨b3, s3⟩, hx2, hx1⟩ := ok_bind_inv hx1
  obtain ⟨rfl, q, o, l, u, rfl⟩ := w3inc_ok (by exact ht) hd hT (by exact hw) hx2
  have := Aeneas.Std.Result.ok_injective hx1
  subst this
  obtain ⟨x3, hx3, h⟩ := ok_bind_inv h
  rw [if_pos rfl] at hx3
  obtain ⟨b4, hx4, hx3⟩ := ok_bind_inv hx3
  dsimp only at hx4
  have hb4 : b4 = true := by
    split at hx4
    · split at hx4
      · obtain ⟨i0, -, hx4⟩ := ok_bind_inv hx4
        split at hx4
        · obtain ⟨j1, hj1, hx4⟩ := ok_bind_inv hx4
          obtain ⟨j2, hj2, hx4⟩ := ok_bind_inv hx4
          obtain ⟨j3, hj3, hx4⟩ := ok_bind_inv hx4
          obtain ⟨b1, hb1, hx4⟩ := ok_bind_inv hx4
          have e1 : j1.val = T := by
            rw [← Aeneas.Std.Result.ok_injective hj1]
            have hs : lift (IScalar.hcast UScalarTy.Usize t) ⦃ r => r.val = t.val.toNat ⦄ := by step*; omega
            rw [lift, WP.spec_ok] at hs; rw [hs, ht]; simp
          have e12 : j2 = j1 := by
            rw [← Aeneas.Std.Result.ok_injective hj2, ← Aeneas.Std.Result.ok_injective hj1]
          have e3 : j3 = _ := (arr_index_inv hj3).2
          have hb1t := hpre _ (by rfl) j1 j3 b1 e1 (by rw [e3, e12]) hb1
          rw [hb1t, if_pos rfl] at hx4
          exact (Aeneas.Std.Result.ok_injective hx4).symm
        · exact (Aeneas.Std.Result.ok_injective hx4).symm
      · exact (Aeneas.Std.Result.ok_injective hx4).symm
    · exact (Aeneas.Std.Result.ok_injective hx4).symm
  subst hb4
  have := Aeneas.Std.Result.ok_injective hx3
  subst this
  change (if true = true then _ else _) = _ at h
  rw [if_pos rfl] at h
  obtain ⟨i, -, h⟩ := ok_bind_inv h
  obtain ⟨r1, hr1, h⟩ := ok_bind_inv h
  obtain ⟨⟨b5, s5⟩, hu, h⟩ := ok_bind_inv h
  have := Aeneas.Std.Result.ok_injective h
  simp only [Prod.mk.injEq] at this
  obtain ⟨⟨rfl, -⟩, rfl⟩ := this
  exact ⟨nlo, nhi, q, o, l, u, _, r1, isub_inv hr1, hu⟩

theorem pendRel_mono {obs pend} {t nn : Nat} {P P' : List (List Nat)} (h : PendRel obs pend t nn P)
    (hs : ∀ ob ∈ P, ob ∈ P') : PendRel obs pend t nn P' := by
  intro k hk
  obtain ⟨a, b, c, ob, hob, d⟩ := h k hk
  exact ⟨a, b, c, ob, hs ob hob, d⟩

set_option maxHeartbeats 1000000 in
/-- The tail of `update2` at a node of `w`: it accepts, and leaves a node of `w`. -/
theorem tail_node (W : WalkFacts) {w : List Nat} {s2 s4 s3 : Srch} {occ0 : _root_.Array Bool} {nx : Nat}
    {st1 : L42.St} {t nn4 : Std.Usize} {r1 : Std.I32} {b : Bool} {P2 : List (List Nat)}
    (hS : Lean42.Spec.Survive w) (hN : w.length ≤ 50) (hnx : nx < occ0.size)
    (hG : L42.SP.Good w (occ0.set! nx true) st1) (hR2 : Rel s2 (occ0.set! nx true) st1 w.length)
    (hT : L42.TreeL42.TInv st1) (hO : U2rsLeaf.OInv (occ0.set! nx true) st1) (hnd : U2rsLeaf.PendNodup st1.pend)
    (hla : LaOk s2 st1) (hfa : FaOk s2 st1) (hc : Opts s2.c) (hwd : WordHyps s2.c w) (hcl : CinfClean s2)
    (hol : s2.obs.val.length = 224) (hpl : s2.pend.val.length = 58)
    (hhd : s2.hd.val = (st1.hdE : Int)) (htl : s2.tl.val = (st1.tlE : Int)) (hray : s2.rayidx.val = -1)
    (hgw : GwReach s2.gw) (hends : 2 ≤ st1.H + st1.T → 1 ≤ st1.H ∧ 1 ≤ st1.T)
    (ht : t.val = st1.H + st1.T) (hge : st1.H + st1.T + 1 ≤ w.length) (h1le : 1 ≤ st1.H + st1.T) (hws2 : s2.ws.val.length = 58) (hcd2 : ∀ q < 3, (s2.cdef.val[q]!).val ≤ 0)
    (hI4 : Inv s4) (hF : Update2Frame s2 s4 t.val) (hPR : PendRel s4.obs s4.pend t.val nn4.val P2)
    (hLt : PendLtNobs s4.pend t.val nn4.val s4.nobs.val) (hnn : nn4.val ≤ 224)
    (hnobs : s4.nobs.val ≤ 224)
    (he : s4 = { s2 with obs := s4.obs, nobs := s4.nobs, pend := s4.pend, gw := { s2.gw with wi_ok := s2.gw.wi_ok.set t false } })
    (hP2 : ∀ ob ∈ P2, ob ∈ st1.pend)
    (hfine : st1.pend.all (L42.fine occ0 nx st1.hdE st1.tlE (w.length - st1.H - st1.T)) = true)
    (haot : L42.aotOk w.length st1.c st1.hdE st1.tlE st1.pend = true)
    (hr1 : r1.val = (w.length - st1.H - st1.T : Int)) (h : upd2Tail0 s4 t nn4 r1 = ok (b, s3)) :
    b = true ∧ NodeInv w s3 (occ0.set! nx true) st1 ∧ Keep s2 s3 ∧
      ∀ j : Nat, j < 58 → j ≠ t.val → wiRow s3.gw j = wiRow s2.gw j := by
  have hc4 : Opts s4.c := by rw [hF.c]; exact hc
  have ht58 : t.val < 58 := by omega
  have hol4 : s4.obs.val.length = 224 := by rw [hF.obs_len]; exact hol
  have hpl4 : s4.pend.val.length = 58 := by rw [hF.pend_len]; exact hpl
  have hPR1 := pendRel_mono hPR hP2
  have hR4 : Rel s4 (occ0.set! nx true) st1 w.length := hF.preserves_rel hR2
  have lnp : s4.npend.val.length = 58 := by simp
  have hnpv : ∀ j, (s4.npend.set t nn4).val[j]! = if j = t.val then nn4 else s4.npend.val[j]! := by
    intro j; rw [Std.Array.set_val_eq, gsetv _ _ _ _ (by omega)]
  have hdlt : st1.hdE < 131072 := by
    have := hI4.pos_ok s4.nh.val (by have := hI4.nh_rng; have := hI4.nt_rng; omega) (le_refl _)
    have e := hR4.hdE_eq
    rw [hR4.hH, show (60 + (st1.H : Int)).toNat = 60 + st1.H by omega, e] at this
    omega
  have tllt : st1.tlE < 131072 := by
    have := hI4.pos_ok (-s4.nt.val) (le_refl _) (by have := hI4.nh_rng; have := hI4.nt_rng; omega)
    have e := hR4.tlE_eq
    rw [hR4.hT, show (60 + -(st1.T : Int)).toNat = 60 - st1.T by omega, e] at this
    omega
  let s_np : Srch := { s4 with npend := s4.npend.set t nn4 }
  have hR_np : Rel s_np (occ0.set! nx true) st1 w.length := rel_congr hR4 rfl
  have hI_np : Inv s_np := inv_congr hI4 rfl hI4.nobs_rng
  have hf := fine_run (s := s_np) (a := st1.hdE) (b := st1.tlE) (R := w.length - st1.H - st1.T) (t := t) (nn := nn4)
    (r1 := r1) hnx hR_np hI_np hol4 (by show s4.hd.val = _; rw [hF.hd]; exact hhd)
    (by show s4.tl.val = _; rw [hF.tl]; exact htl) hdlt tllt (by omega)
    (by show t.val < s4.pend.val.length; omega) (by omega) hPR1 hfine
  -- `aot_ok`, with any `-aotc`, `-aotp`, `-ax1d`
  have hN_np : U2rs.Travel.TNode s_np w st1.H st1.T :=
    tnode_of hS hN hR_np hG (by show s4.hd.val = _; rw [hF.hd]; exact hhd)
      (by show s4.tl.val = _; rw [hF.tl]; exact htl)
  have hgap_closed : ∀ ob ∈ st1.pend, ∃ x ∈ ob, ∃ p, st1.H ≤ p ∧ p ≤ w.length - st1.T ∧ x = L42.SP.Pv w p := by
    intro ob hob
    obtain ⟨x, hx, p, hp1, hp2, hxp⟩ := hG.pend ob hob
    exact ⟨x, hx, p, by omega, by omega, hxp⟩
  have hcd4 : ∀ q < 3, (s4.cdef.val[q]!).val ≤ 0 := by rw [hF.cdef]; exact hcd2
  obtain ⟨hpre, hmul⟩ := gapOK (li := t) (np := nn4) (P := st1.pend) hN_np
    (by show t.val < s4.pend.val.length; omega) (by omega) hPR1 hgap_closed
    (by show s4.rayidx.val = -1; rw [hF.rayidx]; exact hray)
  have hcdef : s_np.c.aotc = true → ∀ q < 3, (s_np.cdef.val[q]!).val ≤ U2rs.Travel.gq w st1.H st1.T q :=
    fun _ q hq => le_trans (hcd4 q hq) (gq_nonneg _ _ _ _)
  have hplane : s_np.c.aotp = true → s_np.c.prime = true → ∀ q < 3, U2rs.Travel.PlaneState s_np w st1.H st1.T q := by
    intro _ h
    change s4.c.prime = true at h
    rw [hc4.prime] at h; exact absurd h (by decide)
  obtain ⟨⟨b0, sa⟩, hrun, hb0, d, l1, hsa, hl1⟩ := wp_spec_to_exists
    (U2rs.Travel.aot_ok_full_spec hN_np t nn4 hpre hmul hcdef hplane)
  change b0 = true at hb0
  change sa = _ at hsa
  have haok : u2rs.search.Search.aot_ok { s4 with npend := s4.npend.set t nn4 } t nn4 =
      ok (true, { s4 with npend := s4.npend.set t nn4, scr := d, aot_l := l1 }) := by
    rw [hb0, hsa] at hrun; exact hrun
  have hcl4 : CinfClean s4 := hcl.congr hF.cinf hF.cobl
  have hgw4 : GwReach s4.gw := by rw [he]; exact GwReach.mark _ hgw
  have hwi4 : ∀ j : Nat, j < 58 → s4.gw.wi_ok.val[j]! = if j = t.val then false else s2.gw.wi_ok.val[j]! := by
    intro j hj
    rw [he]
    show (s2.gw.wi_ok.set t false).val[j]! = _
    rw [Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
  have hwd4 : s4.gw.wi_dead = s2.gw.wi_dead := by rw [he]
  -- the node invariant of any state that differs from `s5` in `st` and `gw`
  have hws4 : s4.ws.val.length = 58 := by rw [he]; exact hws2
  have mk : ∀ (n : Std.Array Std.Usize 58#usize) (ws : alloc.vec.Vec (Std.Array Std.I32 224#usize))
      (scr : u2rs.search.Scr) (g : Std.U64), ws.val.length = 58 → ∀ s5 : Srch,
      s5 = { s4 with npend := s4.npend.set t nn4, aot_l := l1, nwit := n, ws := ws, scr := scr, tour_giveup := g } →
      ∀ s' : Srch, s' = { s5 with st := s'.st, gw := s'.gw } → GwReach s'.gw →
      WiOk w st1.H (st1.H + st1.T) s'.gw → NodeInv w s' (occ0.set! nx true) st1 := by
    intro n wsv scr tg hwsv s5 e5 s' e' hg hwg
    subst e5
    generalize s'.st = x at e'
    generalize s'.gw = g at e' hg hwg
    subst e'
    have ent : (s4.npend.set t nn4).val[st1.H + st1.T]! = nn4 := by rw [hnpv, if_pos ht.symm]
    exact {
      good := hG
      rel := rel_congr hR4 rfl
      inv := inv_congr hI4 rfl hI4.nobs_rng
      tinv := hT, oinv := hO
      la := hF.preserves_laOk hla
      fa := hF.preserves_faOk hfa
      cfg := hc4
      word := by show WordHyps s4.c w; rw [hF.c]; exact hwd
      clean := hcl4.congr rfl rfl
      obs_len := hol4, pend_len := hpl4, wsl := hwsv
      cdef0 := by show ∀ q < 3, (s4.cdef.val[q]!).val ≤ 0; rw [hF.cdef]; exact hcd2
      nobs := hnobs
      npend := by show ((s4.npend.set t nn4).val[st1.H + st1.T]!).val ≤ _; rw [ent]; exact hnn
      pend := by
        show PendRel s4.obs s4.pend (st1.H + st1.T) ((s4.npend.set t nn4).val[st1.H + st1.T]!).val st1.pend
        rw [ent, ← ht]; exact hPR1
      lt := by
        show PendLtNobs s4.pend (st1.H + st1.T) ((s4.npend.set t nn4).val[st1.H + st1.T]!).val s4.nobs.val
        rw [ent, ← ht]; exact hLt
      nodup := hnd
      ray := by show s4.rayidx.val = -1; rw [hF.rayidx]; exact hray
      gw := hg
      wi := hwg
      ends := hends }
  have kp : Keep s2 s4 := by rw [he]; rfl
  -- `-tour` accepts
  have htour : s4.c.tour = true → 2 ≤ nn4.val → ∀ r,
      u2rs.search.Search.tour_ok
        { s4 with npend := s4.npend.set t nn4, scr := d, aot_l := l1, nwit := s4.nwit.set t 0#usize }
        t s4.hd t nn4 r1 = ok r →
      U2rs.Travel.TourPost
        { s4 with npend := s4.npend.set t nn4, scr := d, aot_l := l1, nwit := s4.nwit.set t 0#usize } t.val r := by
    intro hton _ r hr
    have hhdv : st1.hdE = L42.SP.Pv w st1.H := by
      unfold L42.St.hdE; rw [hG.hp]; simp [L42.SP.hpW, List.range_succ]
    have hN' : U2rs.Travel.TNode
        { s4 with npend := s4.npend.set t nn4, scr := d, aot_l := l1, nwit := s4.nwit.set t 0#usize } w st1.H st1.T :=
      tnode_of hS hN (rel_congr hR4 rfl) hG (by show s4.hd.val = _; rw [hF.hd]; exact hhd)
        (by show s4.tl.val = _; rw [hF.tl]; exact htl)
    have hT' : U2rs.Travel.TourOK
        { s4 with npend := s4.npend.set t nn4, scr := d, aot_l := l1, nwit := s4.nwit.set t 0#usize }
        w st1.H st1.T t nn4 := by
      have ent : ∀ k, ((s4.pend.val[t.val]!).val[k]!).val = pent s4.pend t.val k := fun _ => rfl
      refine ⟨by show t.val < s4.pend.val.length; omega, by omega, fun k hk => ?_, fun k hk => ?_, fun k hk h1 => ?_⟩
      · exact (hPR1 k hk).1
      · exact (hPR1 k hk).2.1
      · obtain ⟨h0, hl, hwf, ob, hob, hs⟩ := hPR1 k hk
        obtain ⟨x, hx, p, hp1, hp2, hxp⟩ := hG.pend ob hob
        obtain ⟨u, hu, e⟩ := hs x hx
        have eob : s4.obs.val[((s4.pend.val[t.val]!).val[k]!).val.toNat]! =
            s4.obs.val[(pent s4.pend t.val k).toNat]'hl := by
          rw [List.getElem!_eq_getElem?_getD, ent, List.getElem?_eq_getElem hl]; rfl
        change (s4.obs.val[((s4.pend.val[t.val]!).val[k]!).val.toNat]!).cnt.val = 1 at h1
        rw [eob] at h1
        have hu0 : u = 0 := by omega
        subst hu0
        refine ⟨p, by omega, by omega, ?_⟩
        show ((s4.obs.val[((s4.pend.val[t.val]!).val[k]!).val.toNat]!).site.val[0]!).val = _
        rw [eob, e, hxp]
    exact U2rs.Travel.tour_ok_spec _ w st1.H st1.T hN' t t nn4 s4.hd r1 hT'
      (by rw [hF.hd, hhd, hhdv]) (by omega) (hc4.hkk hton) (by omega) ht58
      (by show t.val < s4.ws.val.length; omega) r hr
  obtain ⟨n, wsv, scr, tg, hwsv, hcase⟩ := upd2Tail_ok s4 t nn4 r1 l1 d ht58 hc4.aot hc4.walk htour hf haok h
  have hwsv58 : wsv.val.length = 58 := by rw [hwsv]; exact hws4
  set s5 : Srch := { s4 with npend := s4.npend.set t nn4, aot_l := l1, nwit := n, ws := wsv, scr := scr, tour_giveup := tg } with hs5
  rcases hcase with ⟨-, hb, hs3⟩ | ⟨⟨hlo, hhi⟩, hw⟩
  · subst hs3
    refine ⟨hb, mk n wsv scr tg hwsv58 s5 rfl s5 rfl hgw4 ?_, kp, ?_⟩
    · intro hx; rw [hwi4 _ (by omega), if_pos ht.symm] at hx; exact absurd hx (by decide)
    · intro j hj hne
      show wiRow s4.gw j = _
      unfold wiRow
      rw [hwi4 j hj, if_neg hne, hwd4]
  · rw [hc4.walk_lo] at hlo
    have hlo' : 8 ≤ r1.val := hlo
    have hhi' : r1.val ≤ 32 := by
      have a : r1.val ≤ s5.c.walk_hi.val := hhi
      have b : s5.c.walk_hi.val ≤ 32 := hc4.walk_hi
      omega
    have hAW : AtWalk w s5 (occ0.set! nx true) st1 r1 t nn4 := {
      surv := hS, len := hN, good := hG
      rel := rel_congr hR4 rfl
      inv := inv_congr hI4 rfl hI4.nobs_rng
      cfg := hc4
      clean := hcl4.congr rfl rfl, gw := hgw4
      hd := by show s4.hd.val = _; rw [hF.hd]; exact hhd
      tl := by show s4.tl.val = _; rw [hF.tl]; exact htl
      ray := by show s4.rayidx.val = -1; rw [hF.rayidx]; exact hray
      hli := ht, hr1 := hr1, range := ⟨hlo', hhi'⟩
      ends := hends (by
        have a : r1.val ≤ s5.c.walk_hi.val := hhi
        have b := hc4.walk_hi_n
        have e := hR4.hN
        omega)
      pend := aot_pendRel (by show t.val < s4.pend.val.length; omega) (by omega) hnd
        (by show s4.rayidx.val = -1; rw [hF.rayidx]; exact hray) hPR1
      wi := by show s4.gw.wi_ok.val[_]! = false; rw [hwi4 _ (by omega), if_pos ht.symm]
      low := ⟨hl1 0 (by omega), hl1 1 (by omega), hl1 2 (by omega)⟩ }
    obtain ⟨hb, hwi⟩ := W.alive w s5 _ st1 r1 t nn4 _ s3 hAW hw
    have hfr := W.frame s5 r1 t nn4 _ s3 hgw4 (hcl4.congr rfl rfl) hw
    have hrows := W.rows s5 r1 t nn4 _ s3 hI4.nh_rng hI4.nt_rng hw
    refine ⟨by simpa using hb, ?_, ?_, ?_⟩
    · have hg3 : GwReach s3.gw := GwReach.walk (s := s5) hgw4 (hcl4.congr rfl rfl) hw
      exact mk n wsv scr tg hwsv58 s5 rfl s3 hfr hg3 hwi
    · refine kp.trans ?_
      have k5 : Keep s5 s3 := by
        generalize s3.st = x at hfr
        generalize s3.gw = g at hfr
        subst hfr; rfl
      exact k5
    · intro j hj hne
      rw [hrows j hj (by
        show (j : Int) ≠ s4.nh.val + s4.nt.val
        rw [hR4.hH, hR4.hT]; omega)]
      show wiRow s4.gw j = _
      unfold wiRow
      rw [hwi4 j hj, if_neg hne, hwd4]

end U2rs.Refine
