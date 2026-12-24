import U2rs.Proofs.Refine.Enter

/-! # `step_body` with the letter of `w`: the call reaches the child node of `w` -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace U2rs.Refine
open U2rs

theorem ok_post {α : Type} {e : Result α} {P : α → Prop} {r : α} (hs : e ⦃ x => P x ⦄) (he : e = ok r) : P r := by
  rw [he] at hs; simpa [WP.spec_ok] using hs

theorem prune_true {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {side d t r : Std.I32} {b : Bool} {N : Nat} (hN : N ≤ maxN%)
    (hR : Rel s occ st N) (hI : Inv s) (hside : side.val = 0 ∨ side.val = 1) (hd : 0 ≤ d.val ∧ d.val < 6)
    (ht : t.val = (st.H + st.T : Int)) (hr : r.val = (N - st.H - st.T : Int)) (hge : st.H + st.T + 2 ≤ N)
    (hnf : (!(decide (eOf side.val.toNat d.val.toNat = L42.rv ((lside st side.val.toNat).headD 7)) ||
      decide (eOf side.val.toNat d.val.toNat = L42.rv ((lside st side.val.toNat).getD 1 7)))) = true)
    (hg : geoL occ st side.val.toNat d.val.toNat (N - st.H - st.T) = true)
    (hs : startOkL st side.val.toNat (eOf side.val.toNat d.val.toNat) = true)
    (hc : L42.cntOk N (N - st.H - st.T - 1) (st.c.inc (Lean42.Spec.axis d.val.toNat)) = true)
    (h4 : ¬ (t.val = 0 ∧ d.val = 4))
    (h : u2rs.search.Search.step_prune s side d t r = ok b) : b = true := by
  unfold u2rs.search.Search.step_prune at h
  obtain ⟨b1, h1, h⟩ := ok_bind_inv h
  have e1 := ok_post (step_nf_ok_spec hR side d t hside hd ht) h1
  rw [hnf] at e1; subst e1
  obtain ⟨b2, h2, h⟩ := ok_bind_inv h
  rw [if_pos rfl] at h2
  have e2 := ok_post (step_geom_ok_spec hR hI side d t r hside hd (by omega) (by omega) (by omega)) h2
  rw [show r.val.toNat = N - st.H - st.T by omega, hg] at e2
  have e2' : b2 = true := by
    rw [e2, Bool.true_and]
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact not_and_or.mp h4
  subst e2'
  obtain ⟨b3, h3, h⟩ := ok_bind_inv h
  rw [if_pos rfl] at h3
  have e3 := ok_post (step_start_ok_spec hR side d hside hd) h3
  rw [hs] at e3; subst e3
  rw [if_pos rfl] at h
  have cx := hI.cnt_rng 0 (by simp); have cy := hI.cnt_rng 1 (by simp); have cz := hI.cnt_rng 2 (by simp)
  rw [← gb _ _ (by simp)] at cx cy cz
  rw [hR.cx] at cx; rw [hR.cy] at cy; rw [hR.cz] at cz
  have e4 := ok_post (child_count_ok_spec s d r st.c hd (by omega) hR.cx hR.cy hR.cz (by omega) (by omega) (by omega)
    hI.n_rng) h
  rw [hR.hN, show (r.val - 1).toNat = N - st.H - st.T - 1 by omega] at e4
  exact e4.trans hc

/-- the recursive call of `step_body` in the state `sc` with the result `s4` -/
def Recurse (sc s4 : Srch) (t : Std.I32) : Prop :=
  if t.val + 1 = sc.split_depth.val ∧ sc.collect_on = true then u2rs.search.Search.collect_word sc t = ok s4
  else u2rs.search.Search.dfs sc = ok s4

/-- `step_pop` keeps the results -/
theorem pop_out {s4 s5 : Srch} {side nx : Std.I32} {au : Std.Usize} {sv : u2rs.search.StepSave} {fchg : Bool}
    (h : u2rs.search.Search.step_pop s4 side au nx sv fchg = ok s5) : s5.out = s4.out ∧ s5.collected = s4.collected ∧ s5.c = s4.c := by
  unfold u2rs.search.Search.step_pop at h
  obtain ⟨⟨self1, sv1⟩, hl, h⟩ := ok_bind_inv h
  have hloop := pop_loop_spec s4 sv
  rw [hl] at hloop
  simp only [WP.spec_ok] at hloop
  obtain ⟨es1, es2⟩ := hloop
  subst sv1
  subst self1
  iterate 14 (try (obtain ⟨_, -, h⟩ := ok_bind_inv h))
  all_goals (
    repeat' split at h
    all_goals (
      try (obtain ⟨_, -, h⟩ := ok_bind_inv h)
      try (have h' := Aeneas.Std.Result.ok_injective h; subst h'; exact ⟨rfl, rfl, rfl⟩)))

/-- the fields of the child state that the search above it reads -/
structure ChildOf (s sc : Srch) (t d : Std.I32) : Prop where
  replay_len : sc.replay_len = s.replay_len
  replay : sc.replay = s.replay
  collect_on : sc.collect_on = s.collect_on
  split_depth : sc.split_depth = s.split_depth
  collected : sc.collected = s.collected
  out : sc.out = s.out
  code : sc.code = s.code.set (IScalar.hcast .Usize t) d

theorem childOf {s s2 sc : Srch} {side d t : Std.I32} (P : PushFrame s s2) (X : PushExtra s side d t s2)
    (K : Keep s2 sc) : ChildOf s sc t d := by
  obtain ⟨-, -, -, -, -, -, -, -, ko, -, kl, kr, kc, ks, -, kd⟩ := push_keeps P
  unfold Keep at K
  simp only [Prod.mk.injEq] at K
  obtain ⟨-, k2, k3, k4, k5, k6, k7, k8⟩ := K
  exact ⟨k3.trans kl, k4.trans kr, k5.trans kc, k6.trans ks, k7.trans kd, k2.trans ko, k8.trans X.code⟩

/-- the results after the undo steps are those of the subtree -/
theorem body_rest {s4 s_out s5 : Srch} {side : Std.I32}
    (hpop : ∃ au nx sv fchg, u2rs.search.Search.step_pop s4 side au nx sv fchg = ok s5)
    (hout : ∃ au pv, u2rs.search.Search.step_prime_out s5 side au pv = ok s_out) :
    s_out.out = s4.out ∧ s_out.collected = s4.collected := by
  obtain ⟨au, nx, sv, fchg, hpop⟩ := hpop
  obtain ⟨au', pv, hout⟩ := hout
  obtain ⟨a, b, c⟩ := pop_out hpop
  have po := U2rs.Plane.prime_out_frame hout
  unfold U2rs.Plane.PlaneOnly at po
  exact ⟨by rw [po]; exact a, by rw [po]; exact b⟩

/-- the arithmetic of the new vertex -/
theorem nx_eq {d from_p i1 nx : Std.I32} {i0 : Std.Usize} {p : Nat}
    (hd : 0 ≤ d.val ∧ d.val < 6) (hfrom : from_p.val = (p : Int)) (hp : 4096 ≤ p)
    (hi0 : lift (IScalar.hcast .Usize d) = ok i0) (hi1 : Std.Array.index_usize u2rs.cfg.DELTA i0 = ok i1)
    (hnx : from_p + i1 = ok nx) : nx.val = (L42.mv p d.val.toNat : Int) := by
  have e0 : IScalar.hcast .Usize d = i0 := Aeneas.Std.Result.ok_injective hi0
  subst e0
  have hv : (IScalar.hcast UScalarTy.Usize d).val = d.val.toNat := by
    have hs : lift (IScalar.hcast UScalarTy.Usize d) ⦃ r => r.val = d.val.toNat ⦄ := by step*; omega
    rw [lift] at hs; simpa [WP.spec_ok] using hs
  have e1 := ok_post (Geometry.delta_spec (IScalar.hcast UScalarTy.Usize d) (by omega)) hi1
  rw [hv] at e1
  have hb := delta_bounds d.val.toNat (by omega)
  rw [iadd_inv hnx, hfrom, e1, Geometry.mv_int _ _ (by omega)]

theorem au_eq {d i2 : Std.I32} (hd : 0 ≤ d.val ∧ d.val < 6) (h : d >>> 1#i32 = ok i2) :
    (IScalar.hcast UScalarTy.Usize i2).val = ax d.val.toNat := by
  have hs : d >>> 1#i32 ⦃ r => r.val = d.val / 2 ⦄ := by
    step; simp_all [Int.shiftRight_eq_div_pow]
  have e := ok_post hs h
  have hv : (IScalar.hcast UScalarTy.Usize i2).val = i2.val.toNat := by
    have hs : lift (IScalar.hcast UScalarTy.Usize i2) ⦃ r => r.val = i2.val.toNat ⦄ := by step*; omega
    rw [lift] at hs; simpa [WP.spec_ok] using hs
  rw [hv, e]; unfold ax Lean42.Spec.axis; omega

theorem hdE_ge {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} (h : NodeInv w s occ st) :
    4096 ≤ st.hdE ∧ 4096 ≤ st.tlE := by
  have hO := h.oinv.2.2.2.1
  have l1 := h.rel.hp_len
  have l2 := h.rel.tp_len
  constructor
  · unfold L42.St.hdE
    cases hh : st.hp with
    | nil => rw [hh] at l1; simp at l1
    | cons x xs => exact (hO x (by simp [hh])).1
  · unfold L42.St.tlE
    cases hh : st.tp with
    | nil => rw [hh] at l2; simp at l2
    | cons x xs => exact (hO x (by simp [hh])).1

set_option maxHeartbeats 1000000 in
/-- `step_body` at the head letter of `w`: it enters the child node of `w` -/
theorem body_head (W : WalkFacts) {w : List Nat} {s s_out : Srch} {occ : _root_.Array Bool} {st : L42.St}
    {d t r : Std.I32} (hS : Lean42.Spec.Survive w) (hN : w.length ≤ maxN%) (hτ : Lean42.Spec.TauOK w)
    (hI : NodeInv w s occ st) (hge : st.H + st.T + 2 ≤ w.length)
    (hd : d.val = (Lean42.Spec.dir w st.H : Int)) (ht : t.val = (st.H + st.T : Int))
    (hr : r.val = (w.length - st.H - st.T : Int)) (hends : 2 ≤ st.H + 1 + st.T → 1 ≤ st.T)
    (hok : u2rs.search.Search.step_body s 0#i32 d t r = ok s_out) :
    ∃ sc s4 s5 occ1 st1, NodeInv w sc occ1 st1 ∧ st1.H = st.H + 1 ∧ st1.T = st.T ∧ ChildOf s sc t d ∧
      Recurse sc s4 t ∧ (∃ au nx sv fchg, u2rs.search.Search.step_pop s4 0#i32 au nx sv fchg = ok s5) ∧
      (∃ au pv, u2rs.search.Search.step_prime_out s5 0#i32 au pv = ok s_out) := by
  have hN' : w.length ≤ maxN% := by omega
  have hR' : st.H + st.T + 2 ≤ w.length := by omega
  have hd6 : Lean42.Spec.dir w st.H < 6 := L42.SP.dir_lt hS.1.2.1 _
  have hdr : 0 ≤ d.val ∧ d.val < 6 := by omega
  have hdn : d.val.toNat = Lean42.Spec.dir w st.H := by omega
  obtain ⟨st1, hst, e1H, e1T, e1E, hG1⟩ := L42.SP.headStep_okA hS hN' hI.good hR' hτ false false false
    (fun h => absurd h (by simp)) (fun h => absurd h (by simp))
  rw [← e1E] at hG1
  obtain ⟨hch, hso, -⟩ := headStep_parts hst
  unfold L42.headCheap at hch
  simp only [Bool.and_eq_true] at hch
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hch
  rw [u2rs.search.Search.step_body] at hok
  obtain ⟨b0, hprune, hok⟩ := ok_bind_inv hok
  have hb0 := prune_true hN hI.rel hI.inv (Or.inl rfl) hdr ht hr hge
    (by show (!(decide (d.val.toNat = _) || decide (d.val.toNat = _))) = true
        rw [hdn]; exact c1)
    (by show geoL occ st 0 d.val.toNat _ = true
        unfold geoL
        simp only [if_true, hdn]
        rw [c2, c3, c4]; rfl)
    (by show startOkL st 0 d.val.toNat = true
        rw [hdn]; exact hso)
    (by rw [hdn]; exact c5)
    (by rintro ⟨h0, h4⟩
        have : st.H = 0 := by omega
        rw [this] at hdn
        exact dir0_ne4 hS hN' (by omega)) hprune
  rw [hb0, if_pos rfl] at hok
  obtain ⟨from_p, hfrom, hok⟩ := ok_bind_inv hok
  obtain ⟨i0, hi0, hok⟩ := ok_bind_inv hok
  obtain ⟨i1, hi1, hok⟩ := ok_bind_inv hok
  obtain ⟨nx, hnx, hok⟩ := ok_bind_inv hok
  obtain ⟨i2, hi2, hok⟩ := ok_bind_inv hok
  obtain ⟨au, hau, hok⟩ := ok_bind_inv hok
  obtain ⟨⟨pv, s1⟩, hpin, hok⟩ := ok_bind_inv hok
  have hpin' := hpin
  have hauN : au.val = d.val.toNat / 2 := by rw [← show IScalar.hcast .Usize i2 = au from Aeneas.Std.Result.ok_injective hau, au_eq hdr hi2]; rfl
  have hnxd : nx.val = from_p.val + Geometry.delta d.val.toNat := by
    have e0 : IScalar.hcast .Usize d = i0 := Aeneas.Std.Result.ok_injective hi0
    subst e0
    have hv : (IScalar.hcast UScalarTy.Usize d).val = d.val.toNat := by
      have hs : lift (IScalar.hcast UScalarTy.Usize d) ⦃ r => r.val = d.val.toNat ⦄ := by step*
      rw [lift] at hs; simpa [WP.spec_ok] using hs
    have e1 := ok_post (Geometry.delta_spec (IScalar.hcast UScalarTy.Usize d) (by omega)) hi1
    rw [hv] at e1
    rw [iadd_inv hnx, e1]
  have hP := fun x sv s2 => U2rs.Plane.planeAt_step (t := t) (sv := sv) (s2 := s2) (H := st1.H) (T := st1.T) hN x
    hI.word.prime (fun _ => hI.cfg.stair) hI.rel hI.good hI.inv.occ_len hI.inv.cinf_len hI.plane hge hdr hauN hr
    (Or.inl ⟨rfl, e1H, e1T, hdn.symm⟩) hfrom hnxd hpin'
  have a3 : Std.Array Std.I32 3#usize := Std.Array.repeat 3#usize 0#i32
  have hP0 := hP s.st ⟨0#i32, 0#i32, 0#usize, 0#i32, a3, a3, a3, 0#i32, 0#i32⟩ s
  have hpv := hP0.1
  have po := hP0.2.1
  change (if pv.ok = true then _ else ok s1) = ok s_out at hok
  rw [if_pos hpv] at hok
  obtain ⟨x, -, hok⟩ := ok_bind_inv hok
  obtain ⟨⟨sv, s2⟩, hpush, hok⟩ := ok_bind_inv hok
  have hPA := (hP x sv s2).2.2 hpush
  have hI1 : NodeCore w { s1 with st := x } occ st := nodeCore_st (nodeCore_planeOnly hI.toNodeCore po) x
  obtain ⟨⟨⟨b, fchg⟩, sc⟩, htests, hok⟩ := ok_bind_inv hok
  obtain ⟨s4, hrec, hok⟩ := ok_bind_inv hok
  obtain ⟨s5, hpop, hok⟩ := ok_bind_inv hok
  have hau' : IScalar.hcast .Usize i2 = au := Aeneas.Std.Result.ok_injective hau
  have hnh := hI.rel.hH; have hnt := hI.rel.hT
  have hfv : from_p.val = (st.hdE : Int) := by
    have := ok_post (step_from_spec s 0#i32 (Or.inl rfl) (by omega) (by omega)) hfrom
    rw [if_pos (show (0#i32 : Std.I32).val = 0 from rfl), hnh, show (60 + (st.H : Int)).toNat = 60 + st.H by omega] at this
    rw [this]; exact hI.rel.hdE_eq
  have hnxv := nx_eq hdr hfv (hdE_ge hI).1 hi0 hi1 hnx
  have hauv : au.val = ax (Lean42.Spec.dir w st.H) := by rw [← hau', au_eq hdr hi2, hdn]
  rw [hdn] at hnxv
  obtain ⟨hb, ⟨st1x, hxH, hxT, hNI⟩, hK, -⟩ := tests_head W hS hN hI1 hτ hge hd hauv hnxv ht hr hends hst hG1 hpush hPA htests
  have P := push_inv _ 0#i32 d t nx au hI1.inv.occ_len hI1.inv.cinf_len hpush
  have X := push_extra _ 0#i32 d t nx au hpush
  have hch : ChildOf s sc t d := by
    have := childOf P.frame X hK
    unfold U2rs.Plane.PlaneOnly at po
    exact ⟨this.1.trans (by rw [po]), this.2.trans (by rw [po]), this.3.trans (by rw [po]), this.4.trans (by rw [po]),
      this.5.trans (by rw [po]), this.6.trans (by rw [po]), this.7.trans (by rw [po])⟩
  refine ⟨sc, s4, s5, _, st1x, hNI, hxH.trans e1H, hxT.trans e1T, hch, ?_, ⟨au, nx, sv, fchg, hpop⟩, ⟨au, pv, hok⟩⟩
  change (if b = true then _ else _) = _ at hrec
  rw [if_pos hb] at hrec
  obtain ⟨i3, hi3, hrec⟩ := ok_bind_inv hrec
  have hi3v := iadd_inv hi3
  unfold Recurse
  by_cases h3 : i3 = sc.split_depth
  · rw [if_pos h3] at hrec
    by_cases hco : sc.collect_on = true
    · rw [if_pos hco] at hrec
      rw [if_pos ⟨by rw [← h3, hi3v]; rfl, hco⟩]; exact hrec
    · rw [if_neg hco] at hrec
      rw [if_neg (fun h => hco h.2)]; exact hrec
  · rw [if_neg h3] at hrec
    rw [if_neg (fun h => h3 (IScalar.eq_of_val_eq (by rw [hi3v, ← h.1]; rfl)))]; exact hrec

set_option maxHeartbeats 1000000 in
/-- `step_body` at the tail letter of `w`: it enters the child node of `w` -/
theorem body_tail (W : WalkFacts) {w : List Nat} {s s_out : Srch} {occ : _root_.Array Bool} {st : L42.St}
    {d t r : Std.I32} (hS : Lean42.Spec.Survive w) (hN : w.length ≤ maxN%) (hτ : Lean42.Spec.TauOK w)
    (hI : NodeInv w s occ st) (hge : st.H + st.T + 2 ≤ w.length)
    (hd : d.val = (L42.rv (Lean42.Spec.dir w (w.length - st.T - 1)) : Int)) (h1 : 1 ≤ st.H + st.T) (ht : t.val = (st.H + st.T : Int))
    (hr : r.val = (w.length - st.H - st.T : Int)) (hends : 2 ≤ st.H + 1 + st.T → 1 ≤ st.H)
    (hok : u2rs.search.Search.step_body s 1#i32 d t r = ok s_out) :
    ∃ sc s4 s5 occ1 st1, NodeInv w sc occ1 st1 ∧ st1.H = st.H ∧ st1.T = st.T + 1 ∧ ChildOf s sc t d ∧
      Recurse sc s4 t ∧ (∃ au nx sv fchg, u2rs.search.Search.step_pop s4 1#i32 au nx sv fchg = ok s5) ∧
      (∃ au pv, u2rs.search.Search.step_prime_out s5 1#i32 au pv = ok s_out) := by
  have hN' : w.length ≤ maxN% := by omega
  have hR' : st.H + st.T + 2 ≤ w.length := by omega
  have he6 : Lean42.Spec.dir w (w.length - st.T - 1) < 6 := L42.SP.dir_lt hS.1.2.1 _
  have hd6 := U2rsLeaf.rv_lt6 _ he6
  have hdr : 0 ≤ d.val ∧ d.val < 6 := by omega
  have hdn : d.val.toNat = L42.rv (Lean42.Spec.dir w (w.length - st.T - 1)) := by omega
  obtain ⟨st1, hst, e1H, e1T, e1E, hG1⟩ := L42.SP.tailStep_okA hS hN' hI.good hR' hτ false false false
    (fun h => absurd h (by simp)) (fun h => absurd h (by simp))
  
  rw [← e1E] at hG1
  obtain ⟨hch, hso, -⟩ := tailStep_parts hst
  unfold L42.tailCheap at hch
  simp only [Bool.and_eq_true] at hch
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hch
  rw [u2rs.search.Search.step_body] at hok
  obtain ⟨b0, hprune, hok⟩ := ok_bind_inv hok
  have hb0 := prune_true hN hI.rel hI.inv (Or.inr rfl) hdr ht hr hge
    (by show (!(decide (L42.rv d.val.toNat = _) || decide (L42.rv d.val.toNat = _))) = true
        rw [hdn, rv_rv]; exact c1)
    (by show geoL occ st 1 d.val.toNat _ = true
        unfold geoL
        rw [if_neg (by decide), if_neg (by decide), hdn]
        dsimp only
        rw [mdist_comm]
        show (!L42.occAt occ (L42.back st.tlE _) && L42.allowed (L42.back st.tlE _) &&
          decide (L42.mdist st.hdE (L42.back st.tlE _) ≤ _)) = true
        rw [c2, c3, c4]; rfl)
    (by show startOkL st 1 (L42.rv d.val.toNat) = true
        rw [hdn, rv_rv]; exact hso)
    (by rw [hdn, axis_rv]; exact c5)
    (by omega) hprune
  rw [hb0, if_pos rfl] at hok
  obtain ⟨from_p, hfrom, hok⟩ := ok_bind_inv hok
  obtain ⟨i0, hi0, hok⟩ := ok_bind_inv hok
  obtain ⟨i1, hi1, hok⟩ := ok_bind_inv hok
  obtain ⟨nx, hnx, hok⟩ := ok_bind_inv hok
  obtain ⟨i2, hi2, hok⟩ := ok_bind_inv hok
  obtain ⟨au, hau, hok⟩ := ok_bind_inv hok
  obtain ⟨⟨pv, s1⟩, hpin, hok⟩ := ok_bind_inv hok
  have hpin' := hpin
  have hauN : au.val = d.val.toNat / 2 := by rw [← show IScalar.hcast .Usize i2 = au from Aeneas.Std.Result.ok_injective hau, au_eq hdr hi2]; rfl
  have hnxd : nx.val = from_p.val + Geometry.delta d.val.toNat := by
    have e0 : IScalar.hcast .Usize d = i0 := Aeneas.Std.Result.ok_injective hi0
    subst e0
    have hv : (IScalar.hcast UScalarTy.Usize d).val = d.val.toNat := by
      have hs : lift (IScalar.hcast UScalarTy.Usize d) ⦃ r => r.val = d.val.toNat ⦄ := by step*
      rw [lift] at hs; simpa [WP.spec_ok] using hs
    have e1 := ok_post (Geometry.delta_spec (IScalar.hcast UScalarTy.Usize d) (by omega)) hi1
    rw [hv] at e1
    rw [iadd_inv hnx, e1]
  have hP := fun x sv s2 => U2rs.Plane.planeAt_step (t := t) (sv := sv) (s2 := s2) (H := st1.H) (T := st1.T) hN x
    hI.word.prime (fun _ => hI.cfg.stair) hI.rel hI.good hI.inv.occ_len hI.inv.cinf_len hI.plane hge hdr hauN hr
    (Or.inr ⟨rfl, e1H, e1T, by rw [hdn]; exact (rv_rv _).symm⟩) hfrom hnxd hpin'
  have a3 : Std.Array Std.I32 3#usize := Std.Array.repeat 3#usize 0#i32
  have hP0 := hP s.st ⟨0#i32, 0#i32, 0#usize, 0#i32, a3, a3, a3, 0#i32, 0#i32⟩ s
  have hpv := hP0.1
  have po := hP0.2.1
  change (if pv.ok = true then _ else ok s1) = ok s_out at hok
  rw [if_pos hpv] at hok
  obtain ⟨x, -, hok⟩ := ok_bind_inv hok
  obtain ⟨⟨sv, s2⟩, hpush, hok⟩ := ok_bind_inv hok
  have hPA := (hP x sv s2).2.2 hpush
  have hI1 : NodeCore w { s1 with st := x } occ st := nodeCore_st (nodeCore_planeOnly hI.toNodeCore po) x
  obtain ⟨⟨⟨b, fchg⟩, sc⟩, htests, hok⟩ := ok_bind_inv hok
  obtain ⟨s4, hrec, hok⟩ := ok_bind_inv hok
  obtain ⟨s5, hpop, hok⟩ := ok_bind_inv hok
  have hau' : IScalar.hcast .Usize i2 = au := Aeneas.Std.Result.ok_injective hau
  have hnh := hI.rel.hH; have hnt := hI.rel.hT
  have hfv : from_p.val = (st.tlE : Int) := by
    have := ok_post (step_from_spec s 1#i32 (Or.inr rfl) (by omega) (by omega)) hfrom
    rw [if_neg (show ¬ (1#i32 : Std.I32).val = 0 by decide), hnt, show (60 - (st.T : Int)).toNat = 60 - st.T by omega] at this
    rw [this]; exact hI.rel.tlE_eq
  have hnxv := nx_eq hdr hfv (hdE_ge hI).2 hi0 hi1 hnx
  have hauv : au.val = ax (Lean42.Spec.dir w (w.length - st.T - 1)) := by rw [← hau', au_eq hdr hi2, hdn, ax_rv]
  have hdx : (d ^^^ 1#i32).val = (Lean42.Spec.dir w (w.length - st.T - 1) : Int) := by
    rw [xor1_rv d hdr.1 (by omega), hdn, rv_rv]
  rw [hdn] at hnxv
  obtain ⟨hb, ⟨st1x, hxH, hxT, hNI⟩, hK, -⟩ := tests_tail W hS hN hI1 hτ hge hdx he6 hdr.1 hauv hnxv ht hr hends hst hG1 hpush hPA htests
  have P := push_inv _ 1#i32 d t nx au hI1.inv.occ_len hI1.inv.cinf_len hpush
  have X := push_extra _ 1#i32 d t nx au hpush
  have hch : ChildOf s sc t d := by
    have := childOf P.frame X hK
    unfold U2rs.Plane.PlaneOnly at po
    exact ⟨this.1.trans (by rw [po]), this.2.trans (by rw [po]), this.3.trans (by rw [po]), this.4.trans (by rw [po]),
      this.5.trans (by rw [po]), this.6.trans (by rw [po]), this.7.trans (by rw [po])⟩
  refine ⟨sc, s4, s5, _, st1x, hNI, hxH.trans e1H, hxT.trans e1T, hch, ?_, ⟨au, nx, sv, fchg, hpop⟩, ⟨au, pv, hok⟩⟩
  change (if b = true then _ else _) = _ at hrec
  rw [if_pos hb] at hrec
  obtain ⟨i3, hi3, hrec⟩ := ok_bind_inv hrec
  have hi3v := iadd_inv hi3
  unfold Recurse
  by_cases h3 : i3 = sc.split_depth
  · rw [if_pos h3] at hrec
    by_cases hco : sc.collect_on = true
    · rw [if_pos hco] at hrec
      rw [if_pos ⟨by rw [← h3, hi3v]; rfl, hco⟩]; exact hrec
    · rw [if_neg hco] at hrec
      rw [if_neg (fun h => hco h.2)]; exact hrec
  · rw [if_neg h3] at hrec
    rw [if_neg (fun h => h3 (IScalar.eq_of_val_eq (by rw [hi3v, ← h.1]; rfl)))]; exact hrec

end U2rs.Refine
