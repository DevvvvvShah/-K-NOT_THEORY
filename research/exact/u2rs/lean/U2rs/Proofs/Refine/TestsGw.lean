import U2rs.Proofs.Refine.TourWGen
import U2rs.Proofs.Refine.Tree
import U2rs.Proofs.Refine.Rows2
import U2rs.Proofs.Refine.PreGen
import U2rs.Proofs.Sat
import U2rs.Proofs.Plane.Undo

/-! # The walk memory across the tests of a step, from any state

`tests_gw`: with the campaign options `step_tests` keeps the walk memory reachable and the witness rows of the other
depths, on every state (also on those that Rust visits and L42 does not). -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Refine
open U2rs U2rs.Main

/-- `step_w3inc` only sets the candidate and a counter -/
theorem w3inc_any {s : Srch} {side d t nx : Std.I32} {b : Bool} {s' : Srch}
    (h : u2rs.search.Search.step_w3inc s side d t nx = ok (b, s')) :
    ∃ r o l u x, s' = { s with
      st := x, gw := { s.gw with cand_row := r, cand_off := o, cand_len := l, cand_t := u } } := by
  have triv : ∃ r o l u x, s = { s with st := x, gw := { s.gw with cand_row := r, cand_off := o, cand_len := l, cand_t := u } } :=
    ⟨s.gw.cand_row, s.gw.cand_off, s.gw.cand_len, s.gw.cand_t, s.st, rfl⟩
  have fin : ∀ {x : Bool × Srch}, ok x = ok (b, s') → x.2 = s' := by
    intro x hx; have := Aeneas.Std.Result.ok_injective hx; rw [this]
  unfold u2rs.search.Search.step_w3inc at h
  split at h
  · obtain ⟨i, -, h⟩ := ok_bind_inv h
    obtain ⟨b0, -, h⟩ := ok_bind_inv h
    split at h
    · obtain ⟨tu, -, h⟩ := ok_bind_inv h
      split at h
      · obtain ⟨i1, -, h⟩ := ok_bind_inv h
        obtain ⟨i2, -, h⟩ := ok_bind_inv h
        obtain ⟨i3, -, h⟩ := ok_bind_inv h
        split at h
        · obtain ⟨i4, -, h⟩ := ok_bind_inv h
          rw [← fin h]; exact ⟨s.gw.cand_row, s.gw.cand_off, s.gw.cand_len, s.gw.cand_t, _, rfl⟩
        · obtain ⟨i4, -, h⟩ := ok_bind_inv h
          split at h
          · obtain ⟨a, -, h⟩ := ok_bind_inv h
            obtain ⟨i5, -, h⟩ := ok_bind_inv h
            split at h
            · obtain ⟨i6, -, h⟩ := ok_bind_inv h
              obtain ⟨i7, -, h⟩ := ok_bind_inv h
              rw [← fin h]; exact ⟨_, _, _, _, s.st, rfl⟩
            · rw [← fin h]; exact triv
          · rw [← fin h]; exact triv
      · obtain ⟨i1, -, h⟩ := ok_bind_inv h
        split at h
        · obtain ⟨a, -, h⟩ := ok_bind_inv h
          obtain ⟨i2, -, h⟩ := ok_bind_inv h
          obtain ⟨i3, -, h⟩ := ok_bind_inv h
          obtain ⟨i4, -, h⟩ := ok_bind_inv h
          split at h
          · obtain ⟨i5, -, h⟩ := ok_bind_inv h
            obtain ⟨i6, -, h⟩ := ok_bind_inv h
            rw [← fin h]; exact ⟨_, _, _, _, s.st, rfl⟩
          · rw [← fin h]; exact triv
        · rw [← fin h]; exact triv
    · rw [← fin h]; exact triv
  · rw [← fin h]; exact triv

/-- `step_tests` of the campaign from any state: cut after `step_w3inc`, or the result of `update2` -/
theorem tests_any {s : Srch} {side d t r nx : Std.I32} {sv : u2rs.search.StepSave}
    {b fchg : Bool} {s' : Srch} (hc : Opts s.c)
    (h : u2rs.search.Search.step_tests s side d t r nx sv = ok ((b, fchg), s')) :
    ∃ nlo nhi cdef q o l u x sC, sC = { s with
        nlo := nlo, nhi := nhi, cdef := cdef, st := x, gw := { s.gw with cand_row := q, cand_off := o, cand_len := l, cand_t := u } } ∧
      (fchg = false → cdef = s.cdef) ∧
      ((b = false ∧ s' = sC) ∨
       ∃ r1, u2rs.search.Search.update2 sC side sv.li nx sv.ofa sv.ola r1 = ok (b, s')) := by
  unfold u2rs.search.Search.step_tests at h
  obtain ⟨x0, hx0, h⟩ := ok_bind_inv h
  obtain ⟨nlo, nhi, cdef, hfr, hcd⟩ := U2rs.Plane.face_frame_any hx0
  obtain ⟨⟨o0, ch⟩, s0⟩ := x0
  change s0 = _ at hfr
  change ch = false → cdef = s.cdef at hcd
  subst hfr
  cases o0 with
  | false =>
    simp only [Bool.false_eq_true, ite_false, bind_ok, Std.uncurry_apply_pair] at h
    have h' := Aeneas.Std.Result.ok_injective h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    exact ⟨nlo, nhi, cdef, s.gw.cand_row, s.gw.cand_off, s.gw.cand_len, s.gw.cand_t, s.st, s', by rw [← h3],
      fun h => hcd (h2.trans h), Or.inl ⟨h1.symm, rfl⟩⟩
  | true =>
  dsimp only at h
  obtain ⟨x1, hx1, h⟩ := ok_bind_inv h
  change (if true = true then _ else _) = _ at hx1
  rw [if_pos rfl] at hx1
  obtain ⟨⟨b3, s3⟩, hx2, hx1⟩ := ok_bind_inv hx1
  obtain ⟨q, o, l, u, x, e3⟩ := w3inc_any hx2
  have hx1' := Aeneas.Std.Result.ok_injective hx1
  rw [← hx1'] at h
  obtain ⟨x3, hx3, hh⟩ := ok_bind_inv h
  have hc3 : s3.c = s.c := by rw [e3]
  cases b3 with
  | false =>
    rw [if_neg (by decide)] at hx3
    rw [← Aeneas.Std.Result.ok_injective hx3] at hh
    change (if false = true then _ else ok ((false, ch), s3)) = ok ((b, fchg), s') at hh
    rw [if_neg (by decide)] at hh
    have h' := Aeneas.Std.Result.ok_injective hh
    simp only [Prod.mk.injEq] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    exact ⟨nlo, nhi, cdef, q, o, l, u, x, s3, e3, fun h => hcd (h2.trans h), Or.inl ⟨h1.symm, h3.symm⟩⟩
  | true =>
    rw [if_pos rfl] at hx3
    obtain ⟨b4, hx4, hx3⟩ := ok_bind_inv hx3
    cases b4 with
    | false =>
      rw [← Aeneas.Std.Result.ok_injective hx3] at hh
      change (if false = true then _ else ok ((false, ch), s3)) = ok ((b, fchg), s') at hh
      rw [if_neg (by decide)] at hh
      have h' := Aeneas.Std.Result.ok_injective hh
      simp only [Prod.mk.injEq] at h'
      obtain ⟨⟨h1, h2⟩, h3⟩ := h'
      exact ⟨nlo, nhi, cdef, q, o, l, u, x, s3, e3, fun h => hcd (h2.trans h), Or.inl ⟨h1.symm, h3.symm⟩⟩
    | true =>
    rw [← Aeneas.Std.Result.ok_injective hx3] at hh
    change (if true = true then _ else ok ((true, ch), s3)) = ok ((b, fchg), s') at hh
    rw [if_pos rfl] at hh
    obtain ⟨i, -, hh⟩ := ok_bind_inv hh
    obtain ⟨r1, -, hh⟩ := ok_bind_inv hh
    obtain ⟨⟨b5, s5⟩, hu, hh⟩ := ok_bind_inv hh
    have h' := Aeneas.Std.Result.ok_injective hh
    simp only [Prod.mk.injEq] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    rw [h1, h3] at hu
    exact ⟨nlo, nhi, cdef, q, o, l, u, _, _, by rw [e3], fun h => hcd (h2.trans h), Or.inr ⟨r1, hu⟩⟩

theorem pre_any {s : Srch} {nx : Std.I32} {t : Std.Usize} {a v nn} (h0 : 0 ≤ s.nh.val) (h1 : 0 ≤ s.nt.val)
    (h : upd2Pre s nx = ok (t, a, v, nn)) :
    (t.val : Int) = s.nh.val + s.nt.val ∧ a = s.gw.wi_ok.set t false := by
  unfold upd2Pre at h
  obtain ⟨i, hi, h⟩ := ok_bind_inv h
  obtain ⟨t', ht, h⟩ := ok_bind_inv h
  obtain ⟨a', ha, h⟩ := ok_bind_inv h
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
  obtain ⟨⟨v', nn'⟩, -, h⟩ := ok_bind_inv h
  have h' := Aeneas.Std.Result.ok_injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨e1, e2, -⟩ := h'
  have hv := iadd_inv hi
  have hs : lift (IScalar.hcast UScalarTy.Usize i) ⦃ r => (r.val : Int) = i.val ⦄ := by step*
  have := ok_post hs ht
  rw [← e1, ← e2]
  exact ⟨by rw [← hv]; exact this, (arr_update_inv ha).2⟩

/-- the fields that the parts of `update2` before the walk keep -/
def PreKeep (s s' : Srch) : Prop :=
  (s'.c, s'.cinf, s'.cobl, s'.nh, s'.nt, s'.gw) = (s.c, s.cinf, s.cobl, s.nh, s.nt, s.gw)

theorem preKeep_cl (s : Srch) : Pre.Cl (PreKeep s) := by
  intro a b ha hb
  unfold Pre.H at hb
  unfold PreKeep at ha ⊢
  simp only [Prod.mk.injEq] at ha hb ⊢
  obtain ⟨b1, -, -, b2, bc, -, -, b3, b4, h⟩ := hb
  refine ⟨b1.trans ha.1, b2.trans ha.2.1, bc.trans ha.2.2.1, b3.trans ha.2.2.2.1, b4.trans ha.2.2.2.2.1, ?_⟩
  have : b.gw = a.gw := by tauto
  exact this.trans ha.2.2.2.2.2

theorem aot_keep {s0 x y : Srch} {t nn : Std.Usize} {b : Bool} (h : PreKeep s0 x)
    (hh : u2rs.search.Search.aot_ok x t nn = ok (b, y)) : PreKeep s0 y :=
  (Pre.aot_ok_k (preKeep_cl s0) x t nn h _ hh).2

theorem curtain_keep {s0 x y : Srch} {side li ofa ola e : Std.I32} {t nn : Std.Usize} {b : Bool × Std.Usize} (h : PreKeep s0 x)
    (hh : u2rs.search.Search.upd_curtain x side li ofa ola t nn e = ok (b, y)) : PreKeep s0 y :=
  (Pre.upd_curtain_k (preKeep_cl s0) x _ _ _ _ _ _ _ h _ hh).2

/-- the tail of `update2` from any state: the walk memory is kept, or it is what one walk leaves -/
theorem tail_any {s4 s' : Srch} {t nn4 : Std.Usize} {r1 : Std.I32} {b : Bool} (hc : Opts s4.c)
    (h : upd2Tail0 s4 t nn4 r1 = ok (b, s')) :
    s'.gw = s4.gw ∨ ∃ s5 bb, PreKeep s4 s5 ∧ u2rs.gw3.Search.gwalk3 s5 r1 t nn4 = ok (bb, s') := by
  unfold upd2Tail0 at h
  obtain ⟨a1, -, h⟩ := ok_bind_inv h
  obtain ⟨y, -, h⟩ := ok_bind_inv h
  cases y with
  | false =>
    rw [if_neg (by decide)] at h
    have h' := Aeneas.Std.Result.ok_injective h
    rw [Prod.mk.injEq] at h'
    left; rw [← h'.2]
  | true =>
    rw [if_pos rfl, if_pos hc.aot] at h
    obtain ⟨⟨b1, s5⟩, h5, h⟩ := ok_bind_inv h
    have hk : PreKeep s4 s5 := aot_keep (by exact rfl) h5
    have hk' := hk
    unfold PreKeep at hk'
    simp only [Prod.mk.injEq] at hk'
    obtain ⟨k1, k2, kc, k3, k4, k5⟩ := hk'
    have hc5 : Opts s5.c := by rw [k1]; exact hc
    change (if b1 = true then _ else ok (false, s5)) = _ at h
    cases b1 with
    | false =>
      rw [if_neg (by decide)] at h
      have h' := Aeneas.Std.Result.ok_injective h
      rw [Prod.mk.injEq] at h'
      left; rw [← h'.2]; exact k5
    | true =>
      rw [if_pos rfl] at h
      obtain ⟨⟨x, back⟩, -, h⟩ := ok_bind_inv h
      have walk : ∀ sT : Srch, PreKeep s4 sT → sT.c = s4.c →
          (if sT.c.walk = true then (if r1 >= sT.c.walk_lo then (if r1 <= sT.c.walk_hi then (do
              let (b3, s8) ← u2rs.gw3.Search.gwalk3 sT r1 t nn4
              if b3 then ok (false, s8) else ok (true, s8)) else ok (true, sT)) else ok (true, sT))
            else ok (true, sT)) = ok (b, s') →
          s'.gw = s4.gw ∨ ∃ s5 bb, PreKeep s4 s5 ∧ u2rs.gw3.Search.gwalk3 s5 r1 t nn4 = ok (bb, s') := by
        intro sT kp kc h
        have kg : sT.gw = s4.gw := by
          unfold PreKeep at kp
          simp only [Prod.mk.injEq] at kp
          exact kp.2.2.2.2.2
        rw [if_pos (by rw [kc]; exact hc.walk)] at h
        by_cases hlo : r1 ≥ sT.c.walk_lo
        · rw [if_pos hlo] at h
          by_cases hhi : r1 ≤ sT.c.walk_hi
          · rw [if_pos hhi] at h
            obtain ⟨⟨b2, s6⟩, hg, h⟩ := ok_bind_inv h
            right
            have e : s6 = s' := by
              change (if b2 = true then ok (false, s6) else ok (true, s6)) = _ at h
              split at h <;> (have h' := Aeneas.Std.Result.ok_injective h; rw [Prod.mk.injEq] at h'; exact h'.2)
            rw [e] at hg
            exact ⟨sT, b2, kp, hg⟩
          · rw [if_neg hhi] at h
            have h' := Aeneas.Std.Result.ok_injective h
            rw [Prod.mk.injEq] at h'
            left; rw [← h'.2]; exact kg
        · rw [if_neg hlo] at h
          have h' := Aeneas.Std.Result.ok_injective h
          rw [Prod.mk.injEq] at h'
          left; rw [← h'.2]; exact kg
      have c5' : s5.c = s4.c := k1
      have direct := walk { s5 with nwit := back 0#usize } (by exact hk) c5'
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
            left; rw [← h'.2, e7]; exact k5
          | true =>
            change (if true = true then _ else _) = _ at h
            rw [if_pos rfl] at h
            refine walk s7 ?_ ?_ h
            all_goals rw [e7]
            exacts [hk, c5']
        · rw [if_neg h2] at h
          exact direct h
      · rw [if_neg ht] at h
        exact direct h

end U2rs.Refine
