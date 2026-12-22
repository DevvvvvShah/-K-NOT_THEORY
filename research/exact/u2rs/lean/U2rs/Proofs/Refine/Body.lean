import U2rs.Proofs.Refine.Enter

/-! # `step_body` with the letter of `w`: the call reaches the child node of `w` -/

open Aeneas Aeneas.Std Result

namespace U2rs.Refine
open U2rs

theorem ok_post {α : Type} {e : Result α} {P : α → Prop} {r : α} (hs : e ⦃ x => P x ⦄) (he : e = ok r) : P r := by
  rw [he] at hs; simpa [WP.spec_ok] using hs

theorem prune_true {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {side d t r : Std.I32} {b : Bool}
    (hR : Rel s occ st 48) (hI : Inv s) (hside : side.val = 0 ∨ side.val = 1) (hd : 0 ≤ d.val ∧ d.val < 6)
    (ht : t.val = (st.H + st.T : Int)) (hr : r.val = (48 - st.H - st.T : Int)) (hge : st.H + st.T + 2 ≤ 48)
    (hnf : (!(decide (eOf side.val.toNat d.val.toNat = L42.rv ((lside st side.val.toNat).headD 7)) ||
      decide (eOf side.val.toNat d.val.toNat = L42.rv ((lside st side.val.toNat).getD 1 7)))) = true)
    (hg : geoL occ st side.val.toNat d.val.toNat (48 - st.H - st.T) = true)
    (hs : startOkL st side.val.toNat (eOf side.val.toNat d.val.toNat) = true)
    (hc : L42.cntOk 48 (48 - st.H - st.T - 1) (st.c.inc (Lean42.Spec.axis d.val.toNat)) = true)
    (h4 : ¬ (t.val = 0 ∧ d.val = 4))
    (h : u2rs.search.Search.step_prune s side d t r = ok b) : b = true := by
  unfold u2rs.search.Search.step_prune at h
  obtain ⟨b1, h1, h⟩ := ok_bind_inv h
  have e1 := ok_post (step_nf_ok_spec hR side d t hside hd ht) h1
  rw [hnf] at e1; subst e1
  obtain ⟨b2, h2, h⟩ := ok_bind_inv h
  rw [if_pos rfl] at h2
  have e2 := ok_post (step_geom_ok_spec hR hI side d t r hside hd (by omega) (by omega) (le_refl _)) h2
  rw [show r.val.toNat = 48 - st.H - st.T by omega, hg] at e2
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
  rw [hR.hN, show (r.val - 1).toNat = 48 - st.H - st.T - 1 by omega] at e4
  exact e4.trans hc

/-- the recursive call of `step_body` in the state `sc` with the result `s4` -/
def Recurse (sc s4 : Srch) (t : Std.I32) : Prop :=
  if t.val + 1 = sc.split_depth.val ∧ sc.collect_on = true then u2rs.search.Search.collect_word sc t = ok s4
  else u2rs.search.Search.dfs sc = ok s4

/-- `step_pop` keeps the results -/
theorem pop_out {s4 s5 : Srch} {side nx : Std.I32} {au : Std.Usize} {sv : u2rs.search.StepSave} {fchg : Bool}
    (h : u2rs.search.Search.step_pop s4 side au nx sv fchg = ok s5) : s5.out = s4.out ∧ s5.collected = s4.collected := by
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
      try (have h' := Aeneas.Std.Result.ok_injective h; subst h'; exact ⟨rfl, rfl⟩)))

theorem prime_in_off {s : Srch} {side d from_p r : Std.I32} {au : Std.Usize}
    {pv : u2rs.search.PrimeSave} {s1 : Srch} (hp : s.c.prime = false)
    (h : u2rs.search.Search.step_prime_in s side d au from_p r = ok (pv, s1)) : pv.ok = true ∧ s1 = s := by
  unfold u2rs.search.Search.step_prime_in at h
  simp only [hp, Bool.false_eq_true, ite_false, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem prime_out_out {s s' : Srch} {side : Std.I32} {au : Std.Usize} {pv : u2rs.search.PrimeSave}
    (hp : s.c.prime = false) (h : u2rs.search.Search.step_prime_out s side au pv = ok s') : s' = s := by
  unfold u2rs.search.Search.step_prime_out at h
  simp only [hp, Bool.false_eq_true, ite_false, bind_ok] at h
  replace h : (if s.c.prime = true then _ else ok s) = ok s' := h
  rw [if_neg (by simp [hp])] at h
  exact (Aeneas.Std.Result.ok_injective h).symm

end U2rs.Refine
