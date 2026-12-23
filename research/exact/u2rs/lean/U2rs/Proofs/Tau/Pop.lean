import U2rs.Proofs.Push
import U2rs.Proofs.Basic
import U2rs.Proofs.Masks
/-! # `step_pop` undoes what the tau rule set

`upd_tau` changes `zr4`, `rayidx`, `nhi[2]` and `cdef[2]`.  `step_pop` restores all of them from the values
saved by `step_push`: `zr4`, `rayidx`, `nlo`, `nhi` always, `cdef` when the face test changed it or `zr4`
changed. -/

set_option autoImplicit false
set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs.Tau

/-- the loop of `step_pop` restores `nlo` and `nhi` -/
theorem pop_loop (s : u2rs.search.Search) (sv : u2rs.search.StepSave) :
    u2rs.search.Search.step_pop_loop s sv 0#usize ⦃ r => r.2 = sv ∧
      r.1 = { s with nlo := r.1.nlo, nhi := r.1.nhi } ∧
      ∀ j, j < 3 → r.1.nlo.val[j]! = sv.svlo.val[j]! ∧ r.1.nhi.val[j]! = sv.svhi.val[j]! ⦄ := by
  unfold u2rs.search.Search.step_pop_loop
  apply loop.spec_decr_nat (fun p : u2rs.search.Search × Std.Usize => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ p.1 = { s with nlo := p.1.nlo, nhi := p.1.nhi } ∧
      (∀ j, j < p.2.val → p.1.nlo.val[j]! = sv.svlo.val[j]! ∧ p.1.nhi.val[j]! = sv.svhi.val[j]!))
  · rintro ⟨s1, b⟩ ⟨hb, hs, hinv⟩
    dsimp only at hb hs hinv ⊢
    unfold u2rs.search.Search.step_pop_loop.body
    by_cases hlt : b < 3#usize
    · have hlt' : b.val < 3 := hlt
      simp only [hlt, ite_true]
      have l1 : sv.svlo.val.length = 3 := sv.svlo.property
      have l2 : sv.svhi.val.length = 3 := sv.svhi.property
      have l3 : s1.nlo.val.length = 3 := s1.nlo.property
      have l4 : s1.nhi.val.length = 3 := s1.nhi.property
      step as ⟨i, hi⟩
      step as ⟨a, ha⟩
      step as ⟨i1, hi1⟩
      step as ⟨a1, ha1⟩
      step as ⟨b1, hb1⟩
      have hi' : i = sv.svlo.val[b.val]! := by rw [hi, U2rs.gb _ _ (by omega)]
      have hi1' : i1 = sv.svhi.val[b.val]! := by rw [hi1, U2rs.gb _ _ (by omega)]
      refine ⟨by omega, by rw [hs], fun j hj => ?_, by omega⟩
      rw [ha, ha1, Std.Array.set_val_eq, Std.Array.set_val_eq,
        U2rs.gsetv _ _ _ _ (by omega), U2rs.gsetv _ _ _ _ (by omega)]
      by_cases e : j = b.val
      · subst e
        rw [if_pos rfl, if_pos rfl]; exact ⟨hi', hi1'⟩
      · rw [if_neg e, if_neg e]; exact hinv j (by omega)
    · have hb3 : b.val = 3 := by
        have : ¬ b.val < 3 := fun h => hlt h
        omega
      simp only [hlt, ite_false, WP.spec_ok]
      exact ⟨trivial, hs, fun j hj => hinv j (by omega)⟩
  · exact ⟨by simp, rfl, fun j h => absurd h (by simp)⟩

/-- the fields of the tau rule after `step_pop` -/
structure PopTau (s : u2rs.search.Search) (sv : u2rs.search.StepSave) (fchg : Bool) (r : u2rs.search.Search) :
    Prop where
  zr4 : r.zr4 = sv.szr4
  rayidx : r.rayidx = sv.sray
  nlo : ∀ j, j < 3 → r.nlo.val[j]! = sv.svlo.val[j]!
  nhi : ∀ j, j < 3 → r.nhi.val[j]! = sv.svhi.val[j]!
  cdef : r.cdef = if fchg = true ∨ s.zr4 ≠ sv.szr4 then sv.svcd else s.cdef

theorem step_pop_tau (s : u2rs.search.Search) (side : Std.I32) (au : Std.Usize) (nx : Std.I32)
    (sv : u2rs.search.StepSave) (fchg : Bool) (hau : au.val < 3) (hnx : 0 ≤ nx.val)
    (hocc : nx.val.toNat < s.occ.val.length) (hcinf : nx.val.toNat < s.cinf.val.length)
    (hcnt : -1000 ≤ (s.cnt.val[au.val]!).val) (hnh : -1000 ≤ s.nh.val) (hnt : -1000 ≤ s.nt.val) :
    u2rs.search.Search.step_pop s side au nx sv fchg ⦃ r => PopTau s sv fchg r ⦄ := by
  unfold u2rs.search.Search.step_pop
  refine WP.spec_bind (pop_loop s sv) ?_
  rintro ⟨self1, sv1⟩ ⟨h1, h2, h34⟩
  dsimp only at h1 h2 h34
  subst sv1
  obtain ⟨lo, hi, rfl⟩ : ∃ lo hi, self1 = { s with nlo := lo, nhi := hi } := ⟨_, _, h2⟩
  dsimp only at h34 ⊢
  simp only [Std.uncurry]
  have hcdef : (if fchg then ok sv.svcd else if s.zr4 != sv.szr4 then ok sv.svcd else ok s.cdef) =
      (ok (if fchg = true ∨ s.zr4 ≠ sv.szr4 then sv.svcd else s.cdef) : Result _) := by
    cases fchg
    · by_cases h : s.zr4 = sv.szr4
      · simp [h]
      · simp [h]
    · simp
  rw [hcdef]
  simp only [bind_ok]
  have hl3 : s.cnt.val.length = 3 := s.cnt.property
  have hfa : s.fa.val.length = 3 := s.fa.property
  have hla : s.la.val.length = 3 := s.la.property
  refine WP.spec_bind (hcast_usize nx hnx) (fun i hi => ?_)
  step as ⟨o, back, ho, hback⟩
  · show i.val < s.occ.val.length
    omega
  refine WP.spec_bind (hcast_usize nx hnx) (fun i1 hi1 => ?_)
  step as ⟨i2, back1, hi2, hback1⟩
  · show i1.val < s.cinf.val.length
    omega
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have hi4' : i4.val = (s.cnt.val[au.val]!).val := by rw [hi4, U2rs.gb _ _ (by omega)]
  step as ⟨i5, hi5⟩
  step as ⟨x2, back2, hx2, hback2⟩
  step as ⟨x3, back3, hx3, hback3⟩
  step as ⟨x4, back4, hx4, hback4⟩
  split
  · step as ⟨i6, hi6⟩
    exact ⟨rfl, rfl, fun j hj => (h34 j hj).1, fun j hj => (h34 j hj).2, rfl⟩
  · step as ⟨i6, hi6⟩
    exact ⟨rfl, rfl, fun j hj => (h34 j hj).1, fun j hj => (h34 j hj).2, rfl⟩

end U2rs.Tau
