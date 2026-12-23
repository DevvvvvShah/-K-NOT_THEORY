import U2rs.Proofs.Nf
/-! # (c2) `step_start_ok` against the DMON4 test of `headStep` / `tailStep` -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs

/-- the DMON4 test (the first letter `w_0` against the last letter `w_{n-1}`) of `headStep` (`side = 0`, `e` = the
letter) and `tailStep` (`side = 1`, `e` = the stored letter): true when the step goes on -/
def startOkL (st : L42.St) (side e : Nat) : Bool :=
  if side = 0 then !(decide (st.H = 0) && decide (1 ≤ st.T) && !decide (e < L42.rv (st.td.getLast?.getD 0)))
  else !(decide (st.T = 0) && decide (1 ≤ st.H) && !decide (st.hd.getLast?.getD 0 < L42.rv e))

theorem getLast_getD (l : List Nat) (n : Nat) (h : l.length = n) (h1 : 1 ≤ n) :
    l.getLast?.getD 0 = l[n - 1]! := by
  rw [gb _ _ (by omega)]
  simp [List.getLast?_eq_getElem?, h, List.getElem?_eq_getElem (show n - 1 < l.length by omega)]

theorem rv_rv (n : Nat) : L42.rv (L42.rv n) = n := by unfold L42.rv; split <;> split <;> omega

theorem step_start_ok_spec {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N)
    (side d : Std.I32) (hside : side.val = 0 ∨ side.val = 1) (hd : 0 ≤ d.val ∧ d.val < 6) :
    u2rs.search.Search.step_start_ok s side d
      ⦃ b => b = startOkL st side.val.toNat (eOf side.val.toNat d.val.toNat) ⦄ := by
  unfold u2rs.search.Search.step_start_ok
  have hH := h.hH
  have hT := h.hT
  have hHT := h.hHT
  rcases hside with hs | hs
  · have hs' : side = 0#i32 := by scalar_tac
    subst hs'
    simp only [show (0#i32 = 1#i32) = False by decide, ite_false, ite_true]
    simp only [hs, Int.toNat_zero, startOkL, eOf, ite_true, show (0 = 1) = False by decide, ite_false]
    by_cases hH0 : st.H = 0
    · by_cases hT1 : 1 ≤ st.T
      · have c0 : s.nh = 0#i32 := by scalar_tac
        have c1 : s.nt ≥ 1#i32 := by scalar_tac
        simp only [c0, c1, ite_true]
        let* ⟨a, ha⟩ ← lt_spec s (-1)#i32 (by scalar_tac)
        have ha' : a.val = (st.td[st.T - 1]! : Int) := by
          rw [ha]
          have := h.td 1 (le_refl _) hT1
          simpa using this
        have hsm : st.td[st.T - 1]! < 6 := by
          rw [gb _ _ (by have := h.td_len; omega)]; exact h.td_small _ (List.getElem_mem _)
        let* ⟨a1, ha1⟩ ← xor1_step a (by omega)
        rw [getLast_getD _ _ h.td_len hT1]
        have ea : a.val.toNat = st.td[st.T - 1]! := by omega
        rw [ea] at ha1
        generalize st.td[st.T - 1]! = x0 at *
        clear h
        split <;> step* <;> simp only [hH0, hT1, decide_true, Bool.true_and, Bool.not_not, decide_eq_true_eq] <;>
          first | exact rfl | skip
        all_goals first
          | (symm; rw [decide_eq_true_iff]; simp only [gt_iff_lt, IScalar.lt_equiv] at *; omega)
          | (symm; rw [decide_eq_false_iff_not]; simp only [gt_iff_lt, IScalar.lt_equiv, not_lt] at *; omega)
      · have c1 : ¬ s.nt ≥ 1#i32 := by scalar_tac
        have c0 : s.nh = 0#i32 := by scalar_tac
        simp only [c0, c1, ite_true, ite_false]
        step*
    · have c0 : ¬ s.nh = 0#i32 := by scalar_tac
      simp only [c0, ite_false]
      step*
  · have hs' : side = 1#i32 := by scalar_tac
    subst hs'
    simp only [show (1#i32 = 0#i32) = False by decide, show (1#i32 = 1#i32) = True by decide, ite_false, ite_true]
    simp only [hs, Int.toNat_one, startOkL, eOf, ite_true, show (1 = 0) = False by decide, ite_false]
    simp only [rv_rv]
    by_cases hT0 : st.T = 0
    · by_cases hH1 : 1 ≤ st.H
      · have c0 : s.nt = 0#i32 := by scalar_tac
        have c1 : s.nh ≥ 1#i32 := by scalar_tac
        step*
        all_goals
          have ha' : i.val = (st.hd[st.H - 1]! : Int) := by
            rw [i_post]
            have := h.hd 0 (by omega)
            simpa using this
          rw [getLast_getD _ _ h.hd_len hH1]
          generalize st.hd[st.H - 1]! = x0 at *
          clear h
          simp only [hT0, hH1, decide_true, Bool.true_and, Bool.not_not]
          first
            | (symm; rw [decide_eq_true_iff]; simp only [gt_iff_lt, IScalar.lt_equiv] at *; omega)
            | (symm; rw [decide_eq_false_iff_not]; simp only [gt_iff_lt, IScalar.lt_equiv, not_lt] at *; omega)
      · have c1 : ¬ s.nh ≥ 1#i32 := by scalar_tac
        have c0 : s.nt = 0#i32 := by scalar_tac
        step*
        all_goals simp [hT0, hH1]
    · have c0 : ¬ s.nt = 0#i32 := by scalar_tac
      step*
      all_goals simp [hT0]

end U2rs
