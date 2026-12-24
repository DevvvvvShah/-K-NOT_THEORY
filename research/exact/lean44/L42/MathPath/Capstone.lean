/-
  The lower bound with its mathematical hypotheses replaced by theorems.  What is left as input: finite computations
  (`CompCert2`, `refCheck`) and, only for lengths searched with the plane test, that the target knot is prime.
-/
import L42.MathPath.Defs

namespace Lean42.MathPath
open Lean42 Lean42.Spec Lean42.LemmaM L42 L42.Col L42.SP

theorem sepW_sound6 (T : List ℕ → Prop) (t : Target) (hTop : TopHypQ6 T t) (w : List ℕ) (hw : T w)
    (h : sepW t w = true) : False := by
  obtain ⟨qa, hqa, h1⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨D, hDm, hD⟩ := List.any_eq_true.1 h1.2
  have h2 : sepCheck qa.1 qa.2 w = true := h1.2
  have h3 : ∃ cs, L42.Col.diagram D w = some cs ∧ colCount qa.1 cs ∉ qa.2 := by
    unfold sepCheckD at hD
    split at hD
    · simp at hD
    · rename_i cs hcs
      refine ⟨cs, hcs, ?_⟩
      split at hD
      · simp at hD
      · rename_i v hv
        rw [countCert_sound qa.1 cs v h1.1 hv]
        simpa using hD
  obtain ⟨cs, hcs, hnot⟩ := h3
  exact hnot (hTop qa hqa D hDm w cs hw hcs)

theorem no_short6 (T : List ℕ → Prop) (hT : KnotClass T) (t : Target) (hL : t.L ≤ maxL%)
    (hTop : TopHypQ6 T t) (rc : RunCfg) (hpos : ∀ n, 0 < rc.parts n) (hComp : CompCert2 t rc)
    (hPl : ∀ n, n < t.L → rc.plane n = true → PlaneHyp T) :
    ∀ w, T w → t.L ≤ w.length := by
  intro w0 h0
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨w, hTw, hle, hmin, h4 | ⟨hS, hτ⟩⟩ := exists_survivor2 T hT w0 h0
  · have hp := hT.polygon w hTw
    have hmem : w ∈ allVecs 4 6 := (mem_allVecs 6 4 w).2 ⟨h4, hp.2.1⟩
    have := List.all_eq_true.1 hComp.1 w hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with h | h
    · exact absurd (decide_eq_true hp) (by rw [h]; simp)
    · exact sepW_sound6 T t hTop w hTw h
  · have hp := hS.1
    have heven := isPolygon_length_even w hp
    have hN : w.length ≤ maxN% := by omega
    have hnf : NoFace w := fun i j hf => by
      obtain ⟨u, huT, hlt⟩ := L42.Face.faceHyp_of hT w i j hTw hf
      exact absurd (hmin u huT) (by omega)
    obtain ⟨r, hr, hmem⟩ := search_complete hS hN hτ
      (cfgOf w.length (rc.split w.length) (rc.parts w.length) 0 (rc.lo w.length) (rc.hi w.length) rc.lim
        (rc.plane w.length) (rc.aotp w.length) (rc.face w.length))
      (hpos _) rfl (gwSound hS hN rc.lim) (fun h => hPl w.length (by omega) h w hTw hmin)
      (fun _ => hnf)
    exact sepW_sound6 T t hTop w hTw (hComp.2 w.length hp.1 (by omega) heven r hr w hmem)

/-- **The lower bound.** `w0` is a reference polygon of the knot. -/
theorem lower_bound (hC : ColourStmt) (hP : PlaneStmt) (t : Target) (w0 : List ℕ) (hw0 : IsPolygon w0) (hL : t.L ≤ maxL%)
    (href : ∀ qa ∈ t.qs, LQValid qa.1 ∧ refCheck qa.1 qa.2 w0 = true ∧ ∀ v ∈ qa.2, qa.1.p ^ qa.1.k < v)
    (rc : RunCfg) (hpos : ∀ n, 0 < rc.parts n) (hComp : CompCert2 t rc)
    (hprime : ∀ n, n < t.L → rc.plane n = true → PlanePrime (wpoly w0)) :
    ∀ w, KnotType (wpoly w0) w → t.L ≤ w.length :=
  no_short6 _ (knotClass _) t hL (hC t w0 hw0 href) rc hpos hComp fun n h1 h2 => hP _ (hprime n h1 h2)

end Lean42.MathPath
