/-
  L42.SP.FaceTest -- the face test of the search (U2 `-face`, lemma F1) does not cut w's own nodes.

  `NoFace w`: w has no face arc (`L42.Face.FaceArc`): no run of vertices in the lowest level whose arc is at
  least 4 longer than the Manhattan distance of its end points.  A word of least length in a knot class
  has `NoFace` (`L42.Face.faceHyp_of`).

  The test `faceFail nx L` of `L42.Search` looks at the new vertex nx and the placed vertices L (the
  newest first).  If it fires, the run from some placed vertex to nx is a face arc of w:
  * a head step: nx = v_{H+1}, L = v_H, v_{H-1}, ..., v_0; entry m is v_{H-m}, m + 1 steps before nx.
  * a tail step: nx = v_{N-T-1}, L = v_{N-T}, ..., v_N; entry m is v_{N-T+m}, m + 1 steps after nx.
  The lowest level of a `Survive` word is z = 0: v_0 = 0 and every other vertex has `LexPos`.  The
  run is not cyclic: it does not pass through v_0 from the tail to the head.
-/
import L42.SP.State
import L42.Face.Arc

namespace L42.SP
open Lean42.Spec L42

/-- w has no face arc -/
def NoFace (w : List Nat) : Prop := ∀ i j, ¬ L42.Face.FaceArc w i j

/-- what `faceBad` finds: an entry m of L, at distance k + m steps from nx, with 4 + mdist <= k + m,
    and all entries up to m at level 0 -/
theorem faceBad_spec (nx : Nat) : ∀ (L : List Nat) (k : Nat), faceBad nx L k = true →
    ∃ m q, L[m]? = some q ∧ 4 + mdist nx q ≤ k + m ∧ ∀ m', m' ≤ m → ∃ q', L[m']? = some q' ∧ cz q' = 0
  | [], k, h => by simp [faceBad] at h
  | q :: L, k, h => by
    unfold faceBad at h
    by_cases hq : (cz q == 0) = true
    · rw [if_pos hq] at h
      have hz : cz q = 0 := by simpa using hq
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact ⟨0, q, rfl, by simpa using h, fun m' hm' => ⟨q, by simp [show m' = 0 by omega], hz⟩⟩
      · obtain ⟨m, q2, h1, h2, h3⟩ := faceBad_spec nx L (k + 1) h
        refine ⟨m + 1, q2, by simpa using h1, by omega, fun m' hm' => ?_⟩
        cases m' with
        | zero => exact ⟨q, rfl, hz⟩
        | succ m'' =>
          obtain ⟨q', e1, e2⟩ := h3 m'' (by omega)
          exact ⟨q', by simpa using e1, e2⟩
    · rw [if_neg hq] at h; exact absurd h (by simp)

section
variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
include hS hN

/-- the lowest level of a `Survive` word is z = 0 -/
theorem vtx_z_nonneg {k : Nat} (hk : k ≤ w.length) : 0 ≤ (vtx w k).z := by
  by_cases h0 : k = 0
  · subst h0; rw [vtx_zero]; simp
  by_cases hn : k = w.length
  · subst hn; rw [hS.1.2.2.1]; simp
  have := hS.2.1 k (by omega) (by omega)
  unfold LexPos at this; omega

theorem cz_vtx {k : Nat} (hk : k ≤ w.length) : cz (Pv w k) = (vtx w k).z := by
  unfold Pv; exact cz_pk (vtx_inB hS hN hk)

/-- at a node of w with two letters missing, the face test of the next head step does not fire -/
theorem face_head {occ : Array Bool} {s : St} (hG : Good w occ s) (hR : s.H + s.T + 2 ≤ w.length)
    (hnf : NoFace w) : faceFail (Pv w (s.H + 1)) s.hp = false := by
  cases hb : faceFail (Pv w (s.H + 1)) s.hp
  · rfl
  exfalso
  unfold faceFail at hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨hz0, hbad⟩ := hb
  obtain ⟨m, q, hq, hd, hall⟩ := faceBad_spec _ _ _ hbad
  rw [hG.hp] at hq hall
  have hq' := hq
  rw [g_hpW] at hq'
  have hmH : m ≤ s.H := by
    exact Decidable.byContradiction fun hc => by rw [if_neg hc] at hq'; exact absurd hq' (by simp)
  rw [if_pos hmH] at hq'
  have hqe : q = Pv w (s.H - m) := (Option.some.inj hq').symm
  subst hqe
  have hlev : ∀ m', m' ≤ m → (vtx w (s.H - m')).z = 0 := by
    intro m' hm'
    obtain ⟨q', e1, e2⟩ := hall m' hm'
    rw [g_hpW, if_pos (by omega)] at e1
    have : q' = Pv w (s.H - m') := (Option.some.inj e1).symm
    rw [this, cz_vtx hS hN (by omega)] at e2
    exact e2
  have hzj : (vtx w (s.H + 1)).z = 0 := by rw [← cz_vtx hS hN (by omega)]; exact hz0
  have hzi := hlev m (Nat.le_refl _)
  refine hnf (s.H - m) (s.H + 1) ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro k hk
    rw [hzi]; exact vtx_z_nonneg hS hN (by omega)
  · intro k hk1 hk2
    rw [hzi]
    by_cases hk : k = s.H + 1
    · subst hk; exact hzj
    · have := hlev (s.H - k) (by omega)
      rwa [show s.H - (s.H - k) = k by omega] at this
  · have := hd
    unfold Pv at this
    rw [mdist_pk (vtx_inB hS hN (by omega)) (vtx_inB hS hN (by omega))] at this
    unfold L42.Face.l1
    omega

/-- at a node of w with two letters missing, the face test of the next tail step does not fire -/
theorem face_tail {occ : Array Bool} {s : St} (hG : Good w occ s) (hR : s.H + s.T + 2 ≤ w.length)
    (hnf : NoFace w) : faceFail (Pv w (w.length - s.T - 1)) s.tp = false := by
  cases hb : faceFail (Pv w (w.length - s.T - 1)) s.tp
  · rfl
  exfalso
  unfold faceFail at hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨hz0, hbad⟩ := hb
  obtain ⟨m, q, hq, hd, hall⟩ := faceBad_spec _ _ _ hbad
  rw [hG.tp] at hq hall
  have hq' := hq
  rw [g_tpW] at hq'
  have hmT : m ≤ s.T := by
    exact Decidable.byContradiction fun hc => by rw [if_neg hc] at hq'; exact absurd hq' (by simp)
  rw [if_pos hmT] at hq'
  have hqe : q = Pv w (w.length - s.T + m) := (Option.some.inj hq').symm
  subst hqe
  have hlev : ∀ m', m' ≤ m → (vtx w (w.length - s.T + m')).z = 0 := by
    intro m' hm'
    obtain ⟨q', e1, e2⟩ := hall m' hm'
    rw [g_tpW, if_pos (by omega)] at e1
    have : q' = Pv w (w.length - s.T + m') := (Option.some.inj e1).symm
    rw [this, cz_vtx hS hN (by omega)] at e2
    exact e2
  have hzi : (vtx w (w.length - s.T - 1)).z = 0 := by rw [← cz_vtx hS hN (by omega)]; exact hz0
  refine hnf (w.length - s.T - 1) (w.length - s.T + m) ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro k hk
    rw [hzi]; exact vtx_z_nonneg hS hN (by omega)
  · intro k hk1 hk2
    rw [hzi]
    by_cases hk : k = w.length - s.T - 1
    · subst hk; exact hzi
    · have := hlev (k - (w.length - s.T)) (by omega)
      rwa [show w.length - s.T + (k - (w.length - s.T)) = k by omega] at this
  · have := hd
    unfold Pv at this
    rw [mdist_pk (vtx_inB hS hN (by omega)) (vtx_inB hS hN (by omega))] at this
    unfold L42.Face.l1
    omega

end

end L42.SP
