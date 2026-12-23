import U2rs.Proofs.Travel.HK
import U2rs.Proofs.Travel.TravelMath
import L42.NF.Basic
/-! # The points of `tour_ok` at the node of a representative word: a short spanning tree and a short route -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open Lean42 Lean42.Spec L42 L42.SP

namespace U2rs.Travel

/-- the walk of the gap, from `v_H` -/
theorem gap_uwalk {w : List Nat} (hp : IsPolygon w) {H T : Nat} (hH : H + T ≤ w.length) :
    UWalk (fun i => vtx w (H + i)) (w.length - T - H) := by
  intro t ht
  have hlt : H + t < w.length := by omega
  have e : H + (t + 1) = (H + t) + 1 := by omega
  have d6 : dir w (H + t) < 6 := by
    unfold dir
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hp.2.1 _ (List.getElem_mem hlt)
  dsimp only
  rw [e, vtx_succ w (H + t) hlt]
  unfold dist1
  simp only [V3.add_x, V3.add_y, V3.add_z]
  have : ∀ d < 6, |(unit d).x| + |(unit d).y| + |(unit d).z| ≤ 1 := by decide
  simpa using this _ d6

theorem perm_map_inv {α : Type} [DecidableEq α] (p : ℕ → α) : ∀ (S : List α) (L : List ℕ), S.Perm (L.map p) →
    ∃ l : List ℕ, l.Perm L ∧ S = l.map p := by
  intro S
  induction S with
  | nil =>
    intro L h
    have : L = [] := by simpa using h.symm.eq_nil
    exact ⟨[], by rw [this], rfl⟩
  | cons a S ih =>
    intro L h
    have ha : a ∈ L.map p := h.mem_iff.1 (List.mem_cons_self)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    have h2 : (L.map p).Perm (p i :: (L.erase i).map p) := (List.perm_cons_erase hi).map p
    obtain ⟨l, hl, e⟩ := ih (L.erase i) (List.Perm.cons_inv (h.trans h2))
    exact ⟨i :: l, (hl.cons i).trans (List.perm_cons_erase hi).symm, by rw [e]; rfl⟩

theorem pathLen_chain (p : ℕ → V3) (b : V3) (e : ℕ → ℕ → ℤ) : ∀ (l : List ℕ), l ≠ [] →
    (∀ i ∈ l, ∀ j ∈ l, e i j = dist1 (p i) (p j)) →
    pathLen (l.map p ++ [b]) = chain e l + dist1 (p (lst l)) b
  | [], h, _ => absurd rfl h
  | [a], _, _ => by simp [pathLen, chain, lst]
  | a :: c :: r, _, h => by
    have ih := pathLen_chain p b e (c :: r) (by simp)
      (fun i hi j hj => h i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
    have el : lst (a :: c :: r) = lst (c :: r) := by simp [lst]
    simp only [List.map_cons, List.cons_append, pathLen, chain] at ih ⊢
    rw [ih, el, h a (by simp) c (by simp)]
    ring

/-- the `np2 = 2 + k` scratch points are vertices of the gap: the head end, the tail end, then the sites -/
structure GapPts (s : Srch) (w : List Nat) (H T k : Nat) (τ : ℕ → ℕ) : Prop where
  p0 : pt s 0 = Pv w H
  p1 : pt s 1 = Pv w (w.length - T)
  ps : ∀ j < k, H ≤ τ j ∧ τ j ≤ w.length - T ∧ pt s (2 + j) = Pv w (τ j)

section
variable {s : Srch} {w : List Nat} {H T k : Nat} {τ : ℕ → ℕ} (hN : TNode s w H T)
include hN

theorem mdist_Pv {a b : Nat} (ha : a ≤ w.length) (hb : b ≤ w.length) :
    (L42.mdist (Pv w a) (Pv w b) : ℤ) = dist1 (vtx w a) (vtx w b) := by
  unfold Pv
  rw [mdist_pk (hN.inB ha) (hN.inB hb)]
  unfold dist1
  push_cast
  simp only [Int.natCast_natAbs]

/-- a spanning tree of the points no longer than the gap -/
theorem gap_spans (g : GapPts s w H T k τ) :
    ∃ par, Spans (k + 1) par ∧ W (dp s) (k + 1) par ≤ (w.length - T - H : ℕ) := by
  have hgap := hN.gap
  -- the time of every point
  let tm : ℕ → ℕ := fun i => if i = 0 then H else if i = 1 then w.length - T else τ (i - 2)
  have tm_ok : ∀ i ≤ k + 1, H ≤ tm i ∧ tm i ≤ w.length - T ∧ pt s i = Pv w (tm i) := by
    intro i hi
    by_cases h0 : i = 0
    · simp only [tm, if_pos h0]; rw [h0]; exact ⟨le_refl _, by omega, g.p0⟩
    by_cases h1 : i = 1
    · simp only [tm, if_neg h0, if_pos h1]; rw [h1]; exact ⟨by omega, le_refl _, g.p1⟩
    simp only [tm, if_neg h0, if_neg h1]
    have := g.ps (i - 2) (by omega)
    rw [show 2 + (i - 2) = i by omega] at this
    exact this
  obtain ⟨par, h1, h2⟩ := tree (fun i => vtx w (H + i)) (w.length - T - H) (k + 1) (fun i => vtx w (tm i))
    (gap_uwalk hN.surv.1 (by omega))
    (fun i hi => by
      have := tm_ok i hi
      exact ⟨tm i - H, by omega, by show vtx w (H + (tm i - H)) = vtx w (tm i); rw [show H + (tm i - H) = tm i by omega]⟩)
  refine ⟨par, h1, ?_⟩
  refine le_trans (le_of_eq ?_) h2
  have dpd : ∀ i ≤ k + 1, ∀ j ≤ k + 1, dp s i j = dist1 (vtx w (tm i)) (vtx w (tm j)) := by
    intro i hi j hj
    have a := tm_ok i hi
    have b := tm_ok j hj
    unfold dp
    rw [a.2.2, b.2.2, mdist_Pv hN (by omega) (by omega)]
  unfold W treeLen
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  exact dpd (i + 1) (by omega) _ (h1 (i + 1) (by omega) (by omega)).1

/-- a route through the sites, from `v_H` to the tail end, no longer than the gap -/
theorem gap_route (g : GapPts s w H T k τ) (hk : 1 ≤ k) (fr : ℕ → ℤ) (hfr : ∀ i < k, fr i = dp s 0 (2 + i)) :
    ∃ l : List ℕ, l.Nodup ∧ (∀ a, a ∈ l ↔ a < k) ∧
      cost fr (fun i j => dp s (2 + i) (2 + j)) l + (L42.mdist (pt s (2 + lst l)) (Pv w (w.length - T)) : ℤ)
        ≤ (w.length - T - H : ℕ) := by
  have hgap := hN.gap
  let p : ℕ → V3 := fun j => vtx w (τ j)
  obtain ⟨S', hp, hl⟩ := route (fun i => vtx w (H + i)) (w.length - T - H) ((List.range k).map p)
    (gap_uwalk hN.surv.1 (by omega))
    (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      have := g.ps j (List.mem_range.1 hj)
      exact ⟨τ j - H, by omega, by show vtx w (H + (τ j - H)) = vtx w (τ j); rw [show H + (τ j - H) = τ j by omega]⟩)
  obtain ⟨l, lp, rfl⟩ := perm_map_inv p S' (List.range k) hp
  have mem : ∀ a, a ∈ l ↔ a < k := fun a => by rw [lp.mem_iff, List.mem_range]
  have lne : l ≠ [] := by
    intro c
    have := (mem 0).2 (by omega)
    rw [c] at this
    cases this
  refine ⟨l, lp.nodup_iff.2 List.nodup_range, mem, ?_⟩
  have dps : ∀ i < k, ∀ j < k, dp s (2 + i) (2 + j) = dist1 (p i) (p j) := by
    intro i hi j hj
    have a := g.ps i hi
    have b := g.ps j hj
    unfold dp
    rw [a.2.2, b.2.2, mdist_Pv hN (by omega) (by omega)]
  have head : l.headD 0 < k := by
    cases l with
    | nil => exact absurd rfl lne
    | cons a r => exact (mem a).1 (by simp)
  have last : lst l < k := by
    have : lst l ∈ l := by
      unfold lst
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast lne]
      exact List.getLast_mem lne
    exact (mem _).1 this
  have pc := pathLen_chain p (vtx w (w.length - T)) (fun i j => dp s (2 + i) (2 + j)) l lne
    (fun i hi j hj => dps i ((mem i).1 hi) j ((mem j).1 hj))
  have first : pathLen (vtx w (H + 0) :: (l.map p ++ [vtx w (H + (w.length - T - H))])) =
      dist1 (vtx w H) (p (l.headD 0)) + pathLen (l.map p ++ [vtx w (w.length - T)]) := by
    rw [show H + (w.length - T - H) = w.length - T by omega, show H + 0 = H by omega]
    cases l with
    | nil => exact absurd rfl lne
    | cons a r => simp [pathLen]
  try dsimp only at hl
  rw [first, pc] at hl
  have e0 : fr (l.headD 0) = dist1 (vtx w H) (p (l.headD 0)) := by
    rw [hfr _ head]
    have a := g.ps _ head
    unfold dp
    rw [g.p0, a.2.2, mdist_Pv hN (by omega) (by omega)]
  have e1 : (L42.mdist (pt s (2 + lst l)) (Pv w (w.length - T)) : ℤ) =
      dist1 (p (lst l)) (vtx w (w.length - T)) := by
    have a := g.ps _ last
    rw [a.2.2, mdist_Pv hN (by omega) (by omega)]
  unfold cost
  rw [e0, e1]
  omega

end

end U2rs.Travel
