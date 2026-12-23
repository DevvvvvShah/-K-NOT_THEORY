import L42.SP.GW.Leg

/-! # One-sided leg bound of the walk search (surface D, item 6 of `SPRINT.md`)

Rust's heuristic `w_hv` bounds the steps from the current cell `u` to the next site `v` it must meet by
`mdist u v + pen`, where `pen = 2` unless the last step into `v` can come straight from `u`'s side through a
free neighbour of `v` (and `pen = 0` always at the head end, which is occupied, so its free flag is 0).
This is L42's `legD_le` (`L42/SP/GW/Leg.lean`) with the test at the start of the leg dropped.

Setting: cells `c s, ..., c t` (`s < t`), consecutive cells adjacent, the inner cells free. A leg of exactly
`mdist` steps moves toward `v` at every step; its last step comes from a free neighbour of `v` (the cell
`c (t - 1)`: an inner cell, or `c s` itself, which is free when `pen ≠ 0`). Any other leg is longer by an
even number (parity), so by at least 2.
-/

set_option maxRecDepth 20000

namespace U2rs.WalkLeg
open L42 L42.SP Lean42.Spec

section
variable {occ : Array Bool} {b : Nat} {c : Nat → Nat} {s t : Nat}
  (hbox : ∀ i, s ≤ i → i ≤ t → Box (c i))
  (hadj : ∀ i, s ≤ i → i < t → mdist (c i) (c (i + 1)) = 1)

include hbox hadj in
theorem legHalf_le (hst : s < t) (hfr : ∀ i, s < i → i < t → freeC occ b (c i) = true)
    (pen : Nat) (hpen : pen ≤ 2) (hp : pen ≠ 0 → freeC occ b (c s) = true) :
    mdist (c s) (c t) + (if (fmask occ b (c t) &&& tw (c t) (c s) != 0) = true then 0 else pen) ≤ t - s := by
  have hd := seg_dist hadj (t - s) s (Nat.le_refl _) (by omega)
  rw [show s + (t - s) = t by omega] at hd
  have hpar := seg_parity hadj (t - s) (by omega)
  rw [show s + (t - s) = t by omega] at hpar
  have hpq := mdist_parity (c s) (c t)
  by_cases hok : (fmask occ b (c t) &&& tw (c t) (c s) != 0) = true
  · simp only [hok, ite_true]; omega
  simp only [hok, ite_false, Bool.false_eq_true]
  by_cases hp0 : pen = 0
  · omega
  -- a leg of exactly mdist steps would pass the test at v
  refine Classical.byContradiction fun hlt => hok ?_
  have heq : t - s = mdist (c s) (c t) := by omega
  have h2 := hadj (t - 1) (by omega) (by omega)
  rw [show t - 1 + 1 = t by omega, mdist_comm] at h2
  obtain ⟨k', hk', hck'⟩ := adj_mv (hbox t (by omega) (Nat.le_refl _)) (hbox (t - 1) (by omega) (by omega)) h2
  have hd2 := seg_dist hadj (t - 1 - s) s (Nat.le_refl _) (by omega)
  rw [show s + (t - 1 - s) = t - 1 by omega, mdist_comm] at hd2
  have ht2 := mdist_tri (c t) (c (t - 1)) (c s)
  have hE1 : (tw (c t) (c s)).testBit k' = true := by
    refine tw_bit (hbox t (by omega) (Nat.le_refl _)) hk' ?_
    rw [← hck']
    have := mdist_comm (c t) (c s)
    omega
  have hfree : freeC occ b (c (t - 1)) = true := by
    by_cases h1 : s < t - 1
    · exact hfr (t - 1) h1 (by omega)
    · rw [show t - 1 = s by omega]; exact hp hp0
  have hE2 : (fmask occ b (c t)).testBit k' = true := by
    refine fmask_bit hk' ?_; rw [← hck']; exact hfree
  rw [and_ne_of_bits hE2 hE1]

end

end U2rs.WalkLeg
