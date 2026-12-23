import U2rs.Proofs.Plane.Math
import L42.SP.Tau
/-! # The mathematics of the tau rules

`Big w` is what an answer 1 of `tau_dec` / a `true` of `tau_leaf_cut` means on the word `w`, read off the
translated code.  `ray_of_big`: for `Survive w` and `TauOK w` it implies that the bottom row of `w` is not
the initial run of e letters.  The code reads two letters from the tail first when `leadE w = 0`
(order T'_0, T'_1, H_0, ...), unlike `TauOK`; `ends_not_x` shows that under `RayFree` neither of the two is
an x letter, so the two orders agree.

`tau_four` copies `Lean42.MathPath.tau_four` (MathPath cannot be imported from u2rs). -/

set_option autoImplicit false

namespace U2rs.Tau
open Lean42.Spec L42 L42.SP

/-- the Rust `taul` -/
def tl (c : Nat) : Nat := if c < 2 then sgx c else c

theorem tl_eq_sgx (c : Nat) : tl c = sgx c := by
  unfold tl sgx; split
  · rfl
  · rw [if_neg (by omega), if_neg (by omega)]

/-- letter j of tau(P) as the code reads it: taul (rev w_{N-1-j}) -/
def tletter (w : List Nat) (j : Nat) : Nat := tl (rev (dir w (w.length - 1 - j)))

/-- the code's `P > tau P` -/
def Big (w : List Nat) : Prop :=
  (leadE w = 0 ∧
    ((∃ j, j < 2 ∧ dir w (w.length - 1 - j) = 0 ∧ ∀ j', j' < j → 2 ≤ dir w (w.length - 1 - j')) ∨
     ((∀ j, j < 2 → 2 ≤ dir w (w.length - 1 - j)) ∧
       ∃ i, i < w.length - 2 ∧ dir w i = 1 ∧ ∀ i', i' < i → 2 ≤ dir w i'))) ∨
  (0 < leadE w ∧ ∃ j, j < w.length - leadE w ∧ tletter w j < dir w (leadE w + j) ∧
    ∀ j', j' < j → dir w (leadE w + j') = tletter w j')

theorem lexpos_x {v : V3} (h : LexPos v) (hz : v.z = 0) (hy : v.y = 0) : 0 < v.x := by
  unfold LexPos at h; omega

/-- with one e letter nowhere at the start and no vertex on the ray, the last two letters are no x letters -/
theorem ends_not_x {w : List Nat} (hs : Survive w) (hr : RayFree w) (h0 : leadE w = 0) :
    ∀ j, j < 2 → 2 ≤ dir w (w.length - 1 - j) := by
  have hp := hs.1
  have h4 := hp.1
  have hw0 := leadE_zero_dir w (by omega) h0
  have h6 := Lean42.Spec.dir_lt w hp.2.1
  have hv1 : vtx w 1 = unit (dir w 0) := by
    rw [L42.SP.vtx_succ (show 0 < w.length by omega), Lean42.Spec.vtx_zero]
    exact L42.SP.V3.ext' (Int.zero_add _) (Int.zero_add _) (Int.zero_add _)
  have hl1 := hs.2.1 1 (by omega) (by omega)
  have hw02 : dir w 0 = 2 ∨ dir w 0 = 4 := by
    have h := h6 0 (by omega)
    rw [hv1] at hl1
    have : dir w 0 = 1 ∨ dir w 0 = 2 ∨ dir w 0 = 3 ∨ dir w 0 = 4 ∨ dir w 0 = 5 := by omega
    rcases this with e | e | e | e | e <;> rw [e] at hl1 <;> unfold LexPos at hl1 <;> simp [unit] at hl1 <;> omega
  have hlast : vtx w (w.length - 1) + unit (dir w (w.length - 1)) = 0 := by
    rw [← L42.SP.vtx_succ (show w.length - 1 < w.length by omega), show w.length - 1 + 1 = w.length by omega]
    exact hp.2.2.1
  have hlL := hs.2.1 (w.length - 1) (by omega) (by omega)
  have hor := hs.2.2.1
  have h5 : dir w (w.length - 1) = 5 := by
    have h := h6 (w.length - 1) (by omega)
    have hx := congrArg V3.x hlast
    have hy := congrArg V3.y hlast
    have hz := congrArg V3.z hlast
    simp only [V3.add_x, V3.add_y, V3.add_z, V3.zero_x, V3.zero_y, V3.zero_z] at hx hy hz
    have : dir w (w.length - 1) = 0 ∨ dir w (w.length - 1) = 1 ∨ dir w (w.length - 1) = 2 ∨
        dir w (w.length - 1) = 3 ∨ dir w (w.length - 1) = 4 ∨ dir w (w.length - 1) = 5 := by omega
    unfold LexPos at hlL
    rcases this with e | e | e | e | e | e <;> rw [e] at hx hy hz hor <;> simp [unit] at hx hy hz <;>
      simp [rev] at hor <;> omega
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simp only [Nat.sub_zero]; omega
  · refine Decidable.byContradiction fun hc => ?_
    have hc' : dir w (w.length - 2) < 2 := by
      rw [show w.length - 2 = w.length - 1 - 1 by omega]; omega
    have hco := (hs.2.2.2.2.2 (w.length - 1) (by omega) (by omega)).2.1 h5
      (by rw [show w.length - 1 - 1 = w.length - 2 by omega]; omega)
    rw [show w.length - 1 + 1 = w.length by omega, hp.2.2.1,
      show w.length - 1 - 1 = w.length - 2 by omega] at hco
    obtain ⟨p, hpN, hpv⟩ := L42.SP.mem_vset.1 hco
    have hd : dir w (w.length - 2) = 0 ∨ dir w (w.length - 2) = 1 := by omega
    have hx := congrArg V3.x hpv
    have hy := congrArg V3.y hpv
    have hz := congrArg V3.z hpv
    simp only [V3.sub_x, V3.sub_y, V3.sub_z, V3.zero_x, V3.zero_y, V3.zero_z] at hx hy hz
    rcases hd with e | e <;> rw [e] at hx hy hz <;> simp [unit] at hx hy hz
    · rcases Nat.eq_zero_or_pos p with rfl | hp0
      · rw [Lean42.Spec.vtx_zero] at hx; simp at hx
      · have := lexpos_x (hs.2.1 p hp0 hpN) hz hy; omega
    · have := hr p hpN hy hz
      rw [h0] at this; omega

theorem map_tau_lt {w : List Nat} (h6 : ∀ d ∈ w, d < 6) : ∀ d ∈ tauWord w, d < 6 := by
  intro d hd
  unfold tauWord at hd
  split at hd
  · exact map_sgx_lt w h6 d hd
  · rw [← rotN_rotT _ _ (leadE_le w)] at hd
    unfold revWord at hd
    rw [List.mem_reverse] at hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    have : a < 6 := map_sgx_lt _ (rotN_lt _ w h6) a ha
    unfold rev; split <;> omega

theorem length_tauWord' (w : List Nat) : (tauWord w).length = w.length := by
  unfold tauWord
  split
  · simp
  · rw [← rotN_rotT _ _ (leadE_le w)]; simp [revWord]

/-- **An answer "bigger" means the bottom row is not the initial run of e letters.** -/
theorem ray_of_big {w : List Nat} (hs : Survive w) (hτ : TauOK w) (h : Big w) : ¬ RayFree w := by
  intro hr
  have h6 := hs.1.2.1
  have hn := hs.1.1
  have hle := hτ hr
  have h6t := map_tau_lt h6
  have key : Lean42.Spec.key (tauWord w) < Lean42.Spec.key w := by
    rcases h with ⟨h0, h⟩ | ⟨hk, j, hj, hlt, heq⟩
    · rcases h with ⟨j, hj, he, -⟩ | ⟨-, i, hi, h1, hb⟩
      · have := ends_not_x hs hr h0 j hj; omega
      · have htw : tauWord w = w.map sgx := by unfold tauWord; rw [if_pos h0]
        rw [htw]
        refine key_lt_of _ _ (by simp) (map_sgx_lt w h6) h6 i (by simp; omega) ?_ ?_
        · intro j hj
          have := hb j hj
          rw [dir_map _ _ _ (by omega)]
          unfold sgx; rw [if_neg (by omega), if_neg (by omega)]
        · rw [dir_map _ _ _ (by omega), h1]; decide
    · have hkw : leadE w < w.length := by omega
      have h0 : leadE w ≠ 0 := by omega
      refine key_lt_of _ _ (length_tauWord' w) h6t h6 (leadE w + j) (by rw [length_tauWord']; omega) ?_ ?_
      · intro m hm
        rw [dir_tau_k h6 hkw h0 m (by omega)]
        by_cases hmk : m < leadE w
        · rw [if_pos hmk, dir_lt_leadE w m hmk]
        · rw [if_neg hmk]
          have := heq (m - leadE w) (by omega)
          rw [show leadE w + (m - leadE w) = m by omega] at this
          rw [this, tletter, tl_eq_sgx]
      · rw [dir_tau_k h6 hkw h0 _ (by omega), if_neg (by omega),
          show leadE w + j - leadE w = j by omega, ← tl_eq_sgx]
        exact hlt
  omega

/-- a vertex on the ray y = z = 0 beyond the first run -/
theorem ray_vertex {w : List Nat} (h : ¬ RayFree w) :
    ∃ j, j < w.length ∧ (vtx w j).y = 0 ∧ (vtx w j).z = 0 ∧ (leadE w : Int) < (vtx w j).x := by
  unfold RayFree at h
  apply Classical.byContradiction; intro hno
  exact h (fun j hj hy hz => by
    apply Classical.byContradiction; intro hx
    exact hno ⟨j, hj, hy, hz, by omega⟩)

/-- copy of `Lean42.MathPath.tau_four` (`OuterRulesP` is `OuterRules`, see Plane/Math.lean) -/
theorem tau_four {w : List Nat} (hs : Survive w) (hO : U2rs.Plane.OuterRulesP w) (hray : ¬ RayFree w)
    (hup : ∃ t, t < w.length ∧ 0 < (vtx w t).z) : 4 ≤ crossCount w 2 0 := by
  have hw := hs.1
  have hn := hw.1
  have hk := leadE_lt w (by omega) hw.2.2.1
  obtain ⟨j, hj, hy, hz, hx⟩ := ray_vertex hray
  refine hO.2.2.2 (leadE w) j hk hj ?_ hup (dir_lt_leadE w) (dir_leadE w hk) ?_ hy hz hx
  · intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · rw [Lean42.Spec.vtx_zero]; exact Int.le_refl 0
    · rcases hs.2.1 t h0 ht with h | h
      · omega
      · omega
  · intro h0 h1
    have ho := hs.2.2.1
    have := leadE_zero_dir w (by omega) h0
    rw [h1] at ho
    have : rev 1 = 0 := rfl
    omega

end U2rs.Tau
