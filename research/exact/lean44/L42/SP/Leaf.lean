/-
  L42.SP.Leaf — the whole-word check at a leaf accepts every word with `Survive`.

  Setting: w has `Survive` and at most `maxN` letters; `occ` holds exactly the vertices of w (for points of
  the box `InB`); `pos` lists the packed vertices v_0, ..., v_{n-1}.  Then `leafOk occ w pos = true`.
  Each conjunct of `leafOk` is one condition of `Survive`:
  * DMON4: `dir w 0 < rev (dir w (n - 1))`;
  * DMON5: the axis counts are sorted;
  * DMON3: every vertex but v_0 is allowed (`allowed_vtx`);
  * DMON6: for letter i = a, `firstFrom` finds the next letter i + t on the axis of a; if it is -a and
    k = t - 1 >= 1, the curtain condition of `Survive` for (i, k) gives a site v_{i+j} - a in the vertex
    set, 2 <= j <= k;
  * DMON7: the corner conditions of `Survive` at v_1, ..., v_{n-1}.
-/
import L42.SP.Walk

namespace L42.SP
open Lean42.Spec L42

/-! ## The first-index search -/

theorem firstFrom_spec (p : Nat → Bool) : ∀ (fuel t : Nat),
    t ≤ firstFrom p t fuel ∧ firstFrom p t fuel ≤ t + fuel ∧
    (∀ x, t ≤ x → x < firstFrom p t fuel → p x = false) ∧
    (firstFrom p t fuel < t + fuel → p (firstFrom p t fuel) = true)
  | 0, t => by simp [firstFrom]; intro x h1 h2; omega
  | f + 1, t => by
    simp only [firstFrom]
    by_cases hp : p t = true
    · simp only [hp, if_true]
      refine ⟨Nat.le_refl _, by omega, fun x h1 h2 => by omega, fun _ => by simp [hp]⟩
    · simp only [hp, Bool.false_eq_true, if_false]
      obtain ⟨h1, h2, h3, h4⟩ := firstFrom_spec p f (t + 1)
      refine ⟨by omega, by omega, fun x hx1 hx2 => ?_, fun h => h4 (by omega)⟩
      by_cases hx : x = t
      · subst hx; simpa using hp
      · exact h3 x (by omega) hx2

/-! ## The leaf -/

theorem getD_mod {w : List Nat} {i : Nat} (h : i < w.length) : w.getD (i % w.length) 0 = dir w i := by
  rw [Nat.mod_eq_of_lt h]; rfl

theorem leafOk_true {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%) (occ : Array Bool)
    (hocc : ∀ v, InB v → (occAt occ (pk v) = true ↔ v ∈ vset w)) (pos : Array Nat)
    (hpos : ∀ i, i < w.length → pos.getD i 0 = pk (vtx w i)) :
    leafOk occ w pos = true := by
  obtain ⟨hpoly, hlex, h4, hcnt, hcur, hcor⟩ := hS
  have hS : Survive w := ⟨hpoly, hlex, h4, hcnt, hcur, hcor⟩
  obtain ⟨hn4, h6, hclose, _⟩ := hpoly
  have hnpos : 0 < w.length := by omega
  -- vertices through `pos`, indices taken mod n
  have hv : ∀ i, pos.getD (i % w.length) 0 = pk (vtx w (i % w.length)) := fun i =>
    hpos _ (Nat.mod_lt _ hnpos)
  have hVB : ∀ m, m ≤ w.length → VB (vtx w m) := fun m hm => vtx_VB hS hN hm
  have hmem_sub : ∀ m, m < w.length → ∀ a, a < 6 →
      (occAt occ (back (pk (vtx w m)) a) = true ↔ vtx w m - unit a ∈ vset w) := by
    intro m hm a ha
    rw [back_pk (hVB m (Nat.le_of_lt hm)).inB ha]
    exact hocc _ ((hVB m (Nat.le_of_lt hm)).inB_sub a)
  have hmem_add : ∀ m, m < w.length → ∀ a, a < 6 →
      (occAt occ (mv (pk (vtx w m)) a) = true ↔ vtx w m + unit a ∈ vset w) := by
    intro m hm a ha
    rw [mv_pk (hVB m (Nat.le_of_lt hm)).inB ha]
    exact hocc _ ((hVB m (Nat.le_of_lt hm)).inB_add a)
  have hdlt : ∀ i, dir w i < 6 := dir_lt h6
  unfold leafOk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨?_, hcnt.1⟩, hcnt.2⟩, ?_⟩, ?_⟩, ?_⟩
  · -- DMON4
    rw [getD_mod hnpos, getD_mod (by omega : w.length - 1 < w.length), rv_eq]; exact h4
  · -- DMON3
    intro i hi
    have := hv (i + 1)
    rw [Nat.mod_eq_of_lt (by omega)] at this
    rw [Nat.mod_eq_of_lt (by omega), this]
    exact allowed_vtx hS hN (by omega) (by omega)
  · -- DMON6
    intro i hi
    obtain ⟨hf1, hf2, hf3, hf4⟩ := firstFrom_spec
      (fun t => axis (w.getD ((i + t) % w.length) 0) == axis (w.getD (i % w.length) 0)) (w.length - 1) 1
    generalize firstFrom _ 1 (w.length - 1) = t at hf1 hf2 hf3 hf4 ⊢
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨hrev, hk1⟩, hk2⟩ := hc
      have hmi : i % w.length = i := Nat.mod_eq_of_lt hi
      rw [hmi] at hrev hf3
      have hdi : w.getD i 0 = dir w i := rfl
      -- the curtain condition of Survive for (i, k = t - 1)
      obtain ⟨j, hj2, hjk, hjv⟩ := hcur i (t - 1) hi hk1 hk2
        (fun u hu1 hu2 => by
          have := hf3 u hu1 (by omega)
          simp only [beq_eq_false_iff_ne, ne_eq] at this
          exact this)
        (by rw [show i + (t - 1) + 1 = i + t by omega]; exact hrev)
      rw [List.any_eq_true]
      refine ⟨j - 2, List.mem_range.mpr (by omega), ?_⟩
      rw [show i + (j - 2) + 2 = i + j by omega, hv (i + j), hmi, hdi]
      exact (hmem_sub _ (Nat.mod_lt _ hnpos) _ (hdlt i)).mpr hjv
    · rfl
  · -- DMON7
    intro i0 hi0
    have hi1 : i0 + 1 - 1 = i0 := by omega
    obtain ⟨c1, c2, c3, c4⟩ := hcor (i0 + 1) (by omega) (by omega)
    rw [hi1] at c1 c2 c3 c4
    -- v_{i+1} through `pos` (index taken mod n; v_n = v_0)
    have hnext : vtx w ((i0 + 1 + 1) % w.length) = vtx w (i0 + 1 + 1) := by
      by_cases he : i0 + 1 + 1 = w.length
      · rw [he, Nat.mod_self, hclose, vtx_zero]
      · rw [Nat.mod_eq_of_lt (by omega)]
    have e0 : w.getD (i0 % w.length) 0 = dir w i0 := getD_mod (by omega)
    have e1 : w.getD ((i0 + 1) % w.length) 0 = dir w (i0 + 1) := getD_mod (by omega)
    have e2 : pos.getD (i0 % w.length) 0 = pk (vtx w i0) := by
      rw [hv i0, Nat.mod_eq_of_lt (by omega : i0 < w.length)]
    have e3 : pos.getD ((i0 + 1 + 1) % w.length) 0 = pk (vtx w (i0 + 1 + 1)) := by rw [hv, hnext]
    simp only [hi1, e0, e1, e2, e3]
    have hn1 : ∀ a, a < 6 → (occAt occ (back (pk (vtx w (i0 + 1 + 1))) a) = true ↔
        vtx w (i0 + 1 + 1) - unit a ∈ vset w) := by
      intro a ha
      by_cases he : i0 + 1 + 1 = w.length
      · have h0 := hmem_sub 0 hnpos a ha
        rw [vtx_zero] at h0
        rw [he, hclose]; exact h0
      · exact hmem_sub _ (by omega) a ha
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_imp,
      beq_iff_eq, decide_eq_true_eq, Bool.not_eq_false']
    refine ⟨⟨⟨fun h => (hmem_add _ (by omega) _ (hdlt _)).mpr (c1 h.1 h.2),
      fun h => (hn1 _ (hdlt _)).mpr (c2 h.1 h.2)⟩,
      fun h => (hmem_add _ (by omega) _ (hdlt _)).mpr (c3 h.1 h.2)⟩,
      fun h => (hn1 _ (hdlt _)).mpr (c4 h.1 h.2)⟩

end L42.SP
