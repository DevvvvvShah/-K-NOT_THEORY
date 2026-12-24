/-
  L42.SP.Tau — the DMON8 test of the search is sound.

  Setting: w has `Survive` and `TauOK` and N <= maxN letters; the state after a step holds w's first H
  letters and w's last T letters (H + T < N), and the occupancy after the step is exactly the placed
  vertices.  Then every obligation that `tauStep` adds has a site in the gap of w.

  1. `letAt_w`: the letters read by `letAt` are w's letters.
  2. `cmp0_two`, `cmpK_two`: what an answer 2 of the comparison loops means, letter by letter.
  3. `tauCmp_two`: an answer 2 means key (tauWord w) < key w.  For k = 0, tauWord w = sigma w and the
     first x-letter of w is w (west), sigma of it is e (smaller); the earlier letters are not x-letters,
     so sigma keeps them.  For k >= 1, letter m < k of tauWord w is e like w's, and letter k + j is
     sigma (rev w_{N-1-j}).  `key_lt_of`: the first different letter decides `key`.
  4. `tauStep_ok`: then TauOK says the bottom row of w is not the initial run of e letters, so a vertex of
     w lies on the ray y = z = 0, x > k; it is a cell of `raySites k`; if that cell is not occupied, the
     vertex is not placed, so it lies in the gap.
-/
import L42.SP.State
import L42.NF.Tau

namespace L42.SP
open Lean42.Spec L42

/-! ## the lexicographic key -/

theorem key_lt_pow (l : List Nat) (h : ∀ d ∈ l, d < 6) : Lean42.Spec.key l < 6 ^ l.length := by
  induction l with
  | nil => simp [Lean42.Spec.key]
  | cons d ds ih =>
    have hd := h d (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    simp only [Lean42.Spec.key, List.length_cons, Nat.pow_succ]
    have : d * 6 ^ ds.length + 6 ^ ds.length ≤ 6 ^ ds.length * 6 := by
      have := Nat.mul_le_mul_right (6 ^ ds.length) (show d + 1 ≤ 6 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; rw [Nat.mul_comm (6 ^ ds.length)]; exact this
    omega

theorem key_lt_of : ∀ (l1 l2 : List Nat), l1.length = l2.length → (∀ d ∈ l1, d < 6) → (∀ d ∈ l2, d < 6) →
    ∀ p, p < l1.length → (∀ j, j < p → dir l1 j = dir l2 j) → dir l1 p < dir l2 p → Lean42.Spec.key l1 < Lean42.Spec.key l2
  | [], _, _, _, _, p, hp, _, _ => by simp at hp
  | _ :: _, [], hl, _, _, _, _, _, _ => by simp at hl
  | a :: l1, b :: l2, hl, h1, h2, p, hp, heq, hlt => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [Lean42.Spec.key]
    cases p with
    | zero =>
      have hab : a < b := by simpa [dir] using hlt
      have k1 := key_lt_pow l1 (fun x hx => h1 x (by simp [hx]))
      have : (a + 1) * 6 ^ l1.length ≤ b * 6 ^ l2.length := by
        rw [hl]; exact Nat.mul_le_mul_right _ hab
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    | succ p =>
      have hab : a = b := by simpa [dir] using heq 0 (by omega)
      subst hab
      have := key_lt_of l1 l2 hl (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx]))
        p (by simp at hp; omega) (fun j hj => by simpa [dir] using heq (j + 1) (by omega))
        (by simpa [dir] using hlt)
      rw [hl]; omega

/-! ## the letters seen by the test -/

section
variable {w : List Nat} {H T : Nat} (hHT : H + T < w.length)
include hHT

omit hHT in
theorem hw_get (m : Nat) :
    (hdW w H).reverse[m]? = if m < H then some (dir w m) else none := by
  rw [grev, length_hdW]
  by_cases h : m < H
  · rw [if_pos h, if_pos h, g_hdW, if_pos (by omega)]; congr 2; omega
  · rw [if_neg h, if_neg h]

theorem tr_get (m : Nat) :
    (tdW w T).reverse[m]? = if m < T then some (dir w (w.length - 1 - m)) else none := by
  rw [grev, length_tdW]
  by_cases h : m < T
  · rw [if_pos h, if_pos h, g_tdW, if_pos (by omega)]; congr 2; omega
  · rw [if_neg h, if_neg h]

theorem letAt_w (i : Nat) :
    letAt w.length (hdW w H).reverse (tdW w T).reverse i =
      if i < H ∨ (w.length - T ≤ i ∧ i < w.length) then some (dir w i) else none := by
  unfold letAt
  simp only [List.length_reverse, length_hdW, length_tdW]
  by_cases h1 : i < H
  · rw [if_pos h1, if_pos (Or.inl h1), hw_get, if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : w.length - T ≤ i ∧ i < w.length
    · rw [if_pos h2, if_pos (Or.inr h2), tr_get hHT, if_pos (by omega)]; congr 2; omega
    · rw [if_neg h2, if_neg (by omega)]

theorem letAt_some {i c : Nat} (h : letAt w.length (hdW w H).reverse (tdW w T).reverse i = some c) :
    c = dir w i ∧ i < w.length := by
  rw [letAt_w hHT] at h
  split at h
  · simp at h; exact ⟨h.symm, by omega⟩
  · simp at h

omit hHT in
theorem dir_hw (m : Nat) (hm : m < H) : dir (hdW w H).reverse m = dir w m := by
  unfold dir; rw [getD_eq, hw_get, if_pos hm]; rfl

end

/-! ## leadE of the head -/

theorem leadE_eq_of : ∀ (w : List Nat) (k : Nat), (∀ i, i < k → dir w i = 0) → k < w.length →
    dir w k ≠ 0 → leadE w = k
  | [], _, _, hk, _ => by simp at hk
  | d :: ds, 0, _, _, hk0 => by
    have : d ≠ 0 := by simpa [dir] using hk0
    simp [leadE, this]
  | d :: ds, k + 1, h, hk, hk0 => by
    have hd : d = 0 := by simpa [dir] using h 0 (by omega)
    have := leadE_eq_of ds k (fun i hi => by simpa [dir] using h (i + 1) (by omega)) (by simp at hk; omega)
      (by simpa [dir] using hk0)
    simp [leadE, hd, this]

theorem leadE_hw {w : List Nat} {H T : Nat} (hHT : H + T < w.length)
    (h : leadE (hdW w H).reverse < H) : leadE w = leadE (hdW w H).reverse := by
  have hl : ((hdW w H).reverse).length = H := by simp [length_hdW]
  apply leadE_eq_of w _ _ (by omega)
  · rw [← dir_hw (H := H) _ h]; exact dir_leadE _ (by omega)
  · intro i hi; rw [← dir_hw (H := H) _ (by omega)]; exact dir_lt_leadE _ i hi

/-! ## the comparison loops -/

theorem cmp0_two (N : Nat) (hw tr : List Nat) : ∀ f i0, cmp0 N hw tr f i0 = 2 →
    ∃ i, i0 ≤ i ∧ letAt N hw tr i = some 1 ∧
      ∀ i', i0 ≤ i' → i' < i → ∃ c, letAt N hw tr i' = some c ∧ 2 ≤ c := by
  intro f
  induction f with
  | zero => intro i0 h; simp [cmp0] at h
  | succ f ih =>
    intro i0 h
    unfold cmp0 at h
    split at h
    · simp at h
    · rename_i c hc
      by_cases h2 : c < 2
      · rw [if_pos h2] at h
        by_cases h1 : c = 1
        · subst h1; exact ⟨i0, Nat.le_refl _, hc, fun i' a b => by omega⟩
        · rw [if_neg h1] at h; simp at h
      · rw [if_neg h2] at h
        obtain ⟨i, hi, hl, hb⟩ := ih (i0 + 1) h
        refine ⟨i, by omega, hl, fun i' a b => ?_⟩
        by_cases e : i' = i0
        · subst e; exact ⟨c, hc, by omega⟩
        · exact hb i' (by omega) b

theorem cmpK_two (N k : Nat) (hw tr : List Nat) : ∀ f j0, cmpK N k hw tr f j0 = 2 →
    ∃ j, j0 ≤ j ∧ (∃ a b, letAt N hw tr (k + j) = some a ∧ letAt N hw tr (N - 1 - j) = some b ∧
      sgx (rv b) < a) ∧
      ∀ j', j0 ≤ j' → j' < j → ∃ a b, letAt N hw tr (k + j') = some a ∧
        letAt N hw tr (N - 1 - j') = some b ∧ a = sgx (rv b) := by
  intro f
  induction f with
  | zero => intro j0 h; simp [cmpK] at h
  | succ f ih =>
    intro j0 h
    unfold cmpK at h
    split at h
    · rename_i a b ha hb
      by_cases he : a = sgx (rv b)
      · rw [if_pos he] at h
        obtain ⟨j, hj, hd, hb'⟩ := ih (j0 + 1) h
        refine ⟨j, by omega, hd, fun j' x y => ?_⟩
        by_cases e : j' = j0
        · subst e; exact ⟨a, b, ha, hb, he⟩
        · exact hb' j' (by omega) y
      · rw [if_neg he] at h
        by_cases hl : sgx (rv b) < a
        · exact ⟨j0, Nat.le_refl _, ⟨a, b, ha, hb, hl⟩, fun j' x y => by omega⟩
        · rw [if_neg hl] at h; simp at h
    · simp at h

/-! ## an answer 2 means key (tauWord w) < key w -/

theorem dir_tau_k {w : List Nat} (h6 : ∀ d ∈ w, d < 6) (hk : leadE w < w.length) (h0 : leadE w ≠ 0)
    (m : Nat) (hm : m < w.length) :
    dir (tauWord w) m = if m < leadE w then 0 else sgx (rev (dir w (w.length - 1 - (m - leadE w)))) := by
  unfold tauWord
  rw [if_neg h0, ← rotN_rotT _ _ (leadE_le w)]
  have hlen : ((rotN (leadE w) w).map sgx).length = w.length := by simp
  rw [dir_revWord _ m (by omega), hlen, dir_map _ _ _ (by simp; omega), dir_rotN _ _ _ (by omega)]
  by_cases hmk : m < leadE w
  · rw [if_pos hmk]
    rw [show (w.length - 1 - m + leadE w) % w.length = leadE w - 1 - m by
      rw [show w.length - 1 - m + leadE w = (leadE w - 1 - m) + w.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]]
    rw [dir_lt_leadE w _ (by omega)]; decide
  · rw [if_neg hmk]
    rw [show (w.length - 1 - m + leadE w) % w.length = w.length - 1 - (m - leadE w) by
      rw [Nat.mod_eq_of_lt (by omega)]; omega]
    exact rev_sgx _ (Lean42.Spec.dir_lt w h6 _ (by omega))

section
variable {w : List Nat} (hS : Survive w) {H T : Nat} (hHT : H + T < w.length)
include hS hHT

theorem tauCmp_two
    (h : tauCmp w.length (hdW w H).reverse (tdW w T).reverse = 2) :
    leadE (hdW w H).reverse < H ∧ Lean42.Spec.key (tauWord w) < Lean42.Spec.key w := by
  have h6 := hS.1.2.1
  have hl : ((hdW w H).reverse).length = H := by simp [length_hdW]
  unfold tauCmp at h
  rw [hl] at h
  have hle := leadE_le (hdW w H).reverse
  rw [hl] at hle
  by_cases hH : leadE (hdW w H).reverse = H
  · rw [if_pos hH] at h; simp at h
  rw [if_neg hH] at h
  have hkH : leadE (hdW w H).reverse < H := by omega
  have hkw := leadE_hw hHT hkH
  refine ⟨hkH, ?_⟩
  have h6t : ∀ d ∈ tauWord w, d < 6 := by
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
  by_cases h0 : leadE (hdW w H).reverse = 0
  · rw [if_pos h0] at h
    obtain ⟨i, -, hi1, hb⟩ := cmp0_two _ _ _ _ _ h
    obtain ⟨e1, hiN⟩ := letAt_some hHT hi1
    have hw0 : leadE w = 0 := by rw [hkw, h0]
    have htw : tauWord w = w.map sgx := by unfold tauWord; rw [if_pos hw0]
    rw [htw]
    refine key_lt_of _ _ (by simp) (map_sgx_lt w h6) h6 i (by simp; omega) ?_ ?_
    · intro j hj
      obtain ⟨c, hc, h2⟩ := hb j (Nat.zero_le _) hj
      obtain ⟨e2, hjN⟩ := letAt_some hHT hc
      rw [dir_map _ _ _ (by omega), ← e2]
      unfold sgx; rw [if_neg (by omega), if_neg (by omega)]
    · rw [dir_map _ _ _ (by omega), ← e1]; decide
  · rw [if_neg h0] at h
    obtain ⟨j, -, ⟨a, b, ha, hb, hab⟩, hbefore⟩ := cmpK_two _ _ _ _ _ _ h
    obtain ⟨ea, haN⟩ := letAt_some hHT ha
    obtain ⟨eb, hbN⟩ := letAt_some hHT hb
    have hk : leadE w < w.length := by omega
    have hw0 : leadE w ≠ 0 := by rw [hkw]; exact h0
    rw [← hkw] at haN ea hbefore
    refine key_lt_of _ _ (by simp) h6t h6 (leadE w + j) (by simp; omega) ?_ ?_
    · intro m hm
      rw [dir_tau_k h6 hk hw0 m (by omega)]
      by_cases hmk : m < leadE w
      · rw [if_pos hmk, dir_lt_leadE w m hmk]
      · rw [if_neg hmk]
        obtain ⟨a', b', ha', hb', he⟩ := hbefore (m - leadE w) (Nat.zero_le _) (by omega)
        obtain ⟨ea', _⟩ := letAt_some hHT ha'
        obtain ⟨eb', _⟩ := letAt_some hHT hb'
        rw [show leadE w + (m - leadE w) = m by omega] at ea'
        rw [← ea', he, eb', rv_eq]
    · rw [dir_tau_k h6 hk hw0 _ (by omega), if_neg (by omega),
        show leadE w + j - leadE w = j by omega, ← ea, ← eb, ← rv_eq]
      exact hab

end

/-! ## the obligations added by tauStep -/

theorem pk_ray (v : V3) (hy : v.y = 0) (hz : v.z = 0) (hx : 0 ≤ v.x) :
    pk v = ORG + v.x.toNat := by
  unfold pk ORG; rw [hy, hz]; omega

theorem tauStep_ok {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%) (hτ : TauOK w)
    {H T : Nat} (hHT : H + T < w.length) {occ : Array Bool} {nx : Nat} {s1 : St}
    (hd : s1.hd = hdW w H) (htd : s1.td = tdW w T) (hO : OccIs w H T (occ' occ nx)) (p : List Ob) :
    ∀ ob ∈ (tauStep occ w.length s1 nx p).2, ob ∈ p ∨ ∃ x ∈ ob, Gap w H T x := by
  intro ob hob
  unfold tauStep at hob
  split at hob
  · exact Or.inl hob
  rw [hd, htd] at hob
  split at hob
  · exact Or.inl hob
  · rename_i hc
    obtain ⟨hkH, hkey⟩ := tauCmp_two hS hHT hc
    have hkw := leadE_hw hHT hkH
    -- the bottom row is not the initial run of e letters
    have hnr : ¬ RayFree w := fun hr => absurd (hτ hr) (by omega)
    unfold RayFree at hnr
    have : ∃ j, j < w.length ∧ (vtx w j).y = 0 ∧ (vtx w j).z = 0 ∧ (leadE w : Int) < (vtx w j).x := by
      apply Classical.byContradiction; intro hno
      exact hnr (fun j hj hy hz => by
        apply Classical.byContradiction; intro hx
        exact hno ⟨j, hj, hy, hz, by omega⟩)
    obtain ⟨j, hj, hy, hz, hx⟩ := this
    have hvb := vtx_VB hS hN (m := j) (by omega)
    unfold VB at hvb
    have hmem : Pv w j ∈ raySites (leadE (hdW w H).reverse) := by
      unfold raySites Pv
      rw [pk_ray _ hy hz (by omega), List.mem_map]
      refine ⟨(vtx w j).x.toNat - 1, ?_, by omega⟩
      rw [List.mem_filter, List.mem_range]
      refine ⟨by omega, ?_⟩
      simp only [decide_eq_true_eq]; rw [← hkw]; omega
    simp only at hob
    split at hob
    · exact Or.inl hob
    · rename_i hany
      rcases List.mem_cons.1 hob with rfl | hob
      · right
        refine ⟨Pv w j, hmem, j, ?_, ?_, rfl⟩
        · have hfree : occ' occ nx (Pv w j) = false := by
            apply Classical.byContradiction; intro hne
            exact hany (List.any_eq_true.2 ⟨_, hmem, by simpa using hne⟩)
          apply Classical.byContradiction; intro hlt
          have := (hO (Pv w j)).2 ⟨j, Or.inl (by omega), by omega, rfl⟩
          rw [hfree] at this; exact absurd this (by simp)
        · have hfree : occ' occ nx (Pv w j) = false := by
            apply Classical.byContradiction; intro hne
            exact hany (List.any_eq_true.2 ⟨_, hmem, by simpa using hne⟩)
          apply Classical.byContradiction; intro hlt
          have := (hO (Pv w j)).2 ⟨j, Or.inr (by omega), by omega, rfl⟩
          rw [hfree] at this; exact absurd this (by simp)
      · exact Or.inl hob
  · exact Or.inl hob

end L42.SP
