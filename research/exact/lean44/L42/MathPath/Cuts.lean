/-
  The cuts of the search at a node, for a word w that passes all rules.  A node knows the first H and the last T letters of w;
  the placed chain is v_{N-T}, ..., v_N = v_0, ..., v_H and the gap is v_H, ..., v_{N-T}.

  * `four_of_levels`: when a mid-plane must be crossed 4 times (the requirement table of the search: interior planes, outer
    planes whose level is bad, both levels bad); `tau_four`: the plane z = 1/2 when the tau ray is met.
  * `gap_owed`: the crossings still owed fall in the gap.  `gap_route_planes`: so do those of a route over the levels
    that the gap has to reach.
  * `gap_axis`: the sum over the planes of an axis is at most the number of letters of that axis in the gap.
  * `gap_window`: the same for the escape-window bound.
  * `three_axes`: such bounds for the three axes, with parity and the order of the counts, give a cut on the length.
  * `crank_cells`, `lib_cells`, `ray_cells`: the obligations of the crankshaft rule, the library and tau.
-/
import L42.MathPath.Pruned
import L42.LibCheck

set_option autoImplicit false

namespace Lean42.MathPath
open Lean42 Lean42.Spec Lean42.LemmaM L42 L42.Col L42.SP

/-! ## When a plane needs four crossings -/

/-- level c is bad: a run of w inside level c uses a direction and its opposite -/
def BadLevel (w : List ℕ) (A : ℕ) (c : ℤ) : Prop :=
  ∃ i j, i < j ∧ j < w.length ∧ dir w j = rev (dir w i) ∧ ∀ t, i ≤ t → t ≤ j + 1 → crd A (vtx w t) = c

theorem bad_outer {w : List ℕ} (hw : IsPolygon w) (hO : OuterRules w) {A : ℕ} (hA : A < 3) {σ q : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hle : ∀ t, t < w.length → σ * crd A (vtx w t) ≤ q)
    (hlt : ∃ t, t < w.length ∧ σ * crd A (vtx w t) < q) (hb : BadLevel w A (σ * q)) :
    4 ≤ crossCount w A (if σ = 1 then q - 1 else -q) := by
  obtain ⟨i, j, hij, hj, hr, hlev⟩ := hb
  have hσσ : σ * (σ * q) = q := by rcases hσ with rfl | rfl <;> ring
  have hq : ∀ t, i ≤ t → t ≤ j + 1 → σ * crd A (vtx w t) = q := fun t h1 h2 => by rw [hlev t h1 h2, hσσ]
  by_contra hc
  obtain ⟨a, m, ha, hm, hrun, -, hno⟩ := hO.2.2.1 A σ q hA hσ hle ⟨i, by omega, hq i le_rfl (by omega)⟩ hlt (by omega)
  -- the letter k lies inside the run
  have pos : ∀ k, i ≤ k → k ≤ j → ∃ s, s < m ∧ (a + s) % w.length = k := by
    intro k h1 h2
    have hk : k < w.length := by omega
    have key : (a + (k + w.length - a) % w.length) % w.length = k := by
      rw [Nat.add_mod_mod, show a + (k + w.length - a) = k + w.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    have hsl : (k + w.length - a) % w.length < w.length := Nat.mod_lt _ (by omega)
    generalize (k + w.length - a) % w.length = s at key hsl
    have hs : s ≤ m := (hrun s hsl).1 (by unfold cv; rw [key]; exact hq k h1 (by omega))
    refine ⟨s, ?_, key⟩
    have hs1 : s + 1 ≤ m := by
      refine (hrun (s + 1) (by omega)).1 ?_
      have e : (a + (s + 1)) % w.length = (k + 1) % w.length := by
        rw [← add_assoc, Nat.add_mod, key, Nat.add_mod k 1, Nat.mod_eq_of_lt hk]
      have hq1 := hq (k + 1) (by omega) (by omega)
      unfold cv
      rw [e]
      by_cases h : k + 1 < w.length
      · rw [Nat.mod_eq_of_lt h]; exact hq1
      · have hkn : k + 1 = w.length := by omega
        rw [hkn, hw.2.2.1] at hq1
        rw [hkn, Nat.mod_self, LemmaM.vtx_zero]; exact hq1
    omega
  obtain ⟨si, hsi, ei⟩ := pos i le_rfl (by omega)
  obtain ⟨sj, hsj, ej⟩ := pos j (by omega) le_rfl
  have := hno sj si hsj hsi
  rw [ei, ej] at this
  exact this hr

/-- **The requirement table of the search.** `mn` and `mx` are levels known to be reached (from below, from above). -/
theorem four_of_levels {w : List ℕ} (hw : IsPolygon w) (hpl : PlaneOK w) (hO : OuterRules w) {A : ℕ} (hA : A < 3)
    {mn mx p : ℤ} (hmn : ∃ t, t < w.length ∧ crd A (vtx w t) ≤ mn) (hmx : ∃ t, t < w.length ∧ mx ≤ crd A (vtx w t))
    (h : (mn < p ∧ p + 1 < mx) ∨ (p = mn ∧ mn + 2 ≤ mx ∧ BadLevel w A mn) ∨
      (p + 1 = mx ∧ mn + 2 ≤ mx ∧ BadLevel w A mx) ∨
      (p = mn ∧ mx = mn + 1 ∧ BadLevel w A mn ∧ BadLevel w A mx)) :
    4 ≤ crossCount w A p := by
  obtain ⟨t1, h1, e1⟩ := hmn
  obtain ⟨t2, h2, e2⟩ := hmx
  -- a bad lowest level, or something below it
  have low : mn + 1 ≤ mx → BadLevel w A mn → (∃ t, t < w.length ∧ crd A (vtx w t) < mn) ∨ 4 ≤ crossCount w A mn := by
    intro hlt hb
    by_cases hc : ∃ t, t < w.length ∧ crd A (vtx w t) < mn
    · exact Or.inl hc
    · right
      push_neg at hc
      have := bad_outer hw hO hA (σ := -1) (q := -mn) (Or.inr rfl) (fun t ht => by have := hc t ht; omega)
        ⟨t2, h2, by omega⟩ (by simpa using hb)
      simpa using this
  have high : mn + 1 ≤ mx → BadLevel w A mx → (∃ t, t < w.length ∧ mx < crd A (vtx w t)) ∨ 4 ≤ crossCount w A (mx - 1) := by
    intro hlt hb
    by_cases hc : ∃ t, t < w.length ∧ mx < crd A (vtx w t)
    · exact Or.inl hc
    · right
      push_neg at hc
      have := bad_outer hw hO hA (σ := 1) (q := mx) (Or.inl rfl) (fun t ht => by have := hc t ht; omega)
        ⟨t1, h1, by omega⟩ (by simpa using hb)
      simpa using this
  rcases h with ⟨ha, hb⟩ | ⟨rfl, hb, hbad⟩ | ⟨hp, hb, hbad⟩ | ⟨rfl, hb, hb1, hb2⟩
  · exact hpl A hA p ⟨t1, h1, by omega⟩ ⟨t2, h2, by omega⟩
  · rcases low (by omega) hbad with hl | hl
    · exact hpl A hA p hl ⟨t2, h2, by omega⟩
    · exact hl
  · rcases high (by omega) hbad with hl | hl
    · obtain ⟨t, ht, he⟩ := hl
      exact hpl A hA p ⟨t1, h1, by omega⟩ ⟨t, ht, by omega⟩
    · rwa [show mx - 1 = p by omega] at hl
  · rcases low (by omega) hb1 with hl | hl
    · rcases high (by omega) hb2 with hg | hg
      · obtain ⟨t, ht, he⟩ := hg
        exact hpl A hA p hl ⟨t, ht, by omega⟩
      · rwa [show mx - 1 = p by omega] at hg
    · exact hl

/-- a plane between two reached levels is crossed at least twice -/
theorem two_of_levels {w : List ℕ} (hw : IsPolygon w) {A : ℕ} (hA : A < 3) {p : ℤ}
    (h1 : ∃ t, t < w.length ∧ crd A (vtx w t) ≤ p) (h2 : ∃ t, t < w.length ∧ p < crd A (vtx w t)) :
    2 ≤ crossCount w A p := by
  obtain ⟨t1, h1, e1⟩ := h1
  obtain ⟨t2, h2, e2⟩ := h2
  rw [crossCount_eq hw]
  have a := total_even (Gw_step hw hA) Gw_per p
  have b := total_pos (Gw_step hw hA) (Gw_per (w := w)) (by omega) p (t1 := t1) (t2 := t2)
    (by rw [Gw_eq hw (by omega)]; exact e1) (by rw [Gw_eq hw (by omega)]; exact e2)
  omega

theorem tau_four {w : List ℕ} (hs : Survive w) (hO : OuterRules w) (hray : ¬ RayFree w)
    (hup : ∃ t, t < w.length ∧ 0 < (vtx w t).z) : 4 ≤ crossCount w 2 0 := by
  have hw := hs.1
  have hn := hw.1
  have hk := leadE_lt w (by omega) hw.2.2.1
  unfold RayFree at hray
  push_neg at hray
  obtain ⟨j, hj, hy, hz, hx⟩ := hray
  refine hO.2.2.2 (leadE w) j hk hj ?_ hup (dir_lt_leadE w) (dir_leadE w hk) ?_ hy hz hx
  · intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · rw [LemmaM.vtx_zero]; exact le_refl (0 : ℤ)
    · rcases hs.2.1 t h0 ht with h | h
      · omega
      · omega
  · intro h0 h1
    have ho := hs.2.2.1
    have := leadE_zero_dir w (by omega) h0
    rw [h1] at ho
    have : rev 1 = 0 := rfl
    omega

/-! ## Crossings that fall in the gap -/

/-- crossings of the mid-plane p by the placed chain and by the gap -/
def placedCr (w : List ℕ) (A H T : ℕ) (p : ℤ) : ℕ := crS (Gw w A) p (w.length - T) (H + T)
def gapCr (w : List ℕ) (A H T : ℕ) (p : ℤ) : ℕ := crS (Gw w A) p H (w.length - T - H)

theorem cr_split {w : List ℕ} (hw : IsPolygon w) {A H T : ℕ} (hH : H + T < w.length) (p : ℤ) :
    crossCount w A p = placedCr w A H T p + gapCr w A H T p := by
  have hs := crS_add (Gw w A) p H (w.length - T - H) (H + T)
  rw [show w.length - T - H + (H + T) = w.length by omega, crS_shift Gw_per,
    show H + (w.length - T - H) = w.length - T by omega] at hs
  rw [crossCount_eq hw, hs]; unfold placedCr gapCr; omega

/-- crossings still owed when c are placed and req are needed -/
theorem gap_owed {w : List ℕ} (hw : IsPolygon w) {A H T : ℕ} (hA : A < 3) (hH : H + T < w.length) {p : ℤ} {req : ℕ}
    (hreq : req ≤ crossCount w A p) :
    (if req ≤ placedCr w A H T p then placedCr w A H T p % 2 else req - placedCr w A H T p) ≤ gapCr w A H T p := by
  have h1 := cr_split hw (A := A) hH p
  have h2 := total_even (Gw_step hw hA) (Gw_per (w := w)) p
  rw [← crossCount_eq hw] at h2
  split <;> omega

/-- 1 if the levels x and y are on different sides of the mid-plane p -/
def diff (p x y : ℤ) : ℕ := if (x ≤ p) ↔ (y ≤ p) then 0 else 1

theorem crS_diff {G : ℕ → ℤ} (h1 : Step1 G) (p : ℤ) (a n : ℕ) : diff p (G a) (G (a + n)) ≤ crS G p a n := by
  unfold diff
  split
  · exact Nat.zero_le _
  · rename_i h
    apply crS_pos h1
    unfold side
    intro he
    apply h
    split at he <;> split at he <;> simp_all

theorem crS_three {G : ℕ → ℤ} (h1 : Step1 G) (p : ℤ) (a s t n : ℕ) (hs : s ≤ t) (ht : t ≤ n) :
    diff p (G a) (G (a + s)) + diff p (G (a + s)) (G (a + t)) + diff p (G (a + t)) (G (a + n)) ≤ crS G p a n := by
  have e1 := crS_add G p a s (n - s)
  have e2 := crS_add G p (a + s) (t - s) (n - t)
  rw [show s + (n - s) = n by omega] at e1
  rw [show t - s + (n - t) = n - s by omega, show a + s + (t - s) = a + t by omega] at e2
  have d1 := crS_diff h1 p a s
  have d2 := crS_diff h1 p (a + s) (t - s)
  have d3 := crS_diff h1 p (a + t) (n - t)
  rw [show a + s + (t - s) = a + t by omega] at d2
  rw [show a + t + (n - t) = a + n by omega] at d3
  omega

/-- a gap that reaches the levels l and h crosses each plane as often as one of the two routes, the same for all planes -/
theorem gap_route_planes {w : List ℕ} (hw : IsPolygon w) {A H T : ℕ} (hA : A < 3) (hH : H + T < w.length) {l h : ℤ}
    (hl : ∃ s, s ≤ w.length - T - H ∧ crd A (vtx w (H + s)) = l)
    (hh : ∃ s, s ≤ w.length - T - H ∧ crd A (vtx w (H + s)) = h) :
    (∀ p, diff p (crd A (vtx w H)) l + diff p l h + diff p h (crd A (vtx w (w.length - T))) ≤ gapCr w A H T p) ∨
    (∀ p, diff p (crd A (vtx w H)) h + diff p h l + diff p l (crd A (vtx w (w.length - T))) ≤ gapCr w A H T p) := by
  obtain ⟨s, hs, rfl⟩ := hl
  obtain ⟨t, ht, rfl⟩ := hh
  have g := Gw_step hw hA
  have e : ∀ i, i ≤ w.length → Gw w A i = crd A (vtx w i) := fun i hi => Gw_eq hw hi
  have eT : H + (w.length - T - H) = w.length - T := by omega
  rcases Nat.le_total s t with hst | hst
  · left; intro p
    have := crS_three g p H s t _ hst ht
    rw [eT, e H (by omega), e _ (by omega), e _ (by omega), e _ (by omega)] at this
    exact this
  · right; intro p
    have := crS_three g p H t s _ hst hs
    rw [eT, e H (by omega), e _ (by omega), e _ (by omega), e _ (by omega)] at this
    exact this

/-- **The sum of the owed crossings of an axis is at most the letters of that axis in the gap.** -/
theorem gap_axis {w : List ℕ} (hw : IsPolygon w) {A H T : ℕ} (hA : A < 3) (hH : H + T < w.length) (lo : ℤ) (K : ℕ)
    (f : ℕ → ℤ) (hf : ∀ i, i < K → f i ≤ gapCr w A H T (lo + (i : ℤ))) :
    L42.sumI f K ≤ (countAxis A (gapL w H T) : ℤ) := by
  have hgap := sum_crS_le (Gw w A) lo K H (w.length - T - H)
  rw [tv_congr H (w.length - T - H) (fun t _ h2 => Gw_eq hw (by omega)),
    tv_count hw.2.1 (isCoord_crd hA) H (w.length - T - H) (by omega)] at hgap
  exact le_trans (sumI_le K hf) hgap

/-! ## Travel along an axis -/

theorem moves_eq_tv (g : ℕ → ℤ) (a : ℕ) : ∀ n, (∀ t, t < n → |g (a + (t + 1)) - g (a + t)| ≤ 1) →
    (moves (fun i => g (a + i)) n : ℤ) = tv g a n := by
  intro n
  induction n with
  | zero => intro _; simp [moves, tv]
  | succ n ih =>
    intro h
    have ih' := ih fun t ht => h t (by omega)
    have hb := abs_le.1 (h n (by omega))
    unfold moves at ih' ⊢
    rw [List.range_succ, List.filter_append, List.length_append, tv]
    push_cast
    rw [ih']
    congr 1
    rw [← add_assoc] at hb
    by_cases hc : g (a + n + 1) = g (a + n)
    · simp [← add_assoc, hc]
    · have hd : g (a + (n + 1)) ≠ g (a + n) := by rw [← add_assoc]; exact hc
      have h1 : (List.filter (fun t => decide (g (a + (t + 1)) ≠ g (a + t))) [n]).length = 1 := by
        rw [List.filter_cons_of_pos (by simpa using hd)]; rfl
      rw [h1]
      rcases abs_cases (g (a + n + 1) - g (a + n)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> push_cast <;> omega

/-- the moves of the gap on an axis are its letters on that axis: every lower bound of `window` bounds them -/
theorem gap_moves {w : List ℕ} (hw : IsPolygon w) {A H T : ℕ} (hA : A < 3) (hH : H + T < w.length) :
    (moves (fun i => crd A (gapWalk w H i)) (w.length - T - H) : ℤ) = countAxis A (gapL w H T) := by
  have hstep : ∀ t, t < w.length - T - H → |crd A (vtx w (H + (t + 1))) - crd A (vtx w (H + t))| ≤ 1 := by
    intro t ht
    have := Gw_step hw hA (H + t)
    rw [Gw_eq hw (by omega), Gw_eq hw (by omega)] at this
    rw [abs_le, ← add_assoc]
    omega
  have h1 := moves_eq_tv (fun t => crd A (vtx w t)) H _ hstep
  rw [tv_count hw.2.1 (isCoord_crd hA) H (w.length - T - H) (by omega)] at h1
  exact h1

theorem gap_window {w : List ℕ} (hw : IsPolygon w) {A H T : ℕ} (hA : A < 3) (hH : H + T < w.length) (k : ℕ) (l h : ℤ)
    (b a : ℕ → ℤ) (h1 : l ≤ crd A (vtx w H)) (h2 : crd A (vtx w H) ≤ h) (h3 : l ≤ crd A (vtx w (w.length - T)))
    (h4 : crd A (vtx w (w.length - T)) ≤ h)
    (h5 : ∃ t, t ≤ w.length - T - H ∧ crd A (gapWalk w H t) ≤ l)
    (h6 : ∃ t, t ≤ w.length - T - H ∧ h ≤ crd A (gapWalk w H t))
    (h7 : ∀ j, j < k → b j < l ∧ h < a j) (h8 : ∀ i j, i ≤ j → j < k → b j ≤ b i)
    (h9 : ∀ j, j < k → ∃ t, t ≤ w.length - T - H ∧ (crd A (gapWalk w H t) ≤ b j ∨ a j ≤ crd A (gapWalk w H t))) :
    ∃ i, i ≤ k ∧ ∃ l2 h2 : ℤ, l2 = (if i = 0 then l else b (i - 1)) ∧ h ≤ h2 ∧
      (∀ j, i ≤ j → j < k → a j ≤ h2) ∧
      trav (crd A (vtx w H)) (crd A (vtx w (w.length - T))) l2 h2 ≤ countAxis A (gapL w H T) := by
  have e0 : crd A (gapWalk w H 0) = crd A (vtx w H) := rfl
  have e1 : crd A (gapWalk w H (w.length - T - H)) = crd A (vtx w (w.length - T)) := by
    unfold gapWalk; rw [show H + (w.length - T - H) = w.length - T by omega]
  obtain ⟨i, hi, l2, hh2, c1, c2, c3, -, c5⟩ := window (fun i => crd A (gapWalk w H i)) (w.length - T - H) k l h b a
    (by
      intro t ht
      have := Gw_step hw hA (H + t)
      rw [Gw_eq hw (by omega), Gw_eq hw (by omega)] at this
      show |crd A (vtx w (H + (t + 1))) - crd A (vtx w (H + t))| ≤ 1
      rw [abs_le, ← add_assoc]; omega)
    h1 h2 (by show l ≤ crd A (gapWalk w H _); rw [e1]; exact h3) (by show crd A (gapWalk w H _) ≤ h; rw [e1]; exact h4)
    h5 h6 h7 h8 h9
  refine ⟨i, hi, l2, hh2, c1, c2, c3, ?_⟩
  rw [gap_moves hw hA hH] at c5
  simpa only [e0, e1] using c5

/-! ## The length test -/

/-- lower bounds for the letters of each axis in the gap, rounded up to even totals and ordered as z ≤ y ≤ x, sum to at most
    the length.  So a node where the sum is larger has no extension. -/
theorem three_axes {w : List ℕ} (hs : Survive w) {H T : ℕ} (hH : H + T < w.length) (d : ℕ → ℤ)
    (hd : ∀ A, A < 3 → d A ≤ countAxis A (gapL w H T)) :
    ∃ X Y Z : ℤ, Z % 2 = 0 ∧ Y % 2 = 0 ∧ X % 2 = 0 ∧ countAxis 2 (placed w H T) + d 2 ≤ Z ∧
      countAxis 1 (placed w H T) + d 1 ≤ Y ∧ countAxis 0 (placed w H T) + d 0 ≤ X ∧ Z ≤ Y ∧ Y ≤ X ∧
      X + Y + Z = w.length := by
  have s0 := countAxis_split w (Nat.le_of_lt hH) 0
  have s1 := countAxis_split w (Nat.le_of_lt hH) 1
  have s2 := countAxis_split w (Nat.le_of_lt hH) 2
  have e0 := count_even hs.1 isCoord_x
  have e1 := count_even hs.1 isCoord_y'
  have e2 := count_even hs.1 isCoord_z'
  have hsum := countAxis_sum w hs.1.2.1
  have hord := hs.2.2.2.1
  have d0 := hd 0 (by omega)
  have d1 := hd 1 (by omega)
  have d2 := hd 2 (by omega)
  exact ⟨countAxis 0 w, countAxis 1 w, countAxis 2 w, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩

/-! ## Obligations of the arc rules: a list of cells, one of which is a vertex -/

theorem crank_cells {w : List ℕ} (h : CrankOK w) {i k b c : ℕ} (hi : i < w.length) (hk : 1 ≤ k) (hk2 : k + 2 ≤ w.length)
    (hb : b < 4) (hc : c < 4) (hcb : axis c ≠ axis b) (hu : dir w i = 4)
    (hr : ∀ t, 1 ≤ t → t ≤ k → dir w ((i + t) % w.length) = b) (hd : dir w ((i + k + 1) % w.length) = 5) :
    ∃ x ∈ (List.range (k + 1)).map (fun t => vtx w ((i + 1 + t) % w.length) - unit 4 + unit c), x ∈ vset w := by
  obtain ⟨t, ht, hv⟩ := h i k b c hi hk hk2 hb hc hcb hu hr hd
  exact ⟨_, List.mem_map.2 ⟨t, List.mem_range.2 (by omega), rfl⟩, hv⟩

theorem lib_cells {P : List Pt} {w : List ℕ} (hw : KnotType P w) (hs : Survive w) (hirr : Irred w) (h8 : 8 ≤ w.length)
    (table : List (List ℕ × List V3)) (hok : ∀ e ∈ table, libEntryOk e.1 e.2 = true ∧ e.1.length ≤ 6)
    (e : List ℕ × List V3) (he : e ∈ table) (i : ℕ) (hi : i < w.length) (harc : e.1 = (rotN i w).take e.1.length) :
    ∃ x ∈ e.2.map (fun s => vtx w i + s), x ∈ vset w := by
  obtain ⟨s, hs', hv⟩ := libTable_visit table hok (KnotType P) (knotClass P) w hw hirr h8 hs.2.2.2.1 e he i hi harc
  exact ⟨_, List.mem_map.2 ⟨s, hs', rfl⟩, hv⟩

/-- if w is larger than the canonical word of its mirror image, it has a vertex on the ray beyond its first run -/
theorem ray_cells {w : List ℕ} (h : TauOK w) (hk : key (tauWord w) < key w) :
    ¬ RayFree w ∧ ∃ x ∈ vset w, x.y = 0 ∧ x.z = 0 ∧ (leadE w : ℤ) < x.x := by
  have hr : ¬ RayFree w := fun hr => absurd (h hr) (by omega)
  refine ⟨hr, ?_⟩
  unfold RayFree at hr
  push_neg at hr
  obtain ⟨j, hj, hy, hz, hx⟩ := hr
  exact ⟨vtx w j, (Lean42.Spec.mem_vset _ _).2 ⟨j, hj, rfl⟩, hy, hz, hx⟩

#print axioms four_of_levels
#print axioms tau_four
#print axioms gap_owed
#print axioms gap_route_planes
#print axioms gap_axis
#print axioms gap_window
#print axioms three_axes
#print axioms crank_cells
#print axioms lib_cells
#print axioms ray_cells

end Lean42.MathPath
