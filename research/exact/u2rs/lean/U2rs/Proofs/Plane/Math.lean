import L42.SP.Plane
import L42.SP.State
/-! # The mathematics of the plane-crossing bookkeeping (no Rust object here)

`owedP` is what `Search::owed` computes, as a function of the crossing counts `cr`, the bad levels `bad`, the
reached levels `mn`, `mx` and the tau flag `zr4`.  `owedP_le` is its soundness: for a polygon `w` whose
mid-planes are crossed as often as the requirement table says, the crossings still owed by a node `(H, T)` of
`w` are at most the letters of that axis in the gap.  `req_le` proves the requirement table from `PlaneOK`
(and `OuterRulesP` for `-stair`).

`OuterRulesP`, `BadLevel`, `bad_outer`, `four_of_levels` restate `L42/MathPath/{Main,Cuts}.lean` (MathPath
needs Mathlib of another toolchain and cannot be imported here); `OuterRulesP` is `Lean42.MathPath.OuterRules`
with `cv` and `dist1` unfolded. -/

set_option autoImplicit false

namespace U2rs.Plane
open Lean42.Spec L42 L42.SP

/-! ## The restated rules of MathPath -/

/-- onemax, outer stair and tauz (`Lean42.MathPath.OuterRules`) -/
def OuterRulesP (w : List Nat) : Prop :=
  (∀ (A : Nat) (p : Int), A < 3 → (∀ t, t < w.length → p ≤ crd A (vtx w t)) →
    (∃ t, t < w.length ∧ crd A (vtx w t) = p) → (∃ t, t < w.length ∧ p + 2 ≤ crd A (vtx w t)) →
    4 ≤ crossCount w A p ∨ 4 ≤ crossCount w A (p + 1)) ∧
  (∀ (A : Nat) (q : Int), A < 3 → (∀ t, t < w.length → crd A (vtx w t) ≤ q) →
    (∃ t, t < w.length ∧ crd A (vtx w t) = q) → (∃ t, t < w.length ∧ crd A (vtx w t) ≤ q - 2) →
    4 ≤ crossCount w A (q - 1) ∨ 4 ≤ crossCount w A (q - 2)) ∧
  (∀ (A : Nat) (σ q : Int), A < 3 → (σ = 1 ∨ σ = -1) →
    (∀ t, t < w.length → σ * crd A (vtx w t) ≤ q) → (∃ t, t < w.length ∧ σ * crd A (vtx w t) = q) →
    (∃ t, t < w.length ∧ σ * crd A (vtx w t) < q) →
    crossCount w A (if σ = 1 then q - 1 else -q) < 4 →
    ∃ a m, a < w.length ∧ m + 2 ≤ w.length ∧
      (∀ t, t < w.length → (σ * crd A (vtx w ((a + t) % w.length)) = q ↔ t ≤ m)) ∧
      (m : Int) = Int.natAbs ((vtx w ((a + m) % w.length)).x - (vtx w ((a + 0) % w.length)).x)
        + Int.natAbs ((vtx w ((a + m) % w.length)).y - (vtx w ((a + 0) % w.length)).y)
        + Int.natAbs ((vtx w ((a + m) % w.length)).z - (vtx w ((a + 0) % w.length)).z) ∧
      ∀ i j, i < m → j < m → dir w ((a + i) % w.length) ≠ rev (dir w ((a + j) % w.length))) ∧
  (∀ (k j : Nat), k < w.length → j < w.length → (∀ t, t < w.length → 0 ≤ (vtx w t).z) →
    (∃ t, t < w.length ∧ 0 < (vtx w t).z) → (∀ s, s < k → dir w s = 0) → dir w k ≠ 0 →
    (k = 0 → dir w (w.length - 1) ≠ 1) → (vtx w j).y = 0 → (vtx w j).z = 0 → (k : Int) < (vtx w j).x →
    4 ≤ crossCount w 2 0)

/-- level c is bad: a run of w inside level c uses a direction and its opposite -/
def BadLevel (w : List Nat) (A : Nat) (c : Int) : Prop :=
  ∃ i j, i < j ∧ j < w.length ∧ dir w j = rev (dir w i) ∧ ∀ t, i ≤ t → t ≤ j + 1 → crd A (vtx w t) = c

theorem bad_outer {w : List Nat} (hw : IsPolygon w) (hO : OuterRulesP w) {A : Nat} (hA : A < 3) {σ q : Int}
    (hσ : σ = 1 ∨ σ = -1) (hle : ∀ t, t < w.length → σ * crd A (vtx w t) ≤ q)
    (hlt : ∃ t, t < w.length ∧ σ * crd A (vtx w t) < q) (hb : BadLevel w A (σ * q)) :
    4 ≤ crossCount w A (if σ = 1 then q - 1 else -q) := by
  obtain ⟨i, j, hij, hj, hr, hlev⟩ := hb
  have hσσ : σ * (σ * q) = q := by rcases hσ with rfl | rfl <;> omega
  have hq : ∀ t, i ≤ t → t ≤ j + 1 → σ * crd A (vtx w t) = q := fun t h1 h2 => by rw [hlev t h1 h2, hσσ]
  refine Decidable.byContradiction fun hc => ?_
  obtain ⟨a, m, ha, hm, hrun, -, hno⟩ := hO.2.2.1 A σ q hA hσ hle ⟨i, by omega, hq i (Nat.le_refl _) (by omega)⟩ hlt
    (by omega)
  have pos : ∀ k, i ≤ k → k ≤ j → ∃ s, s < m ∧ (a + s) % w.length = k := by
    intro k h1 h2
    have hk : k < w.length := by omega
    have key : (a + (k + w.length - a) % w.length) % w.length = k := by
      rw [Nat.add_mod_mod, show a + (k + w.length - a) = k + w.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hk]
    have hsl : (k + w.length - a) % w.length < w.length := Nat.mod_lt _ (by omega)
    generalize (k + w.length - a) % w.length = s at key hsl
    have hs : s ≤ m := (hrun s hsl).1 (by rw [key]; exact hq k h1 (by omega))
    refine ⟨s, ?_, key⟩
    have hs1 : s + 1 ≤ m := by
      refine (hrun (s + 1) (by omega)).1 ?_
      have e : (a + (s + 1)) % w.length = (k + 1) % w.length := by
        rw [← Nat.add_assoc, Nat.add_mod, key, Nat.add_mod k 1, Nat.mod_eq_of_lt hk]
      have hq1 := hq (k + 1) (by omega) (by omega)
      rw [e]
      by_cases h : k + 1 < w.length
      · rw [Nat.mod_eq_of_lt h]; exact hq1
      · have hkn : k + 1 = w.length := by omega
        rw [hkn, hw.2.2.1] at hq1
        rw [hkn, Nat.mod_self, vtx_zero]; exact hq1
    omega
  obtain ⟨si, hsi, ei⟩ := pos i (Nat.le_refl _) (by omega)
  obtain ⟨sj, hsj, ej⟩ := pos j (by omega) (Nat.le_refl _)
  have := hno sj si hsj hsi
  rw [ei, ej] at this
  exact this hr

/-- a plane between two reached levels is crossed at least twice -/
theorem two_of_levels {w : List Nat} (hw : IsPolygon w) {A : Nat} (hA : A < 3) {p : Int}
    (h1 : ∃ t, t < w.length ∧ crd A (vtx w t) ≤ p) (h2 : ∃ t, t < w.length ∧ p < crd A (vtx w t)) :
    2 ≤ crossCount w A p := by
  obtain ⟨t1, h1, e1⟩ := h1
  obtain ⟨t2, h2, e2⟩ := h2
  rw [crossCount_eq hw]
  have a := total_even (Gw_step hw hA) Gw_per p
  have b := total_pos (Gw_step hw hA) Gw_per (by omega) p (t1 := t1) (t2 := t2)
    (by rw [Gw_eq hw (by omega)]; exact e1) (by rw [Gw_eq hw (by omega)]; exact e2)
  omega

/-- **The requirement table of the search** for the planes that need four crossings. -/
theorem four_of_levels {w : List Nat} (hw : IsPolygon w) (hpl : PlaneOK w) (hO : OuterRulesP w) {A : Nat}
    (hA : A < 3) {mn mx p : Int} (hmn : ∃ t, t < w.length ∧ crd A (vtx w t) ≤ mn)
    (hmx : ∃ t, t < w.length ∧ mx ≤ crd A (vtx w t))
    (h : (p = mn ∧ mn + 2 ≤ mx ∧ BadLevel w A mn) ∨
      (p + 1 = mx ∧ mn + 2 ≤ mx ∧ BadLevel w A mx) ∨
      (p = mn ∧ mx = mn + 1 ∧ BadLevel w A mn ∧ BadLevel w A mx)) :
    4 ≤ crossCount w A p := by
  obtain ⟨t1, h1, e1⟩ := hmn
  obtain ⟨t2, h2, e2⟩ := hmx
  have low : mn + 1 ≤ mx → BadLevel w A mn →
      (∃ t, t < w.length ∧ crd A (vtx w t) < mn) ∨ 4 ≤ crossCount w A mn := by
    intro hlt hb
    by_cases hc : ∃ t, t < w.length ∧ crd A (vtx w t) < mn
    · exact Or.inl hc
    · right
      have hc' : ∀ t, t < w.length → mn ≤ crd A (vtx w t) := fun t ht =>
        Int.not_lt.1 fun h => hc ⟨t, ht, h⟩
      have := bad_outer hw hO hA (σ := -1) (q := -mn) (Or.inr rfl) (fun t ht => by have := hc' t ht; omega)
        ⟨t2, h2, by omega⟩ (by rw [show (-1 : Int) * -mn = mn by omega]; exact hb)
      rwa [if_neg (by omega), show - -mn = mn by omega] at this
  have high : mn + 1 ≤ mx → BadLevel w A mx →
      (∃ t, t < w.length ∧ mx < crd A (vtx w t)) ∨ 4 ≤ crossCount w A (mx - 1) := by
    intro hlt hb
    by_cases hc : ∃ t, t < w.length ∧ mx < crd A (vtx w t)
    · exact Or.inl hc
    · right
      have hc' : ∀ t, t < w.length → crd A (vtx w t) ≤ mx := fun t ht =>
        Int.not_lt.1 fun h => hc ⟨t, ht, h⟩
      have := bad_outer hw hO hA (σ := 1) (q := mx) (Or.inl rfl) (fun t ht => by have := hc' t ht; omega)
        ⟨t1, h1, by omega⟩ (by rw [Int.one_mul]; exact hb)
      rwa [if_pos rfl] at this
  rcases h with ⟨rfl, hb, hbad⟩ | ⟨hp, hb, hbad⟩ | ⟨rfl, hb, hb1, hb2⟩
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

/-! ## What `owed` computes -/

/-- the requirement of the mid-plane p (the Rust `req`) -/
def reqB (stair : Bool) (zr4 : Int) (a : Nat) (bad : Int → Bool) (mn mx p : Int) : Int :=
  let r0 : Int := if mn < p ∧ p < mx - 1 then 4 else 2
  let r1 : Int := if stair = true ∧ r0 = 2 then
      (if mx - mn = 1 then (if bad mn = true ∧ bad mx = true then 4 else r0)
       else if p = mn then (if bad mn = true then 4 else r0)
       else if bad mx = true then 4 else r0)
    else r0
  if a = 2 ∧ zr4 ≠ 0 ∧ p = 0 then 4 else r1

theorem reqB_cases (stair : Bool) (zr4 : Int) (a : Nat) (bad : Int → Bool) (mn mx p : Int) :
    reqB stair zr4 a bad mn mx p = 2 ∨ reqB stair zr4 a bad mn mx p = 4 := by
  unfold reqB; dsimp only; repeat' split
  all_goals omega

/-- the crossings owed by the mid-planes mn, ..., mn + K - 1 -/
def owedK (stair : Bool) (zr4 : Int) (a : Nat) (cr : Int → Int) (bad : Int → Bool) (mn mx : Int) (K : Nat) : Int :=
  sumI (fun i => owe (cr (mn + (i : Int))) (reqB stair zr4 a bad mn mx (mn + (i : Int)))) K

/-- `Search::owed` -/
def owedP (stair : Bool) (zr4 : Int) (a : Nat) (cr : Int → Int) (bad : Int → Bool) (mn mx : Int) : Int :=
  owedK stair zr4 a cr bad mn mx (mx - mn).toNat

theorem owedK_succ (stair : Bool) (zr4 : Int) (a : Nat) (cr : Int → Int) (bad : Int → Bool) (mn mx : Int) (K : Nat) :
    owedK stair zr4 a cr bad mn mx (K + 1) = owedK stair zr4 a cr bad mn mx K +
      owe (cr (mn + (K : Int))) (reqB stair zr4 a bad mn mx (mn + (K : Int))) := rfl

theorem owe_bounds {c req : Int} (hc : 0 ≤ c) (hr : req = 2 ∨ req = 4) : 0 ≤ owe c req ∧ owe c req ≤ 4 := by
  unfold owe; split <;> omega

theorem owedK_bounds (stair : Bool) (zr4 : Int) (a : Nat) (cr : Int → Int) (bad : Int → Bool) (mn mx : Int)
    (hcr : ∀ p, 0 ≤ cr p) : ∀ K, 0 ≤ owedK stair zr4 a cr bad mn mx K ∧ owedK stair zr4 a cr bad mn mx K ≤ 4 * K
  | 0 => by simp [owedK, sumI]
  | K + 1 => by
    have ih := owedK_bounds stair zr4 a cr bad mn mx hcr K
    have := owe_bounds (hcr (mn + K)) (reqB_cases stair zr4 a bad mn mx (mn + K))
    rw [owedK_succ]; omega

/-! ## Soundness of `owedP` at a node of w -/

/-- the levels on axis a of the placed chain v_{N-T}, ..., v_N = v_0, ..., v_H -/
def chainOf (w : List Nat) (a H T : Nat) : List Int :=
  (List.range (H + T + 1)).map fun m => Gw w a (w.length - T + m)

theorem chainOf_ne (w : List Nat) (a H T : Nat) : chainOf w a H T ≠ [] := by simp [chainOf]

theorem chainOf_vertex {w : List Nat} {a H T : Nat} (hn : 0 < w.length) {x : Int} (h : x ∈ chainOf w a H T) :
    ∃ t, t < w.length ∧ crd a (vtx w t) = x := by
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 h
  exact ⟨_, Nat.mod_lt _ hn, rfl⟩

theorem owedP_le {w : List Nat} (hw : IsPolygon w) {a H T : Nat} (ha : a < 3) (hH : H + T < w.length)
    (stair : Bool) (zr4 : Int) (cr : Int → Int) (bad : Int → Bool) (mn mx : Int)
    (hcr : ∀ p, mn ≤ p → p < mx → cr p = (crossL (chainOf w a H T) p : Int))
    (hreq : ∀ p, mn ≤ p → p < mx → reqB stair zr4 a bad mn mx p ≤ (crossCount w a p : Int)) :
    owedP stair zr4 a cr bad mn mx ≤ (countAxis a (gapL w H T) : Int) := by
  have h1 := Gw_step hw ha
  have hP := Gw_per (w := w) (A := a)
  have hgap := sum_crS_le (Gw w a) mn (mx - mn).toNat H (w.length - T - H)
  rw [tv_congr H (w.length - T - H) (fun t _ h2 => Gw_eq hw (by omega)),
    tv_count hw.2.1 (isCoord_crd ha) H (w.length - T - H) (by omega)] at hgap
  refine Int.le_trans (sumI_le _ (fun i hi' => ?_)) hgap
  have hi2 : (i : Int) < mx - mn := Int.lt_toNat.1 hi'
  have hp1 : mn ≤ mn + (i : Int) := by omega
  have hp2 : mn + (i : Int) < mx := by omega
  generalize mn + (i : Int) = p at hp1 hp2
  have hpl' : crossL (chainOf w a H T) p = crS (Gw w a) p (w.length - T) (H + T) :=
    crossL_range (Gw w a) p (H + T) (w.length - T)
  have hsplit := crS_add (Gw w a) p H (w.length - T - H) (H + T)
  rw [show w.length - T - H + (H + T) = w.length by omega, crS_shift hP,
    show H + (w.length - T - H) = w.length - T by omega] at hsplit
  have hev := total_even h1 hP p
  have hr := hreq p hp1 hp2
  rw [crossCount_eq hw] at hr
  rw [hcr p hp1 hp2, hpl']
  have := reqB_cases stair zr4 a bad mn mx p
  unfold owe
  split <;> omega

/-- the requirement table holds for w: the levels mn and mx are reached, the bad flags are bad levels of w,
    and the tau flag comes with four crossings of z = 1/2 -/
theorem req_le {w : List Nat} (hw : IsPolygon w) (hpl : PlaneOK w) {a : Nat} (ha : a < 3)
    (stair : Bool) (hO : stair = true → OuterRulesP w) (zr4 : Int)
    (hz : a = 2 → zr4 ≠ 0 → 4 ≤ crossCount w 2 0)
    (bad : Int → Bool) (mn mx : Int) (hbad : stair = true → ∀ c, bad c = true → BadLevel w a c)
    (hmn : ∃ t, t < w.length ∧ crd a (vtx w t) ≤ mn) (hmx : ∃ t, t < w.length ∧ mx ≤ crd a (vtx w t))
    (p : Int) (hp1 : mn ≤ p) (hp2 : p < mx) :
    reqB stair zr4 a bad mn mx p ≤ (crossCount w a p : Int) := by
  have two : 2 ≤ crossCount w a p := by
    obtain ⟨t1, h1, e1⟩ := hmn
    obtain ⟨t2, h2, e2⟩ := hmx
    exact two_of_levels hw ha ⟨t1, h1, by omega⟩ ⟨t2, h2, by omega⟩
  have int4 : mn < p → p < mx - 1 → 4 ≤ crossCount w a p := by
    intro h3 h4
    obtain ⟨t1, h1, e1⟩ := hmn
    obtain ⟨t2, h2, e2⟩ := hmx
    exact hpl a ha p ⟨t1, h1, by omega⟩ ⟨t2, h2, by omega⟩
  unfold reqB
  dsimp only
  by_cases hzc : a = 2 ∧ zr4 ≠ 0 ∧ p = 0
  · rw [if_pos hzc]
    have := hz hzc.1 hzc.2.1
    obtain ⟨rfl, -, rfl⟩ := hzc
    omega
  rw [if_neg hzc]
  by_cases hi : mn < p ∧ p < mx - 1
  · have := int4 hi.1 hi.2
    rw [if_pos hi, if_neg (by omega)]; omega
  rw [if_neg hi]
  by_cases hs : stair = true
  · have hO := hO hs
    have hb := hbad hs
    rw [if_pos ⟨hs, rfl⟩]
    by_cases h1 : mx - mn = 1
    · rw [if_pos h1]
      by_cases h2 : bad mn = true ∧ bad mx = true
      · have := four_of_levels hw hpl hO ha (p := p) hmn hmx
          (Or.inr (Or.inr ⟨by omega, by omega, hb _ h2.1, hb _ h2.2⟩))
        rw [if_pos h2]; omega
      · rw [if_neg h2]; omega
    rw [if_neg h1]
    by_cases h2 : p = mn
    · rw [if_pos h2]
      by_cases h3 : bad mn = true
      · have := four_of_levels hw hpl hO ha (p := p) hmn hmx (Or.inl ⟨h2, by omega, hb _ h3⟩)
        rw [if_pos h3]; omega
      · rw [if_neg h3]; omega
    rw [if_neg h2]
    by_cases h3 : bad mx = true
    · have := four_of_levels hw hpl hO ha (p := p) hmn hmx (Or.inr (Or.inl ⟨by omega, by omega, hb _ h3⟩))
      rw [if_pos h3]; omega
    · rw [if_neg h3]; omega
  · rw [if_neg (fun h => hs h.1)]; omega

end U2rs.Plane
