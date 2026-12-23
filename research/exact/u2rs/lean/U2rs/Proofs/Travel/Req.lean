import U2rs.Proofs.Travel.Plane
import L42.NF.Tau
/-! # The crossing requirements of the search, from the rules of the maths

`cv`, `dist1`, `OuterRules`, `BadLevel`, `bad_outer`, `four_of_levels`, `two_of_levels` and `tau_four` are
verbatim copies of `lean44/L42` (`LemmaM/Defs.lean`, `MathPath/Main.lean`, `MathPath/Cuts.lean`): the package
`l42ci` that this project depends on does not build them.  `planeState_req` then gives the field `hreq` of
`PlaneState` from `PlaneOK`, `OuterRules` and what `badl` and `zr4` say about the word. -/

set_option maxRecDepth 20000
open Lean42 Lean42.Spec L42 L42.SP

namespace U2rs.Travel

/-- copy of `Lean42.LemmaM.cv` -/
def cv (w : List ℕ) (a t : ℕ) : V3 := vtx w ((a + t) % w.length)

/-- copy of `Lean42.LemmaM.dist1` -/
def dist1 (u v : V3) : ℤ := |u.x - v.x| + |u.y - v.y| + |u.z - v.z|

/-- onemax, outer stair and tauz, as properties of one word -/
def OuterRules (w : List ℕ) : Prop :=
  (∀ (A : ℕ) (p : ℤ), A < 3 → (∀ t, t < w.length → p ≤ crd A (vtx w t)) →
    (∃ t, t < w.length ∧ crd A (vtx w t) = p) → (∃ t, t < w.length ∧ p + 2 ≤ crd A (vtx w t)) →
    4 ≤ crossCount w A p ∨ 4 ≤ crossCount w A (p + 1)) ∧
  (∀ (A : ℕ) (q : ℤ), A < 3 → (∀ t, t < w.length → crd A (vtx w t) ≤ q) →
    (∃ t, t < w.length ∧ crd A (vtx w t) = q) → (∃ t, t < w.length ∧ crd A (vtx w t) ≤ q - 2) →
    4 ≤ crossCount w A (q - 1) ∨ 4 ≤ crossCount w A (q - 2)) ∧
  (∀ (A : ℕ) (σ q : ℤ), A < 3 → (σ = 1 ∨ σ = -1) →
    (∀ t, t < w.length → σ * crd A (vtx w t) ≤ q) → (∃ t, t < w.length ∧ σ * crd A (vtx w t) = q) →
    (∃ t, t < w.length ∧ σ * crd A (vtx w t) < q) →
    crossCount w A (if σ = 1 then q - 1 else -q) < 4 →
    ∃ a m, a < w.length ∧ m + 2 ≤ w.length ∧
      (∀ t, t < w.length → (σ * crd A (cv w a t) = q ↔ t ≤ m)) ∧
      (m : ℤ) = dist1 (cv w a m) (cv w a 0) ∧
      ∀ i j, i < m → j < m → dir w ((a + i) % w.length) ≠ rev (dir w ((a + j) % w.length))) ∧
  (∀ (k j : ℕ), k < w.length → j < w.length → (∀ t, t < w.length → 0 ≤ (vtx w t).z) →
    (∃ t, t < w.length ∧ 0 < (vtx w t).z) → (∀ s, s < k → dir w s = 0) → dir w k ≠ 0 →
    (k = 0 → dir w (w.length - 1) ≠ 1) → (vtx w j).y = 0 → (vtx w j).z = 0 → (k : ℤ) < (vtx w j).x →
    4 ≤ crossCount w 2 0)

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
        rw [hkn, Nat.mod_self, Lean42.Spec.vtx_zero]; exact hq1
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
    · rw [Lean42.Spec.vtx_zero]; exact le_refl (0 : ℤ)
    · rcases hs.2.1 t h0 ht with h | h
      · omega
      · omega
  · intro h0 h1
    have ho := hs.2.2.1
    have := leadE_zero_dir w (by omega) h0
    rw [h1] at ho
    have : rev 1 = 0 := rfl
    omega

/-- what the state says about the rules of the word, on axis `q` -/
structure WordPlanes (s : Srch) (w : List Nat) (q : Nat) : Prop where
  /-- both ends of the range are reached by the polygon -/
  hmn : ∃ t, t < w.length ∧ crd q (vtx w t) ≤ mnS s q
  hmx : ∃ t, t < w.length ∧ mxS s q ≤ crd q (vtx w t)
  /-- `-stair`: a level marked bad is bad in the word -/
  hbad : s.c.stair = true → ∀ c, (c = mnS s q ∨ c = mxS s q) → badB s q c → BadLevel w q c
  /-- `-tauz`: `zr4` is set only when the word meets the tau ray -/
  htau : q = 2 → s.zr4.val ≠ 0 → ¬ RayFree w

/-- **every requirement of the search is met by the polygon** -/
theorem planeState_req {s : Srch} {w : List Nat} (hS : Survive w) (hpl : PlaneOK w) (hO : OuterRules w)
    {q : Nat} (hq : q < 3) (hw : WordPlanes s w q) (p : Int) (h1 : mnS s q ≤ p) (h2 : p < mxS s q) :
    req s q p (mnS s q) (mxS s q) ≤ (crossCount w q p : Int) := by
  have hp := hS.1
  have h4 := four_of_levels hp hpl hO hq hw.hmn hw.hmx (p := p)
  have h2' : 2 ≤ crossCount w q p := by
    obtain ⟨t1, a1, e1⟩ := hw.hmn
    obtain ⟨t2, a2, e2⟩ := hw.hmx
    exact two_of_levels hp hq ⟨t1, a1, by omega⟩ ⟨t2, a2, by omega⟩
  unfold req
  dsimp only
  generalize hbase : (if mnS s q < p ∧ p < mxS s q - 1 then (4 : Int) else 2) = base
  split
  · rename_i htz
    obtain ⟨hq2, hz, hp0⟩ := htz
    have hup : ∃ t, t < w.length ∧ 0 < (vtx w t).z := by
      obtain ⟨t, a1, e1⟩ := hw.hmx
      refine ⟨t, a1, ?_⟩
      have : crd q (vtx w t) = (vtx w t).z := by simp [crd, hq2]
      omega
    have := tau_four hS hO (hw.htau hq2 hz) hup
    rw [hq2, hp0]; omega
  · have inner : (mnS s q < p ∧ p < mxS s q - 1) → 4 ≤ crossCount w q p :=
      fun h => h4 (Or.inl ⟨h.1, by omega⟩)
    split
    · rename_i hst
      obtain ⟨hst, hb2⟩ := hst
      have bad := hw.hbad hst
      split
      · rename_i h1w
        split
        · rename_i hb
          have := h4 (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, bad _ (Or.inl rfl) hb.1,
            bad _ (Or.inr rfl) hb.2⟩)))
          omega
        · omega
      · rename_i h1w
        split
        · rename_i hpm
          split
          · rename_i hb
            have := h4 (Or.inr (Or.inl ⟨hpm, by omega, bad _ (Or.inl rfl) hb⟩))
            omega
          · omega
        · rename_i hpm
          split
          · rename_i hb
            have e : p + 1 = mxS s q := by
              by_contra hne
              have : mnS s q < p ∧ p < mxS s q - 1 := by omega
              rw [if_pos this] at hbase
              omega
            have := h4 (Or.inr (Or.inr (Or.inl ⟨e, by omega, bad _ (Or.inr rfl) hb⟩)))
            omega
          · omega
    · split at hbase
      · rename_i h
        have := inner h
        omega
      · omega

/-- `PlaneState` from the rules of the maths -/
theorem planeState_of_rules {s : Srch} {w : List Nat} {H T q : Nat} (hS : Survive w) (hpl : PlaneOK w)
    (hO : OuterRules w) (hq : q < 3) (hw : WordPlanes s w q)
    (h1 : -32 ≤ mnS s q) (h2 : mnS s q ≤ 31) (h3 : -32 ≤ mxS s q) (h4 : mxS s q ≤ 31)
    (hcr : ∀ p, mnS s q ≤ p → p < mxS s q → cr s q p = (crS (Gw w q) p (w.length - T) (H + T) : Int)) :
    PlaneState s w H T q :=
  ⟨h1, h2, h3, h4, hcr, fun p a b => planeState_req hS hpl hO hq hw p a b⟩

end U2rs.Travel
