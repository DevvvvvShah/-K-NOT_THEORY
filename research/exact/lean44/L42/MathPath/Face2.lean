/-
  F1 and F2 for every axis, both sides, and arcs that run through the starting vertex (`-face`, `-plane4`,
  `-cycleaf`).  A shortest word of a knot class has no arc in an outermost level of an axis that is 4 or more longer than
  the distance of its ends; so a plane with such an arc has vertices of the polygon strictly on both sides.
-/
import L42.MathPath.Defs

namespace Lean42.MathPath
open Lean42 Lean42.Spec Lean42.LemmaM

/-- `FaceArc` for axis A and side σ (σ = 1: lowest level, σ = -1: highest level) -/
def FaceArcG (w : List ℕ) (A : ℕ) (σ : ℤ) (i j : ℕ) : Prop :=
  i < j ∧ j ≤ w.length ∧ j - i < w.length ∧
  (∀ k, k < w.length → σ * crd A (vtx w i) ≤ σ * crd A (vtx w k)) ∧
  (∀ k, i ≤ k → k ≤ j → crd A (vtx w k) = crd A (vtx w i)) ∧
  4 + L42.Face.l1 (vtx w i) (vtx w j) ≤ j - i

theorem v3_ext' {a b : V3} (h1 : a.x = b.x) (h2 : a.y = b.y) (h3 : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

theorem verts_map (f : ℕ → ℕ) (g : V3 → V3) (hadd : ∀ a b, g (a + b) = g a + g b)
    (hu : ∀ d, d < 6 → unit (f d) = g (unit d)) :
    ∀ (w : List ℕ) (v : V3), (∀ d ∈ w, d < 6) → vertsFrom (g v) (w.map f) = (vertsFrom v w).map g
  | [], v, _ => rfl
  | d :: w, v, h => by
    simp only [List.map_cons, vertsFrom]
    rw [hu d (h d (by simp)), ← hadd, verts_map f g hadd hu w _ fun e he => h e (by simp [he])]

theorem vtx_map (f : ℕ → ℕ) (g : V3 → V3) (hadd : ∀ a b, g (a + b) = g a + g b) (h0 : g 0 = 0)
    (hu : ∀ d, d < 6 → unit (f d) = g (unit d)) (w : List ℕ) (h : ∀ d ∈ w, d < 6) (t : ℕ) :
    vtx (w.map f) t = g (vtx w t) := by
  unfold vtx verts
  have e := verts_map f g hadd hu w 0 h
  rw [h0] at e
  rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (vertsFrom 0 w)[t]? <;> simp [h0]

/-- a lattice symmetry that turns axis A with sign σ into the z-axis -/
theorem exists_sym (A : ℕ) (σ : ℤ) (hA : A < 3) (hσ : σ = 1 ∨ σ = -1) :
    ∃ (f : ℕ → ℕ) (g : V3 → V3), IsSym f ∧ (∀ a b, g (a + b) = g a + g b) ∧ g 0 = 0 ∧
      (∀ d, d < 6 → unit (f d) = g (unit d)) ∧ (∀ v, (g v).z = σ * crd A v) ∧
      ∀ a b, L42.Face.l1 (g a) (g b) = L42.Face.l1 a b := by
  let tb : List ℕ → ℕ → ℕ := fun l d => l.getD d 0
  have sym : ∀ l : List ℕ, (∀ d, d < 6 → tb l d < 6) → (∀ a, a < 6 → ∀ b, b < 6 → tb l a = tb l b → a = b) →
      (∀ d, d < 6 → tb l (rev d) = rev (tb l d)) → IsSym (tb l) :=
    fun l h1 h2 h3 => ⟨h1, fun a b ha hb => h2 a ha b hb, h3⟩
  have key : ∀ (l : List ℕ) (g : V3 → V3), IsSym (tb l) → (∀ a b, g (a + b) = g a + g b) → g 0 = 0 →
      (∀ d, d < 6 → unit (tb l d) = g (unit d)) → (∀ v, (g v).z = σ * crd A v) →
      (∀ a b, L42.Face.l1 (g a) (g b) = L42.Face.l1 a b) → _ :=
    fun l g h1 h2 h3 h4 h5 h6 =>
      (⟨tb l, g, h1, h2, h3, h4, h5, h6⟩ : ∃ (f : ℕ → ℕ) (g : V3 → V3), IsSym f ∧
        (∀ a b, g (a + b) = g a + g b) ∧ g 0 = 0 ∧
        (∀ d, d < 6 → unit (f d) = g (unit d)) ∧ (∀ v, (g v).z = σ * crd A v) ∧
        ∀ a b, L42.Face.l1 (g a) (g b) = L42.Face.l1 a b)
  have hA' : A = 0 ∨ A = 1 ∨ A = 2 := by omega
  rcases hA' with rfl | rfl | rfl <;> rcases hσ with rfl | rfl
  · refine key [4, 5, 2, 3, 0, 1] (fun v => ⟨v.z, v.y, v.x⟩) (sym _ (by decide) (by decide) (by decide)) ?_ rfl (by decide) ?_ ?_
    · intro a b; rfl
    · intro v; simp [crd]
    · intro a b; simp only [L42.Face.l1]; omega
  · refine key [5, 4, 2, 3, 0, 1] (fun v => ⟨v.z, v.y, -v.x⟩) (sym _ (by decide) (by decide) (by decide)) ?_ rfl (by decide) ?_ ?_
    · intro a b; apply v3_ext' <;> simp <;> omega
    · intro v; simp [crd]
    · intro a b; simp only [L42.Face.l1]; omega
  · refine key [0, 1, 4, 5, 2, 3] (fun v => ⟨v.x, v.z, v.y⟩) (sym _ (by decide) (by decide) (by decide)) ?_ rfl (by decide) ?_ ?_
    · intro a b; rfl
    · intro v; simp [crd]
    · intro a b; simp only [L42.Face.l1]; omega
  · refine key [0, 1, 5, 4, 2, 3] (fun v => ⟨v.x, v.z, -v.y⟩) (sym _ (by decide) (by decide) (by decide)) ?_ rfl (by decide) ?_ ?_
    · intro a b; apply v3_ext' <;> simp <;> omega
    · intro v; simp [crd]
    · intro a b; simp only [L42.Face.l1]; omega
  · refine key [0, 1, 2, 3, 4, 5] (fun v => v) (sym _ (by decide) (by decide) (by decide)) ?_ rfl (by decide) ?_ ?_
    · intro a b; rfl
    · intro v; simp [crd]
    · intro a b; rfl
  · refine key [0, 1, 2, 3, 5, 4] (fun v => ⟨v.x, v.y, -v.z⟩) (sym _ (by decide) (by decide) (by decide)) ?_ rfl (by decide) ?_ ?_
    · intro a b; apply v3_ext' <;> simp <;> omega
    · intro v; simp [crd]
    · intro a b; simp only [L42.Face.l1]; omega

/-- F1 for every axis and side -/
theorem no_faceG {T : List ℕ → Prop} (hT : KnotClass T) {w : List ℕ} (hw : T w)
    (hmin : ∀ u, T u → w.length ≤ u.length) {A : ℕ} {σ : ℤ} (hA : A < 3) (hσ : σ = 1 ∨ σ = -1)
    (i j : ℕ) : ¬ FaceArcG w A σ i j := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨f, g, hf, hadd, h0, hu, hz, hl⟩ := exists_sym A σ hA hσ
  have hv := vtx_map f g hadd h0 hu w (hT.polygon w hw).2.1
  obtain ⟨u, huT, hlt⟩ := L42.Face.faceHyp_of hT (w.map f) i j (hT.sym f w hf hw)
    ⟨h1, by simpa using h2, by simpa using h3, fun k hk => by
        rw [hv, hv, hz, hz]; exact h4 k (by simpa using hk),
      fun k hk1 hk2 => by rw [hv, hv, hz, hz, h5 k hk1 hk2], by rw [hv, hv, hl]; exact h6⟩
  have := hmin u huT
  rw [List.length_map] at hlt
  omega

/-- the same for the word read from any starting vertex: arcs may run through v_0 -/
theorem no_faceG_cyclic {T : List ℕ → Prop} (hT : KnotClass T) {w : List ℕ} (hw : T w)
    (hmin : ∀ u, T u → w.length ≤ u.length) {A : ℕ} {σ : ℤ} (hA : A < 3) (hσ : σ = 1 ∨ σ = -1)
    (a i j : ℕ) : ¬ FaceArcG (rotate1^[a] w) A σ i j := by
  have h : ∀ a, T (rotate1^[a] w) ∧ (rotate1^[a] w).length = w.length := by
    intro a
    induction a with
    | zero => exact ⟨hw, rfl⟩
    | succ a ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hT.rot _ ih.1, by rw [length_rotate1]; exact ih.2⟩
  exact no_faceG hT (h a).1 (fun u hu => by rw [(h a).2]; exact hmin u hu) hA hσ i j

/-- F2: a plane that contains an arc 4 or more longer than the distance of its ends has vertices strictly on both sides -/
theorem plane4 {T : List ℕ → Prop} (hT : KnotClass T) {w : List ℕ} (hw : T w)
    (hmin : ∀ u, T u → w.length ≤ u.length) {A : ℕ} (hA : A < 3) {a i j : ℕ}
    (h1 : i < j) (h2 : j ≤ (rotate1^[a] w).length) (h3 : j - i < (rotate1^[a] w).length)
    (h5 : ∀ k, i ≤ k → k ≤ j → crd A (vtx (rotate1^[a] w) k) = crd A (vtx (rotate1^[a] w) i))
    (h6 : 4 + L42.Face.l1 (vtx (rotate1^[a] w) i) (vtx (rotate1^[a] w) j) ≤ j - i) :
    (∃ k, k < (rotate1^[a] w).length ∧ crd A (vtx (rotate1^[a] w) k) < crd A (vtx (rotate1^[a] w) i)) ∧
    (∃ k, k < (rotate1^[a] w).length ∧ crd A (vtx (rotate1^[a] w) i) < crd A (vtx (rotate1^[a] w) k)) := by
  constructor
  · by_contra h
    push_neg at h
    exact no_faceG_cyclic hT hw hmin hA (Or.inl rfl) a i j
      ⟨h1, h2, h3, fun k hk => by have := h k hk; omega, h5, h6⟩
  · by_contra h
    push_neg at h
    exact no_faceG_cyclic hT hw hmin hA (Or.inr rfl) a i j
      ⟨h1, h2, h3, fun k hk => by have := h k hk; omega, h5, h6⟩

end Lean42.MathPath
