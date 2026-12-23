import Lean42.GenDef

set_option autoImplicit false

namespace Lean42
namespace Opn

/-! ## 0. Small-parameter calculus over `ℚ`

`Ev P` says: `P ε` holds for all `ε` with `0 < ε < δ` for some `δ > 0`.  A function `f` is `Good` when it is
Lipschitz at `0` on a small interval, `|f ε - f 0| ≤ K ε`.  Products, sums, quotients (with nonzero value at
`0`) of good functions are good, and a good function with nonzero value at `0` keeps its sign for small `ε`. -/

def Good (f : ℚ → ℚ) : Prop :=
  ∃ K δ : ℚ, 0 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : ℚ, 0 ≤ ε → ε ≤ δ → |f ε - f 0| ≤ K * ε

theorem good_const (c : ℚ) : Good (fun _ => c) :=
  ⟨0, 1, le_refl _, one_pos, le_refl _, fun ε _ _ => by simp⟩

theorem good_id : Good (fun ε : ℚ => ε) :=
  ⟨1, 1, zero_le_one, one_pos, le_refl _, fun ε h0 _ => by simp [abs_of_nonneg h0]⟩

theorem good_add {f g : ℚ → ℚ} (hf : Good f) (hg : Good g) : Good (fun ε => f ε + g ε) := by
  obtain ⟨Kf, δf, hKf, hδf, hδf1, hf⟩ := hf
  obtain ⟨Kg, δg, hKg, hδg, hδg1, hg⟩ := hg
  refine ⟨Kf + Kg, min δf δg, add_nonneg hKf hKg, lt_min hδf hδg,
    (min_le_left _ _).trans hδf1, fun ε h0 h1 => ?_⟩
  have e1 := hf ε h0 (h1.trans (min_le_left _ _))
  have e2 := hg ε h0 (h1.trans (min_le_right _ _))
  have h3 : |(f ε + g ε) - (f 0 + g 0)| ≤ |f ε - f 0| + |g ε - g 0| := by
    rw [show (f ε + g ε) - (f 0 + g 0) = (f ε - f 0) + (g ε - g 0) by ring]
    exact abs_add_le _ _
  show |(f ε + g ε) - (f 0 + g 0)| ≤ (Kf + Kg) * ε
  have h4 : (Kf + Kg) * ε = Kf * ε + Kg * ε := by ring
  linarith

theorem good_neg {f : ℚ → ℚ} (hf : Good f) : Good (fun ε => -f ε) := by
  obtain ⟨K, δ, hK, hδ, hδ1, hf⟩ := hf
  refine ⟨K, δ, hK, hδ, hδ1, fun ε h0 h1 => ?_⟩
  show |-f ε - -f 0| ≤ K * ε
  rw [show -f ε - -f 0 = -(f ε - f 0) by ring, abs_neg]
  exact hf ε h0 h1

theorem good_sub {f g : ℚ → ℚ} (hf : Good f) (hg : Good g) : Good (fun ε => f ε - g ε) := by
  have h : (fun ε => f ε - g ε) = fun ε => f ε + -g ε := funext fun ε => sub_eq_add_neg _ _
  rw [h]
  exact good_add hf (good_neg hg)

theorem good_mul {f g : ℚ → ℚ} (hf : Good f) (hg : Good g) : Good (fun ε => f ε * g ε) := by
  obtain ⟨Kf, δf, hKf, hδf, hδf1, hf⟩ := hf
  obtain ⟨Kg, δg, hKg, hδg, hδg1, hg⟩ := hg
  refine ⟨Kf * (|g 0| + Kg) + |f 0| * Kg, min δf δg,
    add_nonneg (mul_nonneg hKf (add_nonneg (abs_nonneg _) hKg)) (mul_nonneg (abs_nonneg _) hKg),
    lt_min hδf hδg, (min_le_left _ _).trans hδf1, fun ε h0 h1 => ?_⟩
  have hε1 : ε ≤ δf := h1.trans (min_le_left _ _)
  have hε2 : ε ≤ δg := h1.trans (min_le_right _ _)
  have e1 := hf ε h0 hε1
  have e2 := hg ε h0 hε2
  have hε3 : ε ≤ 1 := hε1.trans hδf1
  have hgb : |g ε| ≤ |g 0| + Kg := by
    have h5 : |g ε| ≤ |g 0| + |g ε - g 0| := by
      have := abs_add_le (g 0) (g ε - g 0)
      simpa using this
    have h6 : Kg * ε ≤ Kg := by nlinarith
    linarith
  show |f ε * g ε - f 0 * g 0| ≤ _
  have h7 : f ε * g ε - f 0 * g 0 = (f ε - f 0) * g ε + f 0 * (g ε - g 0) := by ring
  rw [h7]
  have A : |(f ε - f 0) * g ε| ≤ (Kf * ε) * (|g 0| + Kg) := by
    rw [abs_mul]
    exact mul_le_mul e1 hgb (abs_nonneg _) (mul_nonneg hKf h0)
  have B : |f 0 * (g ε - g 0)| ≤ |f 0| * (Kg * ε) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
  have h8 := abs_add_le ((f ε - f 0) * g ε) (f 0 * (g ε - g 0))
  have h9 : (Kf * (|g 0| + Kg) + |f 0| * Kg) * ε = (Kf * ε) * (|g 0| + Kg) + |f 0| * (Kg * ε) := by ring
  linarith

theorem good_inv {g : ℚ → ℚ} (hg : Good g) (hg0 : g 0 ≠ 0) : Good (fun ε => (g ε)⁻¹) := by
  obtain ⟨Kg, δg, hKg, hδg, hδg1, hg⟩ := hg
  have hcpos : 0 < |g 0| := abs_pos.2 hg0
  set c := |g 0| with hc
  refine ⟨2 * Kg / (c * c), min δg (c / (2 * (Kg + 1))),
    div_nonneg (by linarith) (mul_self_nonneg c), lt_min hδg (div_pos hcpos (by linarith)),
    (min_le_left _ _).trans hδg1, fun ε h0 h1 => ?_⟩
  have hε1 : ε ≤ δg := h1.trans (min_le_left _ _)
  have hε2 : ε ≤ c / (2 * (Kg + 1)) := h1.trans (min_le_right _ _)
  have e1 := hg ε h0 hε1
  have hKε : Kg * ε ≤ c / 2 := by
    have h10 : (Kg + 1) * ε ≤ (Kg + 1) * (c / (2 * (Kg + 1))) :=
      mul_le_mul_of_nonneg_left hε2 (by linarith)
    have h11 : (Kg + 1) * (c / (2 * (Kg + 1))) = c / 2 := by
      field_simp
    nlinarith
  have hlow : c / 2 ≤ |g ε| := by
    have h3 : |g 0| - |g ε| ≤ |g ε - g 0| := by
      rw [← abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    linarith
  have hne : g ε ≠ 0 := by
    intro h
    rw [h, abs_zero] at hlow
    linarith
  have hne0 : g 0 ≠ 0 := hg0
  show |(g ε)⁻¹ - (g 0)⁻¹| ≤ 2 * Kg / (c * c) * ε
  have key : (g ε)⁻¹ - (g 0)⁻¹ = -((g ε - g 0) / (g ε * g 0)) := by
    field_simp
    ring
  rw [key, abs_neg, abs_div, abs_mul]
  have hden : c / 2 * c ≤ |g ε| * c := mul_le_mul_of_nonneg_right hlow hcpos.le
  have hd : 0 < c / 2 * c := by positivity
  calc |g ε - g 0| / (|g ε| * c) ≤ (Kg * ε) / (c / 2 * c) :=
        div_le_div₀ (mul_nonneg hKg h0) e1 hd hden
    _ = 2 * Kg / (c * c) * ε := by
        field_simp

theorem good_div {f g : ℚ → ℚ} (hf : Good f) (hg : Good g) (hg0 : g 0 ≠ 0) :
    Good (fun ε => f ε / g ε) := by
  have h : (fun ε => f ε / g ε) = fun ε => f ε * (g ε)⁻¹ := funext fun ε => div_eq_mul_inv _ _
  rw [h]
  exact good_mul hf (good_inv hg hg0)

/-- a good function with positive value at `0` is positive for small `ε` -/
theorem ev_pos_of_good {f : ℚ → ℚ} (hf : Good f) (h : 0 < f 0) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ ε : ℚ, 0 < ε → ε < δ → 0 < f ε := by
  obtain ⟨K, δ, hK, hδ, hδ1, hb⟩ := hf
  refine ⟨min δ (f 0 / (K + 1)), lt_min hδ (div_pos h (by linarith)), fun ε h0 h1 => ?_⟩
  have hε1 : ε ≤ δ := h1.le.trans (min_le_left _ _)
  have hε2 : ε < f 0 / (K + 1) := h1.trans_le (min_le_right _ _)
  have hε3 : ε * (K + 1) < f 0 := (lt_div_iff₀ (by linarith)).1 hε2
  have hb' := abs_le.1 (hb ε h0.le hε1)
  nlinarith [hb'.1, hb'.2, h0]

/-- `Ev P`: `P ε` holds for all small `ε > 0` -/
def Ev (P : ℚ → Prop) : Prop :=
  ∃ δ : ℚ, 0 < δ ∧ ∀ ε : ℚ, 0 < ε → ε < δ → P ε

theorem ev_true (P : ℚ → Prop) (h : ∀ ε, P ε) : Ev P := ⟨1, one_pos, fun ε _ _ => h ε⟩

theorem ev_mono {P Q : ℚ → Prop} (hPQ : ∀ ε, P ε → Q ε) (hP : Ev P) : Ev Q := by
  obtain ⟨δ, h, hP⟩ := hP
  exact ⟨δ, h, fun ε h0 h1 => hPQ ε (hP ε h0 h1)⟩

theorem ev_and {P Q : ℚ → Prop} (hP : Ev P) (hQ : Ev Q) : Ev (fun ε => P ε ∧ Q ε) := by
  obtain ⟨δ1, h1, hP⟩ := hP
  obtain ⟨δ2, h2, hQ⟩ := hQ
  exact ⟨min δ1 δ2, lt_min h1 h2, fun ε h0 h =>
    ⟨hP ε h0 (h.trans_le (min_le_left _ _)), hQ ε h0 (h.trans_le (min_le_right _ _))⟩⟩

theorem ev_list {ι : Type} (l : List ι) (P : ι → ℚ → Prop) (h : ∀ x ∈ l, Ev (P x)) :
    Ev (fun ε => ∀ x ∈ l, P x ε) := by
  induction l with
  | nil => exact ev_true _ fun _ x hx => by simp at hx
  | cons a t ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    refine ev_mono (fun ε hp x hx => ?_) (ev_and h1 h2)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hp.1
    · exact hp.2 x hx

theorem ev_of_good_pos {f : ℚ → ℚ} (hf : Good f) (h : 0 < f 0) : Ev (fun ε => 0 < f ε) :=
  ev_pos_of_good hf h

theorem ev_of_good_neg {f : ℚ → ℚ} (hf : Good f) (h : f 0 < 0) : Ev (fun ε => f ε < 0) := by
  have := ev_pos_of_good (good_neg hf) (by linarith)
  obtain ⟨δ, hδ, hp⟩ := this
  exact ⟨δ, hδ, fun ε h0 h1 => by have := hp ε h0 h1; (try simp only at this); linarith⟩

/-- the sign of a good function with nonzero value at `0` is that of its value, for small `ε` -/
theorem ev_iff_of_good {f : ℚ → ℚ} (hf : Good f) (h : f 0 ≠ 0) :
    Ev (fun ε => 0 < f ε ↔ 0 < f 0) := by
  rcases lt_or_gt_of_ne h with h | h
  · obtain ⟨δ, hδ, hp⟩ := ev_of_good_neg hf h
    exact ⟨δ, hδ, fun ε h0 h1 => iff_of_false (by linarith [hp ε h0 h1]) (by linarith)⟩
  · obtain ⟨δ, hδ, hp⟩ := ev_of_good_pos hf h
    exact ⟨δ, hδ, fun ε h0 h1 => iff_of_true (hp ε h0 h1) h⟩

theorem ev_ne_of_good {f : ℚ → ℚ} (hf : Good f) (h : f 0 ≠ 0) : Ev (fun ε => f ε ≠ 0) := by
  rcases lt_or_gt_of_ne h with h | h
  · obtain ⟨δ, hδ, hp⟩ := ev_of_good_neg hf h
    exact ⟨δ, hδ, fun ε h0 h1 => (hp ε h0 h1).ne⟩
  · obtain ⟨δ, hδ, hp⟩ := ev_of_good_pos hf h
    exact ⟨δ, hδ, fun ε h0 h1 => (hp ε h0 h1).ne'⟩


theorem good_aff (a b : ℚ) : Good (fun ε : ℚ => a + ε * b) :=
  good_add (good_const a) (good_mul good_id (good_const b))

/-- the determinant `(Q1 - P1)(X2 - P2) - (Q2 - P2)(X1 - P1)` of good coordinates is good -/
theorem good_det {P1 P2 Q1 Q2 X1 X2 : ℚ → ℚ} (hP1 : Good P1) (hP2 : Good P2) (hQ1 : Good Q1)
    (hQ2 : Good Q2) (hX1 : Good X1) (hX2 : Good X2) :
    Good (fun ε => (Q1 ε - P1 ε) * (X2 ε - P2 ε) - (Q2 ε - P2 ε) * (X1 ε - P1 ε)) :=
  good_sub (good_mul (good_sub hQ1 hP1) (good_sub hX2 hP2)) (good_mul (good_sub hQ2 hP2) (good_sub hX1 hP1))

/-- the first coordinate of the drawing of a point is affine in `ε` -/
theorem good_coord_fst (α β u v : ℚ) (p : Pt) : Good (fun ε => (prj (α + ε * u) (β + ε * v) p).1) := by
  have h : (fun ε : ℚ => (prj (α + ε * u) (β + ε * v) p).1) = fun ε => (p 0 + α * p 2) + ε * (u * p 2) :=
    funext fun ε => by simp only [prj]; ring
  rw [h]
  exact good_aff _ _

theorem good_coord_snd (α β u v : ℚ) (p : Pt) : Good (fun ε => (prj (α + ε * u) (β + ε * v) p).2) := by
  have h : (fun ε : ℚ => (prj (α + ε * u) (β + ε * v) p).2) = fun ε => (p 1 + β * p 2) + ε * (v * p 2) :=
    funext fun ε => by simp only [prj]; ring
  rw [h]
  exact good_aff _ _

theorem good_lf_pts (α β u v : ℚ) (p q x : Pt) :
    Good (fun ε => lf (prj (α + ε * u) (β + ε * v) p) (prj (α + ε * u) (β + ε * v) q) (prj (α + ε * u) (β + ε * v) x)) :=
  good_det (good_coord_fst α β u v p) (good_coord_snd α β u v p) (good_coord_fst α β u v q)
    (good_coord_snd α β u v q) (good_coord_fst α β u v x) (good_coord_snd α β u v x)

theorem xing_s_eq (e e' : Edge) (a b : ℚ) (X : Xing) (h : xing a b e e' = some X) :
    X.s = (prms a b e e').1 := by
  obtain ⟨h1, -, -⟩ := xing_params a b e e' X h
  rw [h1, prms_fst_eq, den_eq]

/-! ## 1. The data of one pair of edges along the perturbed direction

For fixed edges `e, e'` and perturbation `(u, v)` the direction at parameter `ε` is `(α + ε u, β + ε v)`.
`Dn` is the determinant of the two drawn directions, `Sn`, `Tn` the crossing parameters, `Nn, Mn, Kn` the line
functions with `Dn = Nn - Mn` (`den_eq`), `Zg` the height difference at the crossing, and `Xf` the crossing. -/

def Dn (α β u v : ℚ) (e e' : Edge) (ε : ℚ) : ℚ := (pd (α + ε * u) (β + ε * v) e e').2.2.1
def Sn (α β u v : ℚ) (e e' : Edge) (ε : ℚ) : ℚ := (prms (α + ε * u) (β + ε * v) e e').1
def Tn (α β u v : ℚ) (e e' : Edge) (ε : ℚ) : ℚ := (prms (α + ε * u) (β + ε * v) e e').2
def Nn (α β u v : ℚ) (e e' : Edge) (ε : ℚ) : ℚ :=
  lf (dP (α + ε * u) (β + ε * v) e') (dQ (α + ε * u) (β + ε * v) e') (dP (α + ε * u) (β + ε * v) e)
def Mn (α β u v : ℚ) (e e' : Edge) (ε : ℚ) : ℚ :=
  lf (dP (α + ε * u) (β + ε * v) e') (dQ (α + ε * u) (β + ε * v) e') (dQ (α + ε * u) (β + ε * v) e)
def Kn (α β u v : ℚ) (e e' : Edge) (ε : ℚ) : ℚ :=
  lf (dP (α + ε * u) (β + ε * v) e) (dQ (α + ε * u) (β + ε * v) e) (dP (α + ε * u) (β + ε * v) e')
def Zg (α β u v : ℚ) (e e' : Edge) (ε : ℚ) : ℚ :=
  (e.1 2 + Sn α β u v e e' ε * (e.2 2 - e.1 2)) - (e'.1 2 + Tn α β u v e e' ε * (e'.2 2 - e'.1 2))
def Xf (α β u v : ℚ) (e e' : Edge) (ε : ℚ) : Option Xing := xing (α + ε * u) (β + ε * v) e e'

/-- the event data of a crossing of `e` with `e'`, named by the two edges -/
def dat (e e' : Edge) (X : Xing) : GEv CName :=
  ⟨if X.eOver then (e, e') else (e', e), X.eOver, X.pos⟩

section pair
variable (α β u v : ℚ) (e e' : Edge)

theorem Dn_eq_NM (ε : ℚ) : Dn α β u v e e' ε = Nn α β u v e e' ε - Mn α β u v e e' ε := by
  unfold Dn Nn Mn
  exact den_eq _ _ e e'

theorem Sn_eq_div (ε : ℚ) : Sn α β u v e e' ε = Nn α β u v e e' ε / Dn α β u v e e' ε :=
  prms_fst_eq _ _ e e'

theorem Tn_eq_div (ε : ℚ) : Tn α β u v e e' ε = -Kn α β u v e e' ε / Dn α β u v e e' ε :=
  prms_snd_eq _ _ e e'

theorem Dn0 : Dn α β u v e e' 0 = (pd α β e e').2.2.1 := by simp [Dn]

theorem Sn0 : Sn α β u v e e' 0 = (prms α β e e').1 := by simp [Sn]

theorem Tn0 : Tn α β u v e e' 0 = (prms α β e e').2 := by simp [Tn]

theorem good_Nn : Good (Nn α β u v e e') := good_lf_pts α β u v e'.1 e'.2 e.1

theorem good_Mn : Good (Mn α β u v e e') := good_lf_pts α β u v e'.1 e'.2 e.2

theorem good_Kn : Good (Kn α β u v e e') := good_lf_pts α β u v e.1 e.2 e'.1

theorem good_Dn : Good (Dn α β u v e e') := by
  have h : Dn α β u v e e' = fun ε => Nn α β u v e e' ε - Mn α β u v e e' ε :=
    funext fun ε => Dn_eq_NM _ _ _ _ e e' ε
  rw [h]
  exact good_sub (good_Nn _ _ _ _ e e') (good_Mn _ _ _ _ e e')

theorem good_Sn (h0 : Dn α β u v e e' 0 ≠ 0) : Good (Sn α β u v e e') := by
  have hf : Sn α β u v e e' = fun ε => Nn α β u v e e' ε / Dn α β u v e e' ε :=
    funext fun ε => Sn_eq_div _ _ _ _ e e' ε
  rw [hf]
  exact good_div (good_Nn _ _ _ _ e e') (good_Dn _ _ _ _ e e') h0

theorem good_Tn (h0 : Dn α β u v e e' 0 ≠ 0) : Good (Tn α β u v e e') := by
  have hf : Tn α β u v e e' = fun ε => -Kn α β u v e e' ε / Dn α β u v e e' ε :=
    funext fun ε => Tn_eq_div _ _ _ _ e e' ε
  rw [hf]
  exact good_div (good_neg (good_Kn _ _ _ _ e e')) (good_Dn _ _ _ _ e e') h0

theorem good_Zg (h0 : Dn α β u v e e' 0 ≠ 0) : Good (Zg α β u v e e') := by
  have hS := good_Sn α β u v e e' h0
  have hT := good_Tn α β u v e e' h0
  exact good_sub (good_add (good_const _) (good_mul hS (good_const _)))
    (good_add (good_const _) (good_mul hT (good_const _)))

/-- the crossing at parameter `ε` -/
theorem Xf_def (ε : ℚ) : Xf α β u v e e' ε =
    if Dn α β u v e e' ε = 0 then none else
    if 0 < Sn α β u v e e' ε ∧ Sn α β u v e e' ε < 1 ∧ 0 < Tn α β u v e e' ε ∧ Tn α β u v e e' ε < 1 then
      (if e'.1 2 + Tn α β u v e e' ε * (e'.2 2 - e'.1 2) < e.1 2 + Sn α β u v e e' ε * (e.2 2 - e.1 2)
        then some ⟨Sn α β u v e e' ε, Tn α β u v e e' ε, true, decide (0 < Dn α β u v e e' ε)⟩
        else some ⟨Sn α β u v e e' ε, Tn α β u v e e' ε, false, !decide (0 < Dn α β u v e e' ε)⟩)
    else none :=
  xing_unfold' _ _ _ _

theorem Xf_none_of_not_C (ε : ℚ)
    (h : ¬ (0 < Sn α β u v e e' ε ∧ Sn α β u v e e' ε < 1 ∧ 0 < Tn α β u v e e' ε ∧ Tn α β u v e e' ε < 1)) :
    Xf α β u v e e' ε = none := by
  rw [Xf_def, if_neg h]
  split_ifs <;> rfl

theorem Xf_ne_none_of_C (ε : ℚ) (hD : Dn α β u v e e' ε ≠ 0)
    (h : 0 < Sn α β u v e e' ε ∧ Sn α β u v e e' ε < 1 ∧ 0 < Tn α β u v e e' ε ∧ Tn α β u v e e' ε < 1) :
    Xf α β u v e e' ε ≠ none := by
  rw [Xf_def, if_neg hD, if_pos h]
  split_ifs <;> simp

theorem Xf_none_of_NM (ε : ℚ) (h : 0 < Nn α β u v e e' ε * Mn α β u v e e' ε) :
    Xf α β u v e e' ε = none := by
  unfold Xf
  cases hx : xing (α + ε * u) (β + ε * v) e e' with
  | none => rfl
  | some X =>
    exfalso
    have hs : (xing (α + ε * u) (β + ε * v) e e').isSome := by rw [hx]; rfl
    exact absurd ((xing_isSome_iff _ _ e e').1 hs).1 (not_lt.2 h.le)

theorem Xf_s (ε : ℚ) (Y : Xing) (h : Xf α β u v e e' ε = some Y) : Y.s = Sn α β u v e e' ε :=
  xing_s_eq e e' _ _ Y h

theorem Xf_some_D (ε : ℚ) (Y : Xing) (h : Xf α β u v e e' ε = some Y) : Dn α β u v e e' ε ≠ 0 := by
  intro h0
  rw [Xf_def, if_pos h0] at h
  simp at h

theorem Xf_some_C (ε : ℚ) (Y : Xing) (h : Xf α β u v e e' ε = some Y) :
    0 < Sn α β u v e e' ε ∧ Sn α β u v e e' ε < 1 ∧ 0 < Tn α β u v e e' ε ∧ Tn α β u v e e' ε < 1 := by
  by_contra hc
  rw [Xf_none_of_not_C α β u v e e' ε hc] at h
  simp at h

theorem zg_iff (ε : ℚ) : (e'.1 2 + Tn α β u v e e' ε * (e'.2 2 - e'.1 2) < e.1 2 + Sn α β u v e e' ε * (e.2 2 - e.1 2))
    ↔ 0 < Zg α β u v e e' ε := by
  unfold Zg
  constructor <;> intro h <;> linarith

/-- the crossing when it exists and both `D` and the crossing are nondegenerate -/
theorem Xf_form (ε : ℚ) (hD : Dn α β u v e e' ε ≠ 0)
    (hC : 0 < Sn α β u v e e' ε ∧ Sn α β u v e e' ε < 1 ∧ 0 < Tn α β u v e e' ε ∧ Tn α β u v e e' ε < 1) :
    Xf α β u v e e' ε =
      if 0 < Zg α β u v e e' ε then some ⟨Sn α β u v e e' ε, Tn α β u v e e' ε, true, decide (0 < Dn α β u v e e' ε)⟩
      else some ⟨Sn α β u v e e' ε, Tn α β u v e e' ε, false, !decide (0 < Dn α β u v e e' ε)⟩ := by
  rw [Xf_def, if_neg hD, if_pos hC]
  by_cases h : 0 < Zg α β u v e e' ε
  · rw [if_pos ((zg_iff α β u v e e' ε).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((zg_iff α β u v e e' ε).1 h')), if_neg h]

/-- meeting of the two drawn edges at the base parameters, from the crossing of `(pd α β e e')` -/
theorem base_meet (hD0 : Dn α β u v e e' 0 ≠ 0) :
    dpt α β e (Sn α β u v e e' 0) = dpt α β e' (Tn α β u v e e' 0) := by
  rw [Dn0] at hD0
  rw [Sn0, Tn0]
  have hc : ((dQ α β e).1 - (dP α β e).1) * ((dQ α β e').2 - (dP α β e').2) -
      ((dQ α β e).2 - (dP α β e).2) * ((dQ α β e').1 - (dP α β e').1) ≠ 0 := by
    rw [← pd_den_coord]; exact hD0
  unfold dpt
  rw [prms_eq_cram]
  exact dl_cramer _ _ _ _ hc

end pair

section pairEv
variable (α β u v : ℚ) (e e' : Edge)

theorem Nn0 : Nn α β u v e e' 0 = lf (dP α β e') (dQ α β e') (dP α β e) := by simp [Nn]

/-- at the base point, a crossing that does not exist has a strict violation of `0 ≤ s ≤ 1`, `0 ≤ t ≤ 1` -/
theorem base_strict (es : List Edge) (hR : Reg α β es) (he : e ∈ es) (he' : e' ∈ es)
    (hnd : nonAdj e e' = true) (hD0 : Dn α β u v e e' 0 ≠ 0) (hX : Xf α β u v e e' 0 = none) :
    Sn α β u v e e' 0 < 0 ∨ 1 < Sn α β u v e e' 0 ∨ Tn α β u v e e' 0 < 0 ∨ 1 < Tn α β u v e e' 0 := by
  by_contra hc
  push_neg at hc
  obtain ⟨hs0, hs1, ht0, ht1⟩ := hc
  have hmeet := base_meet α β u v e e' hD0
  obtain ⟨h1, h2, h3, h4, -⟩ := hR.gen.nonadj e he e' he' hnd _ _ hs0 hs1 ht0 ht1 hmeet
  exact Xf_ne_none_of_C α β u v e e' 0 hD0 ⟨h1, h2, h3, h4⟩ hX

/-- a strict violation at the base point persists for small `ε` -/
theorem ev_noC (hD0 : Dn α β u v e e' 0 ≠ 0)
    (h : Sn α β u v e e' 0 < 0 ∨ 1 < Sn α β u v e e' 0 ∨ Tn α β u v e e' 0 < 0 ∨ 1 < Tn α β u v e e' 0) :
    Ev (fun ε => ¬ (0 < Sn α β u v e e' ε ∧ Sn α β u v e e' ε < 1 ∧ 0 < Tn α β u v e e' ε ∧ Tn α β u v e e' ε < 1)) := by
  have hS := good_Sn α β u v e e' hD0
  have hT := good_Tn α β u v e e' hD0
  rcases h with h | h | h | h
  · obtain ⟨δ, hδ, hp⟩ := ev_of_good_neg hS h
    exact ⟨δ, hδ, fun ε h0 h1 hc => absurd hc.1 (not_lt.2 (hp ε h0 h1).le)⟩
  · obtain ⟨δ, hδ, hp⟩ := ev_of_good_pos (good_sub hS (good_const 1)) (by show 0 < Sn α β u v e e' 0 - 1; linarith)
    exact ⟨δ, hδ, fun ε h0 h1 hc => absurd hc.2.1 (not_lt.2 (by
      have := hp ε h0 h1; simp only at this; linarith))⟩
  · obtain ⟨δ, hδ, hp⟩ := ev_of_good_neg hT h
    exact ⟨δ, hδ, fun ε h0 h1 hc => absurd hc.2.2.1 (not_lt.2 (hp ε h0 h1).le)⟩
  · obtain ⟨δ, hδ, hp⟩ := ev_of_good_pos (good_sub hT (good_const 1)) (by show 0 < Tn α β u v e e' 0 - 1; linarith)
    exact ⟨δ, hδ, fun ε h0 h1 hc => absurd hc.2.2.2 (not_lt.2 (by
      have := hp ε h0 h1; simp only at this; linarith))⟩

/-- the non-parallel case with no crossing at the base point: no crossing for small `ε` -/
theorem pairA_nonpar (es : List Edge) (hR : Reg α β es) (he : e ∈ es) (he' : e' ∈ es)
    (hnd : nonAdj e e' = true) (hD0 : Dn α β u v e e' 0 ≠ 0) (hX : Xf α β u v e e' 0 = none) :
    Ev (fun ε => Xf α β u v e e' ε = none) := by
  obtain ⟨δ, hδ, hp⟩ := ev_noC α β u v e e' hD0 (base_strict α β u v e e' es hR he he' hnd hD0 hX)
  exact ⟨δ, hδ, fun ε h0 h1 => Xf_none_of_not_C α β u v e e' ε (hp ε h0 h1)⟩

/-- the parallel case: the two lines are distinct, so the line functions `N, M` have the same sign -/
theorem pairA_par (hN : Nn α β u v e e' 0 ≠ 0) (hD0 : Dn α β u v e e' 0 = 0) :
    Ev (fun ε => Xf α β u v e e' ε = none) := by
  refine ev_mono (fun ε h => Xf_none_of_NM α β u v e e' ε h) ?_
  refine ev_of_good_pos (good_mul (good_Nn α β u v e e') (good_Mn α β u v e e')) ?_
  show 0 < Nn α β u v e e' 0 * Mn α β u v e e' 0
  have h1 := Dn_eq_NM α β u v e e' 0
  rw [hD0] at h1
  have hM : Mn α β u v e e' 0 = Nn α β u v e e' 0 := by linarith
  rw [hM]
  exact mul_self_pos.2 hN

/-- the base height difference at the crossing is nonzero (`Reg.hgt`) -/
theorem base_Zg (es : List Edge) (hR : Reg α β es) (he : e ∈ es) (he' : e' ∈ es)
    (hnd : nonAdj e e' = true) (hD0 : Dn α β u v e e' 0 ≠ 0)
    (hC0 : 0 < Sn α β u v e e' 0 ∧ Sn α β u v e e' 0 < 1 ∧ 0 < Tn α β u v e e' 0 ∧ Tn α β u v e e' 0 < 1) :
    Zg α β u v e e' 0 ≠ 0 := by
  have hmeet := base_meet α β u v e e' hD0
  have hne := hR.hgt e he e' he' hnd _ _ hC0.1 hC0.2.1 hC0.2.2.1 hC0.2.2.2 hmeet
  unfold Zg
  exact sub_ne_zero.2 hne

/-- the crossing persists for small `ε`, with the same over edge and the same sign -/
theorem pairB (es : List Edge) (hR : Reg α β es) (he : e ∈ es) (he' : e' ∈ es)
    (hnd : nonAdj e e' = true) (X : Xing) (hX : Xf α β u v e e' 0 = some X) :
    Ev (fun ε => Xf α β u v e e' ε = some ⟨Sn α β u v e e' ε, Tn α β u v e e' ε, X.eOver, X.pos⟩) := by
  have hD0 := Xf_some_D α β u v e e' 0 X hX
  have hC0 := Xf_some_C α β u v e e' 0 X hX
  have hZ0 := base_Zg α β u v e e' es hR he he' hnd hD0 hC0
  have hDne := ev_ne_of_good (good_Dn α β u v e e') hD0
  have hDs := ev_iff_of_good (good_Dn α β u v e e') hD0
  have hZs := ev_iff_of_good (good_Zg α β u v e e' hD0) hZ0
  have hC1 := ev_of_good_pos (good_Sn α β u v e e' hD0) hC0.1
  have hC2 : Ev (fun ε => Sn α β u v e e' ε < 1) := by
    obtain ⟨δ, hδ, hp⟩ := ev_of_good_neg (good_sub (good_Sn α β u v e e' hD0) (good_const 1))
      (by show Sn α β u v e e' 0 - 1 < 0; linarith [hC0.2.1])
    exact ⟨δ, hδ, fun ε h0 h1 => by have := hp ε h0 h1; simp only at this; linarith⟩
  have hC3 := ev_of_good_pos (good_Tn α β u v e e' hD0) hC0.2.2.1
  have hC4 : Ev (fun ε => Tn α β u v e e' ε < 1) := by
    obtain ⟨δ, hδ, hp⟩ := ev_of_good_neg (good_sub (good_Tn α β u v e e' hD0) (good_const 1))
      (by show Tn α β u v e e' 0 - 1 < 0; linarith [hC0.2.2.2])
    exact ⟨δ, hδ, fun ε h0 h1 => by have := hp ε h0 h1; simp only at this; linarith⟩
  have hC : Ev (fun ε => 0 < Sn α β u v e e' ε ∧ Sn α β u v e e' ε < 1 ∧ 0 < Tn α β u v e e' ε ∧ Tn α β u v e e' ε < 1) :=
    ev_and hC1 (ev_and hC2 (ev_and hC3 hC4))
  have hall := ev_and hDne (ev_and hDs (ev_and hZs hC))
  refine ev_mono (fun ε h => ?_) hall
  obtain ⟨hDn, hDs', hZs', hC'⟩ := h
  have hXform := Xf_form α β u v e e' 0 hD0 hC0
  rw [hX] at hXform
  rw [Xf_form α β u v e e' ε hDn hC']
  by_cases hz0 : 0 < Zg α β u v e e' 0
  · rw [if_pos hz0] at hXform
    have hXe := Option.some.inj hXform
    subst hXe
    have hz : 0 < Zg α β u v e e' ε := hZs'.2 hz0
    rw [if_pos hz]
    simp only [decide_eq_decide.2 hDs']
  · rw [if_neg hz0] at hXform
    have hXe := Option.some.inj hXform
    subst hXe
    have hz : ¬ (0 < Zg α β u v e e' ε) := fun h' => hz0 (hZs'.1 h')
    rw [if_neg hz]
    simp only [decide_eq_decide.2 hDs']

/-- In the plane: if two drawn lines are parallel (`hd`) and the start `P` of the first lies on the second
line (`hn`), then the start `P'` of the second lies on the first line, provided `P' ≠ Q'`. -/
theorem lf_coll (P Q P' Q' : ℚ × ℚ)
    (hd : (Q.1 - P.1) * (Q'.2 - P'.2) - (Q.2 - P.2) * (Q'.1 - P'.1) = 0)
    (hn : lf P' Q' P = 0) (hq : P' ≠ Q') : lf P Q P' = 0 := by
  unfold lf at *
  have h1 : ((Q.1 - P.1) * (P'.2 - P.2) - (Q.2 - P.2) * (P'.1 - P.1)) * (Q'.1 - P'.1) = 0 := by
    linear_combination (P'.1 - P.1) * hd + (P.1 - Q.1) * hn
  have h2 : ((Q.1 - P.1) * (P'.2 - P.2) - (Q.2 - P.2) * (P'.1 - P.1)) * (Q'.2 - P'.2) = 0 := by
    linear_combination (P'.2 - P.2) * hd + (P.2 - Q.2) * hn
  by_cases hb : Q'.1 - P'.1 = 0
  · have hb2 : Q'.2 - P'.2 ≠ 0 := fun hb2 => hq (Prod.ext (by linarith) (by linarith))
    exact (mul_eq_zero.1 h2).resolve_right hb2
  · exact (mul_eq_zero.1 h1).resolve_right hb

/-- the drawing for the direction `(α + ε u, β + ε v)` moves each point by `ε` times its height times `(u, v)` -/
theorem dpt_shift (ε s : ℚ) (f : Edge) :
    dpt (α + ε * u) (β + ε * v) f s =
      ((dpt α β f s).1 + ε * u * zpt f s, (dpt α β f s).2 + ε * v * zpt f s) := by
  simp only [dpt, dl, prj, zpt]
  ext <;> simp only <;> ring

theorem Dn_lin (ε : ℚ) : Dn α β u v e e' ε = Dn α β u v e e' 0 + ε * (Dn α β u v e e' 1 - Dn α β u v e e' 0) := by
  simp only [Dn, pd, prj]; ring

theorem Nn_lin (ε : ℚ) : Nn α β u v e e' ε = Nn α β u v e e' 0 + ε * (Nn α β u v e e' 1 - Nn α β u v e e' 0) := by
  simp only [Nn, lf, dP, dQ, prj]; ring

theorem Kn_lin (ε : ℚ) : Kn α β u v e e' ε = Kn α β u v e e' 0 + ε * (Kn α β u v e e' 1 - Kn α β u v e e' 0) := by
  simp only [Kn, lf, dP, dQ, prj]; ring

/-- the collinear case: the two drawn edges lie on one line at the base point (and are disjoint there, by
`GNonAdj`).  Then `Dn`, `Nn`, `Kn` vanish at `0` and are linear in `ε`, so the crossing parameters are the same
for every `ε ≠ 0`.  A crossing at one `ε` would then give a meeting at `ε = 1` and at `ε = 2`; the drawn points move
affinely in `ε`, so the edges would meet at `ε = 0` too, at interior points, and `GNonAdj` would give `Dn 0 ≠ 0`. -/
theorem pairA_coll (es : List Edge) (hR : Reg α β es) (he : e ∈ es) (he' : e' ∈ es)
    (hnd : nonAdj e e' = true) (hD0 : Dn α β u v e e' 0 = 0) (hN0 : Nn α β u v e e' 0 = 0) (ε : ℚ) :
    Xf α β u v e e' ε = none := by
  by_contra hX
  obtain ⟨Y, hY⟩ := Option.ne_none_iff_exists'.1 hX
  have hDe := Xf_some_D α β u v e e' ε Y hY
  have hCe := Xf_some_C α β u v e e' ε Y hY
  have hK0 : Kn α β u v e e' 0 = 0 := by
    have hd : (Dn α β u v e e' 0) = ((dQ α β e).1 - (dP α β e).1) * ((dQ α β e').2 - (dP α β e').2) -
        ((dQ α β e).2 - (dP α β e).2) * ((dQ α β e').1 - (dP α β e').1) := by
      rw [Dn0, pd_den_coord]
    have hn : lf (dP α β e') (dQ α β e') (dP α β e) = 0 := by rw [← Nn0 α β u v e e']; exact hN0
    have hk := lf_coll (dP α β e) (dQ α β e) (dP α β e') (dQ α β e') (by rw [← hd]; exact hD0) hn
      (hR.gen.vert e' he')
    simpa [Kn] using hk
  have lD : ∀ x, Dn α β u v e e' x = x * Dn α β u v e e' 1 := fun x => by
    have := Dn_lin α β u v e e' x; rw [hD0] at this; linarith
  have lN : ∀ x, Nn α β u v e e' x = x * Nn α β u v e e' 1 := fun x => by
    have := Nn_lin α β u v e e' x; rw [hN0] at this; linarith
  have lK : ∀ x, Kn α β u v e e' x = x * Kn α β u v e e' 1 := fun x => by
    have := Kn_lin α β u v e e' x; rw [hK0] at this; linarith
  have hc : Dn α β u v e e' 1 ≠ 0 := fun h => hDe (by rw [lD, h, mul_zero])
  have hε : ε ≠ 0 := fun h => hDe (by rw [lD, h, zero_mul])
  have sC : ∀ x, x ≠ 0 → Sn α β u v e e' x = Nn α β u v e e' 1 / Dn α β u v e e' 1 := fun x hx => by
    rw [Sn_eq_div, lN, lD]; field_simp
  have tC : ∀ x, x ≠ 0 → Tn α β u v e e' x = -Kn α β u v e e' 1 / Dn α β u v e e' 1 := fun x hx => by
    rw [Tn_eq_div, lK, lD]; field_simp
  set s := Sn α β u v e e' ε with hs
  set t := Tn α β u v e e' ε with ht
  have meet : ∀ x : ℚ, x ≠ 0 → dpt (α + x * u) (β + x * v) e s = dpt (α + x * u) (β + x * v) e' t := by
    intro x hx
    have hDx : Dn (α + x * u) (β + x * v) u v e e' 0 ≠ 0 := by
      rw [Dn0]; show Dn α β u v e e' x ≠ 0
      rw [lD]; exact mul_ne_zero hx hc
    have hm := base_meet (α + x * u) (β + x * v) u v e e' hDx
    rw [Sn0, Tn0] at hm
    have e1 : (prms (α + x * u) (β + x * v) e e').1 = s := by
      show Sn α β u v e e' x = s; rw [hs, sC x hx, sC ε hε]
    have e2 : (prms (α + x * u) (β + x * v) e e').2 = t := by
      show Tn α β u v e e' x = t; rw [ht, tC x hx, tC ε hε]
    rw [e1, e2] at hm
    exact hm
  have m1 := meet 1 one_ne_zero
  have m2 := meet 2 two_ne_zero
  rw [dpt_shift, dpt_shift] at m1 m2
  have hm0 : dpt α β e s = dpt α β e' t := by
    obtain ⟨a1, a2⟩ := Prod.ext_iff.1 m1
    obtain ⟨b1, b2⟩ := Prod.ext_iff.1 m2
    simp only at a1 a2 b1 b2
    exact Prod.ext (by linarith) (by linarith)
  obtain ⟨-, -, -, -, hD⟩ := hR.gen.nonadj e he e' he' hnd s t hCe.1.le hCe.2.1.le hCe.2.2.1.le
    hCe.2.2.2.le hm0
  exact hD (by rw [← Dn0 α β u v e e']; exact hD0)

/-- the per-pair equality of the perturbed crossing and the base crossing (keys moved to `Sn ε`) -/
theorem pairEq (es : List Edge) (hR : Reg α β es)
    (he : e ∈ es) (he' : e' ∈ es) (hnd : nonAdj e e' = true) :
    Ev (fun ε => (Xf α β u v e e' ε).map (fun X => (X.s, (e', dat e e' X))) =
      (Xf α β u v e e' 0).map (fun X => (Sn α β u v e e' ε, (e', dat e e' X)))) := by
  cases hX : Xf α β u v e e' 0 with
  | none =>
    by_cases hD : Dn α β u v e e' 0 = 0
    · by_cases hN : Nn α β u v e e' 0 = 0
      · exact ev_true _ fun ε => by
          rw [pairA_coll α β u v e e' es hR he he' hnd hD hN ε]
          rfl
      obtain ⟨δ, hδ, hp⟩ := pairA_par α β u v e e' hN hD
      exact ⟨δ, hδ, fun ε h0 h1 => by
        have := hp ε h0 h1
        dsimp only at this ⊢
        rw [this]
        rfl⟩
    · obtain ⟨δ, hδ, hp⟩ := pairA_nonpar α β u v e e' es hR he he' hnd hD hX
      exact ⟨δ, hδ, fun ε h0 h1 => by
        have := hp ε h0 h1
        dsimp only at this ⊢
        rw [this]
        rfl⟩
  | some X =>
    obtain ⟨δ, hδ, hp⟩ := pairB α β u v e e' es hR he he' hnd X hX
    exact ⟨δ, hδ, fun ε h0 h1 => by
      have := hp ε h0 h1
      dsimp only at this ⊢
      rw [this]
      rfl⟩

end pairEv

section assemble
variable (α β u v : ℚ)

theorem map_filterMap_eq {ι κ γ : Type} (f : ι → Option κ) (g : κ → γ) (l : List ι) :
    (l.filterMap f).map g = l.filterMap fun x => (f x).map g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons]
    cases h : f a <;> simp [ih]

theorem filterMap_congr_mem {ι κ : Type} (f g : ι → Option κ) (l : List ι) (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons]
    rw [h a (by simp), ih fun x hx => h x (by simp [hx])]

/-- the crossing data of `e` with `x`, keyed by the parameter along `e`, with the source edge kept -/
def Gf (α β u v : ℚ) (e x : Edge) (ε : ℚ) : Option (ℚ × (Edge × GEv CName)) :=
  if nonAdj e x = true then (Xf α β u v e x ε).map (fun X => (X.s, (x, dat e x X))) else none

/-- the events of `e` with their sources, for the perturbation at `ε` -/
def srcEv (α β u v : ℚ) (es : List Edge) (e : Edge) (ε : ℚ) : List (ℚ × (Edge × GEv CName)) :=
  es.filterMap fun x => Gf α β u v e x ε

/-- re-key an event by the parameter at `ε` -/
def phi (α β u v : ℚ) (e : Edge) (ε : ℚ) (q : ℚ × (Edge × GEv CName)) : ℚ × (Edge × GEv CName) :=
  (Sn α β u v e q.2.1 ε, q.2)

/-- forget the source edge -/
def piF (q : ℚ × (Edge × GEv CName)) : ℚ × GEv CName := (q.1, q.2.2)

theorem evOn_eq_src (es : List Edge) (e : Edge) (ε : ℚ) :
    evOn (α + ε * u) (β + ε * v) es e = (srcEv α β u v es e ε).map piF := by
  unfold evOn srcEv
  rw [map_filterMap_eq]
  refine filterMap_congr_mem _ _ _ fun x _ => ?_
  unfold Gf evFrom
  by_cases h : nonAdj e x = true
  · simp only [if_pos h, Option.map_map]
    rfl
  · simp only [if_neg h]
    rfl

theorem mem_srcEv (es : List Edge) (e : Edge) (q : ℚ × (Edge × GEv CName))
    (h : q ∈ srcEv α β u v es e 0) :
    ∃ src ∈ es, ∃ X : Xing, Xf α β u v e src 0 = some X ∧ q = (X.s, (src, dat e src X)) := by
  unfold srcEv at h
  rw [List.mem_filterMap] at h
  obtain ⟨a, ha, hq⟩ := h
  unfold Gf at hq
  by_cases hna : nonAdj e a = true
  · rw [if_pos hna] at hq
    cases hX : Xf α β u v e a 0 with
    | none => rw [hX] at hq; simp at hq
    | some X =>
      rw [hX] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      exact ⟨a, ha, X, hX, hq.symm⟩
  · rw [if_neg hna] at hq
    simp at hq

/-- the keys of two crossings keep their order for small `ε` -/
theorem pairMono (e x y : Edge) :
    Ev (fun ε => ∀ X Y : Xing, Xf α β u v e x 0 = some X → Xf α β u v e y 0 = some Y → X.s < Y.s →
      Sn α β u v e x ε < Sn α β u v e y ε) := by
  cases hX : Xf α β u v e x 0 with
  | none => exact ev_true _ fun ε X' Y' h _ _ => absurd h (by simp)
  | some X =>
    cases hY : Xf α β u v e y 0 with
    | none => exact ev_true _ fun ε X' Y' _ h _ => absurd h (by simp)
    | some Y =>
      by_cases hlt : X.s < Y.s
      · have hD0x := Xf_some_D α β u v e x 0 X hX
        have hD0y := Xf_some_D α β u v e y 0 Y hY
        have hsx := Xf_s α β u v e x 0 X hX
        have hsy := Xf_s α β u v e y 0 Y hY
        obtain ⟨δ, hδ, hp⟩ := ev_of_good_pos
          (good_sub (good_Sn α β u v e y hD0y) (good_Sn α β u v e x hD0x))
          (by show 0 < Sn α β u v e y 0 - Sn α β u v e x 0; linarith)
        refine ⟨δ, hδ, fun ε h0 h1 X' Y' hX' hY' hlt' => ?_⟩
        have e1 := Option.some.inj hX'
        have e2 := Option.some.inj hY'
        subst e1
        subst e2
        have := hp ε h0 h1
        simp only at this
        linarith
      · refine ev_true _ fun ε X' Y' hX' hY' hlt' => ?_
        have e1 := Option.some.inj hX'
        have e2 := Option.some.inj hY'
        subst e1
        subst e2
        exact absurd hlt' hlt

/-- for one edge `e`, its sorted code does not change for small `ε` -/
theorem edge_open (es : List Edge) (hR : Reg α β es)
    (e : Edge) (he : e ∈ es) :
    Ev (fun ε => (sortPar (evOn (α + ε * u) (β + ε * v) es e)).map Prod.snd =
      (sortPar (evOn α β es e)).map Prod.snd) := by
  have hPer : Ev (fun ε => ∀ x ∈ es, Gf α β u v e x ε = (Gf α β u v e x 0).map (phi α β u v e ε)) := by
    refine ev_list es _ fun x hx => ?_
    by_cases hnad : nonAdj e x = true
    · obtain ⟨δ, hδ, hp⟩ := pairEq α β u v e x es hR he hx hnad
      exact ⟨δ, hδ, fun ε h0 h1 => by
        have := hp ε h0 h1
        simp only [Gf, if_pos hnad, Option.map_map]
        exact this⟩
    · exact ev_true _ fun ε => by simp [Gf, hnad]
  have hMono : Ev (fun ε => ∀ x ∈ es, ∀ y ∈ es, ∀ X Y : Xing, Xf α β u v e x 0 = some X →
      Xf α β u v e y 0 = some Y → X.s < Y.s → Sn α β u v e x ε < Sn α β u v e y ε) :=
    ev_list es _ fun x hx => ev_list es _ fun y hy => pairMono α β u v e x y
  refine ev_mono (fun ε hh => ?_) (ev_and hPer hMono)
  try dsimp only
  obtain ⟨hS, hM⟩ := hh
  have hsrcε : srcEv α β u v es e ε = (srcEv α β u v es e 0).map (phi α β u v e ε) := by
    unfold srcEv
    rw [map_filterMap_eq]
    exact filterMap_congr_mem _ _ _ (fun x hx => hS x hx)
  have h0 : evOn α β es e = (srcEv α β u v es e 0).map piF := by
    have := evOn_eq_src α β u v es e 0
    simpa using this
  have hnd : ((srcEv α β u v es e 0).map Prod.fst).Nodup := by
    have h := hR.gen.pdist e he
    rw [h0] at h
    simpa [List.map_map, Function.comp_def, piF] using h
  have hL : evOn (α + ε * u) (β + ε * v) es e = (srcEv α β u v es e 0).map (piF ∘ phi α β u v e ε) := by
    rw [evOn_eq_src, hsrcε, List.map_map]
  have hm1 : sortPar ((srcEv α β u v es e 0).map (piF ∘ phi α β u v e ε)) =
      (sortPar (srcEv α β u v es e 0)).map (piF ∘ phi α β u v e ε) := by
    apply sortPar_map_mono
    · exact hnd
    · intro x hx y hy hxy
      obtain ⟨sx, hsx, X, hXs, rfl⟩ := mem_srcEv α β u v es e x hx
      obtain ⟨sy, hsy, Y, hYs, rfl⟩ := mem_srcEv α β u v es e y hy
      exact hM sx hsx sy hsy X Y hXs hYs hxy
  have hm0 : sortPar ((srcEv α β u v es e 0).map piF) = (sortPar (srcEv α β u v es e 0)).map piF :=
    sortPar_map_mono piF _ hnd (fun x _ y _ h => h)
  rw [hL, h0, hm1, hm0, List.map_map, List.map_map]
  rfl

/-- **Openness of the Gauss code.**  If the edge list `es` is regular at `(α, β)` (`Reg`), then the code at
`(α + ε u, β + ε v)` equals the code at `(α, β)` for all small `ε > 0`. -/
theorem gevs_open (α β u v : ℚ) (es : List Edge) (hR : Reg α β es) :
    ∃ ε0 : ℚ, 0 < ε0 ∧ ∀ ε : ℚ, 0 < ε → ε < ε0 → gevs (α + ε * u) (β + ε * v) es = gevs α β es := by
  have hAll : Ev (fun ε => ∀ e ∈ es, (sortPar (evOn (α + ε * u) (β + ε * v) es e)).map Prod.snd =
      (sortPar (evOn α β es e)).map Prod.snd) :=
    ev_list es (fun e ε => (sortPar (evOn (α + ε * u) (β + ε * v) es e)).map Prod.snd =
      (sortPar (evOn α β es e)).map Prod.snd) (fun e he => edge_open α β u v es hR e he)
  obtain ⟨δ, hδ, hp⟩ := hAll
  refine ⟨δ, hδ, fun ε h0 h1 => ?_⟩
  have hε := hp ε h0 h1
  unfold gevs
  apply List.flatMap_congr
  intro e he
  exact hε e he

end assemble

end Opn
end Lean42
