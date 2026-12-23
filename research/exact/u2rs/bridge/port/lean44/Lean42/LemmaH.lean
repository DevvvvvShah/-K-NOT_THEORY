/-
  Lean42.LemmaH -- heights over a free triangle.  Step H of TOPHYP_PLAN.md, section 9
  (design: ideation/DELTA_TO_R.md, 2.3 and 2.4).

  Setting.  A projection direction (α, β) (drawing `prj α β`), a triangle `abc` of Q^3 whose drawing is not
  degenerate, `O = det(π b - π a, π c - π a) ≠ 0`.  For a point `x` the numbers `lb x`, `lc x`, `la x = 1 - lb x - lc x`
  are the barycentric coordinates of the drawing of `x` in the drawn triangle, and `zT x = la x * a.z + lb x * b.z +
  lc x * c.z` is the height of the plane of `abc` over `x`.  `h x = x.z - zT x` is the height of `x` above that plane.
  * `H0`: a point whose drawing is in the drawn triangle and that lies in the plane is in the triangle.
  * `H1`: a segment that does not meet the triangle is, over the drawn triangle, entirely above or entirely below
    the plane: the sign of `h` is constant on the part of the segment whose drawing is in the drawn triangle.
-/
import Lean42.PolyGauss

namespace Lean42

section frame
variable (α β : ℚ) (a b c : Pt)

/-- determinant of two plane vectors -/
def det2 (u v : ℚ × ℚ) : ℚ := u.1 * v.2 - u.2 * v.1

/-- the orientation determinant of the drawn triangle -/
def Odet : ℚ :=
  det2 ((prj α β b).1 - (prj α β a).1, (prj α β b).2 - (prj α β a).2)
    ((prj α β c).1 - (prj α β a).1, (prj α β c).2 - (prj α β a).2)

/-- barycentric coordinate of the drawing of `x` belonging to `b` -/
def lb (x : Pt) : ℚ :=
  det2 ((prj α β x).1 - (prj α β a).1, (prj α β x).2 - (prj α β a).2)
    ((prj α β c).1 - (prj α β a).1, (prj α β c).2 - (prj α β a).2) / Odet α β a b c

/-- barycentric coordinate of the drawing of `x` belonging to `c` -/
def lc (x : Pt) : ℚ :=
  det2 ((prj α β b).1 - (prj α β a).1, (prj α β b).2 - (prj α β a).2)
    ((prj α β x).1 - (prj α β a).1, (prj α β x).2 - (prj α β a).2) / Odet α β a b c

/-- barycentric coordinate belonging to `a` -/
def la (x : Pt) : ℚ := 1 - lb α β a b c x - lc α β a b c x

/-- the height of the plane of `abc` over the drawing of `x` -/
def zT (x : Pt) : ℚ := la α β a b c x * a 2 + lb α β a b c x * b 2 + lc α β a b c x * c 2

/-- the height of `x` above the plane of `abc` -/
def hgt (x : Pt) : ℚ := x 2 - zT α β a b c x

/-- the drawing of `x` lies in the drawn triangle -/
def InDrawn (x : Pt) : Prop := 0 ≤ la α β a b c x ∧ 0 ≤ lb α β a b c x ∧ 0 ≤ lc α β a b c x

variable {α β a b c}

theorem recon_aux (a1 a2 b1 b2 c1 c2 x1 x2 : ℚ) (hO : (b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1) ≠ 0) :
    x1 = a1 + ((x1 - a1) * (c2 - a2) - (x2 - a2) * (c1 - a1)) / ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) * (b1 - a1) +
      ((b1 - a1) * (x2 - a2) - (b2 - a2) * (x1 - a1)) / ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) * (c1 - a1) ∧
    x2 = a2 + ((x1 - a1) * (c2 - a2) - (x2 - a2) * (c1 - a1)) / ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) * (b2 - a2) +
      ((b1 - a1) * (x2 - a2) - (b2 - a2) * (x1 - a1)) / ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) * (c2 - a2) := by
  have k1 : ((x1 - a1) * (c2 - a2) - (x2 - a2) * (c1 - a1)) / ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) * (b1 - a1) +
      ((b1 - a1) * (x2 - a2) - (b2 - a2) * (x1 - a1)) / ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) * (c1 - a1) = x1 - a1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hO]; ring
  have k2 : ((x1 - a1) * (c2 - a2) - (x2 - a2) * (c1 - a1)) / ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) * (b2 - a2) +
      ((b1 - a1) * (x2 - a2) - (b2 - a2) * (x1 - a1)) / ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) * (c2 - a2) = x2 - a2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hO]; ring
  constructor <;> linarith

/-- the drawing of a point is the barycentric combination of the drawings of the corners -/
theorem recon (hO : Odet α β a b c ≠ 0) (x : Pt) :
    prj α β x = ((prj α β a).1 + lb α β a b c x * ((prj α β b).1 - (prj α β a).1) +
        lc α β a b c x * ((prj α β c).1 - (prj α β a).1),
      (prj α β a).2 + lb α β a b c x * ((prj α β b).2 - (prj α β a).2) +
        lc α β a b c x * ((prj α β c).2 - (prj α β a).2)) := by
  simp only [lb, lc, Odet, det2] at hO ⊢
  have h := recon_aux (prj α β a).1 (prj α β a).2 (prj α β b).1 (prj α β b).2 (prj α β c).1 (prj α β c).2
    (prj α β x).1 (prj α β x).2 hO
  ext
  · exact h.1
  · exact h.2

/-- **H0.** A point whose drawing is in the drawn triangle and that lies in the plane of the triangle is in the
    triangle. -/
theorem H0 (hO : Odet α β a b c ≠ 0) (x : Pt) (hin : InDrawn α β a b c x) (hz : hgt α β a b c x = 0) :
    x ∈ tri a b c := by
  obtain ⟨hla, hlb, hlc⟩ := hin
  rw [mem_tri]
  refine ⟨lb α β a b c x, lc α β a b c x, hlb, hlc, ?_, ?_⟩
  · unfold la at hla; linarith
  · have hr := recon hO x
    have hr0 := congrArg Prod.fst hr
    have hr1 := congrArg Prod.snd hr
    simp only [prj] at hr0 hr1
    have hz' : x 2 = a 2 + lb α β a b c x * (b 2 - a 2) + lc α β a b c x * (c 2 - a 2) := by
      unfold hgt zT la at hz; linarith
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination hr0 - α * hz'
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination hr1 - β * hz'
    · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination hz'

/-- the point at parameter `t` of the segment from `x` to `y` -/
def lerp3 (x y : Pt) (t : ℚ) : Pt := x + t • (y - x)

theorem lb_lerp (x y : Pt) (t : ℚ) :
    lb α β a b c (lerp3 x y t) = lb α β a b c x + t * (lb α β a b c y - lb α β a b c x) := by
  simp only [lb, det2, prj, lerp3, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem lc_lerp (x y : Pt) (t : ℚ) :
    lc α β a b c (lerp3 x y t) = lc α β a b c x + t * (lc α β a b c y - lc α β a b c x) := by
  simp only [lc, det2, prj, lerp3, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem la_lerp (x y : Pt) (t : ℚ) :
    la α β a b c (lerp3 x y t) = la α β a b c x + t * (la α β a b c y - la α β a b c x) := by
  simp only [la, lb_lerp, lc_lerp]
  ring

theorem lerp3_apply (x y : Pt) (t : ℚ) (i : Fin 3) : lerp3 x y t i = x i + t * (y i - x i) := by
  simp [lerp3]

theorem hgt_lerp (x y : Pt) (t : ℚ) :
    hgt α β a b c (lerp3 x y t) = hgt α β a b c x + t * (hgt α β a b c y - hgt α β a b c x) := by
  simp only [hgt, zT, la_lerp, lb_lerp, lc_lerp, lerp3_apply]
  ring

/-- **H1.** A segment that does not meet the triangle is on one side of the plane of the triangle over the
    drawn triangle. -/
theorem H1 (hO : Odet α β a b c ≠ 0) (x y : Pt) (hfree : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 x y t ∉ tri a b c)
    (t1 t2 : ℚ) (h1 : 0 ≤ t1 ∧ t1 ≤ 1) (h2 : 0 ≤ t2 ∧ t2 ≤ 1)
    (d1 : InDrawn α β a b c (lerp3 x y t1)) (d2 : InDrawn α β a b c (lerp3 x y t2))
    (pos : 0 < hgt α β a b c (lerp3 x y t1)) : 0 < hgt α β a b c (lerp3 x y t2) := by
  by_contra hneg
  have hle : hgt α β a b c (lerp3 x y t2) ≤ 0 := not_lt.1 hneg
  have hne : hgt α β a b c (lerp3 x y t2) ≠ 0 := fun h0 =>
    hfree t2 h2.1 h2.2 (H0 hO _ d2 h0)
  have hlt : hgt α β a b c (lerp3 x y t2) < 0 := lt_of_le_of_ne hle hne
  set g1 := hgt α β a b c (lerp3 x y t1) with hg1
  set g2 := hgt α β a b c (lerp3 x y t2) with hg2
  have hden : 0 < g1 - g2 := by linarith
  set θ : ℚ := g1 / (g1 - g2) with hθ
  have hθ0 : 0 < θ := div_pos pos hden
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one hden]; linarith
  set t0 : ℚ := t1 + θ * (t2 - t1) with ht0
  have ht0b : 0 ≤ t0 ∧ t0 ≤ 1 := by
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  -- every affine function of the parameter is a convex combination at `t0`
  have comb : ∀ f : ℚ → ℚ, (∀ t, f t = f 0 + t * (f 1 - f 0)) → f t0 = (1 - θ) * f t1 + θ * f t2 := by
    intro f hf
    rw [hf t0, hf t1, hf t2]; simp only [ht0]; ring
  have hla : 0 ≤ la α β a b c (lerp3 x y t0) := by
    have := comb (fun t => la α β a b c (lerp3 x y t)) (by
      intro t
      simp only [la_lerp]
      ring)
    try simp only at this
    rw [this]; nlinarith [d1.1, d2.1]
  have hlb : 0 ≤ lb α β a b c (lerp3 x y t0) := by
    have := comb (fun t => lb α β a b c (lerp3 x y t)) (by
      intro t
      simp only [lb_lerp]
      ring)
    try simp only at this
    rw [this]; nlinarith [d1.2.1, d2.2.1]
  have hlc : 0 ≤ lc α β a b c (lerp3 x y t0) := by
    have := comb (fun t => lc α β a b c (lerp3 x y t)) (by
      intro t
      simp only [lc_lerp]
      ring)
    try simp only at this
    rw [this]; nlinarith [d1.2.2, d2.2.2]
  have hg0 : hgt α β a b c (lerp3 x y t0) = 0 := by
    have := comb (fun t => hgt α β a b c (lerp3 x y t)) (by
      intro t
      simp only [hgt_lerp]
      ring)
    try simp only at this
    rw [this]
    have : (1 - θ) * g1 + θ * g2 = 0 := by
      rw [hθ]; field_simp; ring
    exact this
  exact hfree t0 ht0b.1 ht0b.2 (H0 hO _ ⟨hla, hlb, hlc⟩ hg0)

end frame

end Lean42
