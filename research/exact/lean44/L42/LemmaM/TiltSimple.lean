/-
  TiltSimple: raising the vertices of a lattice polygon by amounts in [0, 1/2) keeps it simple.
  Statement: L42/LemmaM/Defs.lean (`TiltSimpleStmt`).  Plan: LEMMA_M_PLAN.md, TiltSimple section.

  Proof outline.  Write a raised point of the edge (u,v) as y + d e_z with y = u + t (v - u) on the
  original edge and 0 ≤ d < 1/2.  Two raised edges sharing a point x are handled by the direction of
  each edge:
  * both horizontal: the common level is one integer, so the original points coincide and the
    original polygon (simple, `latPoly_simple`) gives the endpoints;
  * horizontal and vertical: x lies over a lattice point of the horizontal edge at a level that the
    vertical edge reaches, so x is a raised endpoint of both;
  * both vertical: same column; heights force the two edges to be consecutive (sharing a vertex)
    or disjoint; equal pairs are excluded by `edges_no_swap`.
-/
import L42.LemmaM.Defs

namespace Lean42.LemmaM
open Lean42 Lean42.Spec

/-! ## Coordinates -/

theorem ts_pt3 {a b : Pt} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  funext i
  fin_cases i
  exacts [h0, h1, h2]

theorem ts_e0 (p : Pt) : (p + e3 2) 0 = p 0 := by simp [e3_apply]
theorem ts_e1 (p : Pt) : (p + e3 2) 1 = p 1 := by simp [e3_apply]
theorem ts_e2 (p : Pt) : (p + e3 2) 2 = p 2 + 1 := by simp [e3_apply]

theorem ts_lift0 (δ : Pt → ℚ) (p : Pt) : lift δ p 0 = p 0 := by simp [lift, e3_apply]
theorem ts_lift1 (δ : Pt → ℚ) (p : Pt) : lift δ p 1 = p 1 := by simp [lift, e3_apply]
theorem ts_lift2 (δ : Pt → ℚ) (p : Pt) : lift δ p 2 = p 2 + δ p := by simp [lift, e3_apply]

theorem ts_lift_eq {δ : Pt → ℚ} {p x : Pt} (h0 : x 0 = p 0) (h1 : x 1 = p 1)
    (h2 : x 2 = p 2 + δ p) : x = lift δ p :=
  ts_pt3 (by rw [ts_lift0]; exact h0) (by rw [ts_lift1]; exact h1) (by rw [ts_lift2]; exact h2)

/-- coordinates of a point of a raised segment -/
theorem ts_seg_coords (δ : Pt → ℚ) (u v : Pt) (t : ℚ) :
    (lift δ u + t • (lift δ v - lift δ u)) 0 = u 0 + t * (v 0 - u 0) ∧
    (lift δ u + t • (lift δ v - lift δ u)) 1 = u 1 + t * (v 1 - u 1) ∧
    (lift δ u + t • (lift δ v - lift δ u)) 2 =
      u 2 + t * (v 2 - u 2) + ((1 - t) * δ u + t * δ v) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ts_lift0, ts_lift1,
      ts_lift2] <;> ring

theorem ts_seg_lift {δ : Pt → ℚ} {u v x : Pt} (hx : x ∈ seg (lift δ u) (lift δ v)) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ x = lift δ u + t • (lift δ v - lift δ u) :=
  mem_seg.1 hx

theorem ts_seg_comm (a b : Pt) : seg a b = seg b a := by
  unfold seg
  rw [Set.pair_comm]

theorem ts_endpt {δ : Pt → ℚ} {u v x : Pt} {t : ℚ}
    (hx : x = lift δ u + t • (lift δ v - lift δ u)) (ht : t = 0 ∨ t = 1) :
    x = lift δ u ∨ x = lift δ v := by
  rcases ht with rfl | rfl
  · left; rw [hx]; simp
  · right; rw [hx]; simp

theorem ts_lerp_nonneg {t a b : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (1 - t) * a + t * b := by
  have h1 := mul_nonneg (sub_nonneg.2 ht1) ha
  have h2 := mul_nonneg ht0 hb
  linarith

theorem ts_lerp_lt {t a b : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a < 1 / 2) (hb : b < 1 / 2) :
    (1 - t) * a + t * b < 1 / 2 := by
  rcases lt_or_eq_of_le ht1 with h | h
  · have h1 : (1 - t) * a < (1 - t) * (1 / 2) := mul_lt_mul_of_pos_left ha (by linarith)
    have h2 : t * b ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left hb.le ht0
    linarith
  · rw [h]
    linarith [show ((1 : ℚ) - 1) * a = 0 by ring]

theorem ts_int_close {a b : ℤ} (h1 : (a : ℚ) - b < 1 / 2) (h2 : (b : ℚ) - a < 1 / 2) : a = b := by
  have h1' : a < b + 1 := by exact_mod_cast (show (a : ℚ) < b + 1 by linarith)
  have h2' : b < a + 1 := by exact_mod_cast (show (b : ℚ) < a + 1 by linarith)
  omega

theorem ts_lift_inj {δ : Pt → ℚ} (hδ : ∀ p, 0 ≤ δ p ∧ δ p < 1 / 2) {p q : Pt}
    (hp : IsLat p) (hq : IsLat q) (h : lift δ p = lift δ q) : p = q := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [ts_lift0, ts_lift0] at h0
  rw [ts_lift1, ts_lift1] at h1
  rw [ts_lift2, ts_lift2] at h2
  obtain ⟨a, ha⟩ := hp 2
  obtain ⟨b, hb⟩ := hq 2
  have hab : a = b :=
    ts_int_close (by linarith [(hδ p).1, (hδ q).2]) (by linarith [(hδ p).2, (hδ q).1])
  exact ts_pt3 h0 h1 (by rw [ha, hb, hab])

/-! ## Directions of unit lattice edges -/

theorem ts_ustep_cases {p q : Pt} (h : UStep p q) :
    q 2 = p 2 ∨ (q 0 = p 0 ∧ q 1 = p 1 ∧ (q 2 = p 2 + 1 ∨ q 2 = p 2 - 1)) := by
  obtain ⟨k, s, hs, rfl⟩ := h
  fin_cases k <;> rcases hs with rfl | rfl <;> simp [e3_apply, sub_eq_add_neg]

theorem ts_vert_cases {u v : Pt} (huv : UStep u v) (hv2 : v 2 ≠ u 2) :
    v = u + e3 2 ∨ u = v + e3 2 := by
  rcases ts_ustep_cases huv with h | ⟨h0, h1, h2 | h2⟩
  · exact absurd h hv2
  · left
    exact ts_pt3 (by rw [ts_e0]; exact h0) (by rw [ts_e1]; exact h1) (by rw [ts_e2]; exact h2)
  · right
    exact ts_pt3 (by rw [ts_e0]; exact h0.symm) (by rw [ts_e1]; exact h1.symm)
      (by rw [ts_e2]; linarith)

/-- the parameter of a unit-edge point that is an endpoint -/
theorem ts_t_zero {u v : Pt} (h : UStep u v) {t : ℚ} (hy : u + t • (v - u) = u) : t = 0 := by
  obtain ⟨k, s, hs, rfl⟩ := h
  have h1 : t • (s • e3 k) = 0 := by simpa using hy
  have h2 : t * s = 0 := by simpa [e3_apply] using congrFun h1 k
  rcases mul_eq_zero.1 h2 with h | h
  · exact h
  · rcases hs with rfl | rfl <;> norm_num at h

theorem ts_t_one {u v : Pt} (h : UStep u v) {t : ℚ} (hy : u + t • (v - u) = v) : t = 1 := by
  obtain ⟨k, s, hs, rfl⟩ := h
  have h2 : t * s = s := by simpa [e3_apply] using congrFun hy k
  have h3 : (t - 1) * s = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · rcases hs with rfl | rfl <;> norm_num at h

/-! ## Horizontal edge against vertical edge -/

theorem ts_hv {δ : Pt → ℚ} (hδ : ∀ p, 0 ≤ δ p ∧ δ p < 1 / 2) {u v w z x : Pt}
    (hu : IsLat u) (hw : IsLat w) (huv : UStep u v) (hh : v 2 = u 2)
    (hz0 : z 0 = w 0) (hz1 : z 1 = w 1) (hz2 : z 2 = w 2 + 1 ∨ z 2 = w 2 - 1)
    (hx1 : x ∈ seg (lift δ u) (lift δ v)) (hx2 : x ∈ seg (lift δ w) (lift δ z)) :
    (x = lift δ u ∨ x = lift δ v) ∧ (x = lift δ w ∨ x = lift δ z) := by
  obtain ⟨t, ht0, ht1, hxt⟩ := ts_seg_lift hx1
  obtain ⟨r, hr0, hr1, hxr⟩ := ts_seg_lift hx2
  have hX := ts_seg_coords δ u v t
  have hW := ts_seg_coords δ w z r
  rw [← hxt] at hX
  rw [← hxr] at hW
  obtain ⟨hX0, hX1, hX2⟩ := hX
  obtain ⟨hW0, hW1, hW2⟩ := hW
  obtain ⟨a0, ha0⟩ := hw 0
  obtain ⟨a1, ha1⟩ := hw 1
  obtain ⟨a2, ha2⟩ := hu 2
  obtain ⟨b2, hb2⟩ := hw 2
  have hDlo := ts_lerp_nonneg ht0 ht1 (hδ u).1 (hδ v).1
  have hDhi := ts_lerp_lt ht0 ht1 (hδ u).2 (hδ v).2
  have hD'lo := ts_lerp_nonneg hr0 hr1 (hδ w).1 (hδ z).1
  have hD'hi := ts_lerp_lt hr0 hr1 (hδ w).2 (hδ z).2
  have hx0 : x 0 = w 0 := by rw [hW0, hz0]; ring
  have hx1' : x 1 = w 1 := by rw [hW1, hz1]; ring
  have hY0 : (u + t • (v - u)) 0 = w 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linarith [hX0, hx0]
  have hY1 : (u + t • (v - u)) 1 = w 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linarith [hX1, hx1']
  have hY2 : (u + t • (v - u)) 2 = u 2 := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hh, sub_self, mul_zero,
      add_zero]
  have hYlat : IsLat (u + t • (v - u)) := by
    intro j
    fin_cases j
    exacts [⟨a0, hY0.trans ha0⟩, ⟨a1, hY1.trans ha1⟩, ⟨a2, hY2.trans ha2⟩]
  have hYmem : u + t • (v - u) ∈ seg u v := mem_seg.2 ⟨t, ht0, ht1, rfl⟩
  have hYe := lat_pt_on_edge hu huv hYmem hYlat
  -- the height of u is one of the two heights of the vertical edge
  have hxa : x 2 = (a2 : ℚ) + ((1 - t) * δ u + t * δ v) := by
    rw [hX2, hh, ha2]; ring
  have hPart : ∀ P : Pt, P 0 = w 0 → P 1 = w 1 → P 2 = u 2 → P = w ∨ P = z := by
    intro P p0 p1 p2
    rcases hz2 with hzz | hzz
    · have hxw : x 2 = (b2 : ℚ) + r + ((1 - r) * δ w + r * δ z) := by
        rw [hW2, hzz, hb2]; ring
      have i1 : a2 < b2 + 2 := by
        have : (a2 : ℚ) < b2 + 2 := by linarith
        exact_mod_cast this
      have i2 : b2 < a2 + 1 := by
        have : (b2 : ℚ) < a2 + 1 := by linarith
        exact_mod_cast this
      have hc : a2 = b2 ∨ a2 = b2 + 1 := by omega
      rcases hc with hc | hc
      · left
        exact ts_pt3 p0 p1 (by rw [p2, ha2, hb2, hc])
      · right
        exact ts_pt3 (p0.trans hz0.symm) (p1.trans hz1.symm)
          (by rw [p2, ha2, hzz, hb2, hc]; norm_num)
    · have hxw : x 2 = (b2 : ℚ) - r + ((1 - r) * δ w + r * δ z) := by
        rw [hW2, hzz, hb2]; ring
      have i1 : a2 < b2 + 1 := by
        have : (a2 : ℚ) < b2 + 1 := by linarith
        exact_mod_cast this
      have i2 : b2 - 2 < a2 := by
        have : (b2 : ℚ) - 2 < a2 := by linarith
        exact_mod_cast this
      have hc : a2 = b2 ∨ a2 = b2 - 1 := by omega
      rcases hc with hc | hc
      · left
        exact ts_pt3 p0 p1 (by rw [p2, ha2, hb2, hc])
      · right
        exact ts_pt3 (p0.trans hz0.symm) (p1.trans hz1.symm)
          (by rw [p2, ha2, hzz, hb2, hc]; norm_num)
  rcases hYe with hYu | hYv
  · have ht : t = 0 := ts_t_zero huv hYu
    have hxu : x = lift δ u := by rw [hxt, ht]; simp
    have hu0 : u 0 = w 0 := by rw [hYu] at hY0; exact hY0
    have hu1 : u 1 = w 1 := by rw [hYu] at hY1; exact hY1
    rcases hPart u hu0 hu1 rfl with h | h
    · exact ⟨Or.inl hxu, Or.inl (by rw [hxu, h])⟩
    · exact ⟨Or.inl hxu, Or.inr (by rw [hxu, h])⟩
  · have ht : t = 1 := ts_t_one huv hYv
    have hxv : x = lift δ v := by rw [hxt, ht]; simp
    have hv0 : v 0 = w 0 := by rw [hYv] at hY0; exact hY0
    have hv1 : v 1 = w 1 := by rw [hYv] at hY1; exact hY1
    rcases hPart v hv0 hv1 hh with h | h
    · exact ⟨Or.inr hxv, Or.inl (by rw [hxv, h])⟩
    · exact ⟨Or.inr hxv, Or.inr (by rw [hxv, h])⟩

/-! ## Two vertical edges in the same column, both pointing up -/

theorem ts_vv {δ : Pt → ℚ} (hδ : ∀ p, 0 ≤ δ p ∧ δ p < 1 / 2) {u w x : Pt}
    (hu : IsLat u) (hw : IsLat w) (hne : ¬ (u = w ∧ u + e3 2 = w + e3 2))
    (hx1 : x ∈ seg (lift δ u) (lift δ (u + e3 2)))
    (hx2 : x ∈ seg (lift δ w) (lift δ (w + e3 2))) :
    (x = lift δ u ∨ x = lift δ (u + e3 2)) ∧ (x = lift δ w ∨ x = lift δ (w + e3 2)) := by
  obtain ⟨t, ht0, ht1, hxt⟩ := ts_seg_lift hx1
  obtain ⟨r, hr0, hr1, hxr⟩ := ts_seg_lift hx2
  have hX := ts_seg_coords δ u (u + e3 2) t
  have hW := ts_seg_coords δ w (w + e3 2) r
  rw [← hxt] at hX
  rw [← hxr] at hW
  obtain ⟨hX0, hX1, hX2⟩ := hX
  obtain ⟨hW0, hW1, hW2⟩ := hW
  simp only [ts_e0, ts_e1, ts_e2] at hX0 hX1 hX2 hW0 hW1 hW2
  obtain ⟨A, hA⟩ := hu 2
  obtain ⟨C, hC⟩ := hw 2
  have hx0 : x 0 = u 0 := by rw [hX0]; ring
  have hx1' : x 1 = u 1 := by rw [hX1]; ring
  have hx0' : x 0 = w 0 := by rw [hW0]; ring
  have hx1'' : x 1 = w 1 := by rw [hW1]; ring
  have hu01 : u 0 = w 0 := hx0.symm.trans hx0'
  have hu11 : u 1 = w 1 := hx1'.symm.trans hx1''
  have hXh : x 2 = (A : ℚ) + t + ((1 - t) * δ u + t * δ (u + e3 2)) := by
    rw [hX2, hA]; ring
  have hWh : x 2 = (C : ℚ) + r + ((1 - r) * δ w + r * δ (w + e3 2)) := by
    rw [hW2, hC]; ring
  have hdu := hδ u
  have hdw := hδ w
  have hdv := hδ (u + e3 2)
  have hdz := hδ (w + e3 2)
  have b1 : (A : ℚ) + δ u ≤ x 2 := by
    linarith [mul_nonneg ht0 (show (0 : ℚ) ≤ 1 + δ (u + e3 2) - δ u by linarith)]
  have b2 : x 2 ≤ (A : ℚ) + 1 + δ (u + e3 2) := by
    linarith [mul_nonneg (show (0 : ℚ) ≤ 1 - t by linarith)
      (show (0 : ℚ) ≤ 1 + δ (u + e3 2) - δ u by linarith)]
  have b3 : (C : ℚ) + δ w ≤ x 2 := by
    linarith [mul_nonneg hr0 (show (0 : ℚ) ≤ 1 + δ (w + e3 2) - δ w by linarith)]
  have b4 : x 2 ≤ (C : ℚ) + 1 + δ (w + e3 2) := by
    linarith [mul_nonneg (show (0 : ℚ) ≤ 1 - r by linarith)
      (show (0 : ℚ) ≤ 1 + δ (w + e3 2) - δ w by linarith)]
  have key : C ≥ A + 2 ∨ C = A + 1 ∨ C = A ∨ C = A - 1 ∨ C ≤ A - 2 := by omega
  rcases key with h | h | h | h | h
  · exfalso
    have hh : (C : ℚ) ≥ A + 2 := by exact_mod_cast h
    linarith [hdv.2, hdw.1]
  · -- C = A + 1: w is the top vertex of u, so the two raised edges share the raised point of w
    have hCA : (C : ℚ) = A + 1 := by rw [h]; push_cast; ring
    have hwv : w = u + e3 2 :=
      ts_pt3 (by rw [ts_e0]; exact hu01.symm) (by rw [ts_e1]; exact hu11.symm)
        (by rw [ts_e2, hC, hCA, hA])
    subst hwv
    have hxv : x = lift δ (u + e3 2) :=
      ts_lift_eq (by rw [ts_e0]; exact hx0) (by rw [ts_e1]; exact hx1')
        (by rw [ts_e2]; linarith)
    exact ⟨Or.inr hxv, Or.inl hxv⟩
  · -- C = A: the two edges are the same edge
    exfalso
    apply hne
    have hwu : w = u := ts_pt3 hu01.symm hu11.symm (by rw [hC, h, hA])
    exact ⟨hwu.symm, by rw [hwu]⟩
  · -- C = A - 1: the top of w is u, so the raised point of u is shared
    have hCA : (C : ℚ) = A - 1 := by rw [h]; push_cast; ring
    have hzu : w + e3 2 = u :=
      ts_pt3 (by rw [ts_e0]; exact hu01.symm) (by rw [ts_e1]; exact hu11.symm)
        (by rw [ts_e2, hC, hA, hCA]; ring)
    rw [hzu] at b4
    have hxu : x = lift δ u :=
      ts_lift_eq hx0 hx1' (by linarith only [b1, b4, hA, hCA])
    exact ⟨Or.inl hxu, Or.inr (by rw [hzu]; exact hxu)⟩
  · exfalso
    have hh : (C : ℚ) + 2 ≤ A := by exact_mod_cast (by omega : C + 2 ≤ A)
    linarith [hdz.2, hdu.1]

/-- two vertical edges, each given in either direction -/
theorem ts_vv_gen {δ : Pt → ℚ} (hδ : ∀ p, 0 ≤ δ p ∧ δ p < 1 / 2) {u v w z x : Pt}
    (hu : IsLat u) (hv : IsLat v) (hw : IsLat w) (hz : IsLat z)
    (hup : v = u + e3 2 ∨ u = v + e3 2) (hwz : z = w + e3 2 ∨ w = z + e3 2)
    (hne : ¬ ((u = w ∧ v = z) ∨ (u = z ∧ v = w)))
    (hx1 : x ∈ seg (lift δ u) (lift δ v)) (hx2 : x ∈ seg (lift δ w) (lift δ z)) :
    (x = lift δ u ∨ x = lift δ v) ∧ (x = lift δ w ∨ x = lift δ z) := by
  rcases hup with rfl | rfl <;> rcases hwz with rfl | rfl
  · exact ts_vv hδ hu hw (fun h => hne (Or.inl h)) hx1 hx2
  · rw [ts_seg_comm] at hx2
    have := ts_vv hδ hu hz (fun h => hne (Or.inr h)) hx1 hx2
    exact ⟨this.1, this.2.symm⟩
  · rw [ts_seg_comm] at hx1
    have := ts_vv hδ hv hw (fun h => hne (Or.inr ⟨h.2, h.1⟩)) hx1 hx2
    exact ⟨this.1.symm, this.2⟩
  · rw [ts_seg_comm] at hx1 hx2
    have := ts_vv hδ hv hz (fun h => hne (Or.inl ⟨h.2, h.1⟩)) hx1 hx2
    exact ⟨this.1.symm, this.2.symm⟩

/-! ## Two original edges, raised -/

theorem ts_pair {L : List Pt} {δ : Pt → ℚ} (hδ : ∀ p, 0 ≤ δ p ∧ δ p < 1 / 2) (hL : LatPoly L)
    {u v w z x : Pt} (he : (u, v) ∈ edges L) (hf : (w, z) ∈ edges L) (hne : (u, v) ≠ (w, z))
    (hx1 : x ∈ seg (lift δ u) (lift δ v)) (hx2 : x ∈ seg (lift δ w) (lift δ z)) :
    (x = lift δ u ∨ x = lift δ v) ∧ (x = lift δ w ∨ x = lift δ z) := by
  have hLP : LatPoly L := hL
  obtain ⟨h4, hnd, hl, hu⟩ := hL
  have huv : UStep u v := hu (u, v) he
  have hwz : UStep w z := hu (w, z) hf
  have hlu : IsLat u := hl u (mem_edges_fst he)
  have hlv : IsLat v := hl v (mem_edges_snd he)
  have hlw : IsLat w := hl w (mem_edges_fst hf)
  have hlz : IsLat z := hl z (mem_edges_snd hf)
  have h3 : 3 ≤ L.length := by omega
  have hsimp := (latPoly_simple hLP).2.2 (u, v) he (w, z) hf hne
  have hns : ¬ (u = z ∧ v = w) := fun h => edges_no_swap hnd h3 he hf h.1 h.2
  obtain ⟨t, ht0, ht1, hxt⟩ := ts_seg_lift hx1
  obtain ⟨r, hr0, hr1, hxr⟩ := ts_seg_lift hx2
  rcases eq_or_ne (v 2) (u 2) with hv2 | hv2 <;> rcases eq_or_ne (z 2) (w 2) with hz2 | hz2
  · -- both horizontal: the original points coincide
    have hX := ts_seg_coords δ u v t
    have hW := ts_seg_coords δ w z r
    rw [← hxt] at hX
    rw [← hxr] at hW
    obtain ⟨hX0, hX1, hX2⟩ := hX
    obtain ⟨hW0, hW1, hW2⟩ := hW
    have hD1 := ts_lerp_nonneg ht0 ht1 (hδ u).1 (hδ v).1
    have hD2 := ts_lerp_lt ht0 ht1 (hδ u).2 (hδ v).2
    have hD3 := ts_lerp_nonneg hr0 hr1 (hδ w).1 (hδ z).1
    have hD4 := ts_lerp_lt hr0 hr1 (hδ w).2 (hδ z).2
    have hX2' : x 2 = u 2 + ((1 - t) * δ u + t * δ v) := by rw [hX2, hv2]; ring
    have hW2' : x 2 = w 2 + ((1 - r) * δ w + r * δ z) := by rw [hW2, hz2]; ring
    obtain ⟨a2, ha2⟩ := hlu 2
    obtain ⟨b2, hb2⟩ := hlw 2
    have hu2w2 : u 2 = w 2 := by
      have e : a2 = b2 := ts_int_close (by linarith) (by linarith)
      rw [ha2, hb2, e]
    have hyy : u + t • (v - u) = w + r • (z - w) := by
      apply ts_pt3
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linarith
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linarith
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [hv2, hz2, hu2w2]; ring
    have hYmem : u + t • (v - u) ∈ seg u v := mem_seg.2 ⟨t, ht0, ht1, rfl⟩
    have hYmem' : u + t • (v - u) ∈ seg w z := by
      rw [hyy]; exact mem_seg.2 ⟨r, hr0, hr1, rfl⟩
    obtain ⟨hPu, hPw⟩ := hsimp _ hYmem hYmem'
    constructor
    · rcases hPu with h | h
      · exact Or.inl (by rw [hxt, ts_t_zero huv h]; simp)
      · exact Or.inr (by rw [hxt, ts_t_one huv h]; simp)
    · rcases hPw with h | h
      · have h' : w + r • (z - w) = w := by rw [← hyy]; exact h
        exact Or.inl (by rw [hxr, ts_t_zero hwz h']; simp)
      · have h' : w + r • (z - w) = z := by rw [← hyy]; exact h
        exact Or.inr (by rw [hxr, ts_t_one hwz h']; simp)
  · rcases ts_ustep_cases hwz with h | ⟨h0, h1, h2⟩
    · exact absurd h hz2
    · exact ts_hv hδ hlu hlw huv hv2 h0 h1 h2 hx1 hx2
  · rcases ts_ustep_cases huv with h | ⟨h0, h1, h2⟩
    · exact absurd h hv2
    · have := ts_hv hδ hlw hlu hwz hz2 h0 h1 h2 hx2 hx1
      exact ⟨this.2, this.1⟩
  · have hup := ts_vert_cases huv hv2
    have hwz' := ts_vert_cases hwz hz2
    have hne' : ¬ ((u = w ∧ v = z) ∨ (u = z ∧ v = w)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hne (by rw [h1, h2])
      · exact hns ⟨h1, h2⟩
    exact ts_vv_gen hδ hlu hlv hlw hlz hup hwz' hne' hx1 hx2

/-! ## The theorem -/

theorem tiltSimple : TiltSimpleStmt := by
  unfold TiltSimpleStmt
  intro L δ hL hδ
  obtain ⟨h4, hnd, hl, hu⟩ := hL
  refine ⟨by rw [List.length_map]; omega, ?_, ?_⟩
  · exact List.Nodup.map_on (fun p hp q hq h => ts_lift_inj hδ (hl p hp) (hl q hq) h) hnd
  · intro e he e' he' hne
    rw [edges_map] at he he'
    obtain ⟨⟨u, v⟩, he0, rfl⟩ := List.mem_map.1 he
    obtain ⟨⟨w, z⟩, hf0, rfl⟩ := List.mem_map.1 he'
    have hne0 : (u, v) ≠ (w, z) := fun h => hne (by rw [h])
    unfold PairOK
    intro x hx1 hx2
    exact ts_pair hδ ⟨h4, hnd, hl, hu⟩ he0 hf0 hne0 hx1 hx2

end Lean42.LemmaM
