/-
  The strengthening `-tauz` of the ray obligation of the mirror rule tau.

  w starts with exactly k letters e at the origin, on the lowest level z = 0.  If the polygon has a vertex on the ray
  {(x, 0, 0) : x > k}, the plane z = 1/2 is crossed at least 4 times.  Otherwise the vertices of level 0 form one
  geodesic arc (`OuterStairStmt`), which passes 0 and (k, 0, 0) and the vertex on the ray: the letter after
  (k, 0, 0) would be e, or (k = 0) the letter before the origin would be west, which the orientation rule excludes.
-/
import L42.LemmaM.Rules

set_option autoImplicit false

namespace Lean42.LemmaM.Tauz
open Lean42 Lean42.Spec Lean42.LemmaM

def TauzStmt : Prop :=
  ∀ (P : List Pt) (w : List ℕ), Shortest P w → ∀ (k j : ℕ), k < w.length → j < w.length →
    (∀ t, t < w.length → 0 ≤ (vtx w t).z) → (∃ t, t < w.length ∧ 0 < (vtx w t).z) →
    (∀ s, s < k → dir w s = 0) → dir w k ≠ 0 → (k = 0 → dir w (w.length - 1) ≠ 1) →
    (vtx w j).y = 0 → (vtx w j).z = 0 → (k : ℤ) < (vtx w j).x →
    4 ≤ crossCount w 2 0

theorem tri (u v x : V3) : dist1 u x ≤ dist1 u v + dist1 v x := by
  unfold dist1
  have h1 := abs_sub_le u.x v.x x.x
  have h2 := abs_sub_le u.y v.y x.y
  have h3 := abs_sub_le u.z v.z x.z
  omega

theorem symm (u v : V3) : dist1 u v = dist1 v u := by
  unfold dist1; rw [abs_sub_comm u.x, abs_sub_comm u.y, abs_sub_comm u.z]

theorem unit_step (d : ℕ) (hd : d < 6) (v : V3) : dist1 (v + unit d) v = 1 := by
  have hx : (v + unit d).x = v.x + (unit d).x := rfl
  have hy : (v + unit d).y = v.y + (unit d).y := rfl
  have hz : (v + unit d).z = v.z + (unit d).z := rfl
  unfold dist1
  rw [hx, hy, hz]
  simp only [add_sub_cancel_left]
  interval_cases d <;> simp [unit]

theorem lip {w : List ℕ} (hw : IsPolygon w) (a s : ℕ) : ∀ n, dist1 (cv w a (s + n)) (cv w a s) ≤ n := by
  intro n
  induction n with
  | zero => simp [dist1]
  | succ n ih =>
    have h := tri (cv w a (s + (n + 1))) (cv w a (s + n)) (cv w a s)
    have e : cv w a (s + (n + 1)) = cv w a (s + n) + unit (dir w ((a + (s + n)) % w.length)) := by
      rw [← add_assoc]; exact cv_succ hw a (s + n)
    rw [e] at h ⊢
    rw [unit_step _ (dir_lt6 hw _)] at h
    push_cast; omega

/-- on a geodesic arc the distance of two vertices is the number of steps between them -/
theorem geo {w : List ℕ} (hw : IsPolygon w) (a m : ℕ) (hm : (m : ℤ) = dist1 (cv w a m) (cv w a 0))
    (s n : ℕ) (h : s + n ≤ m) : dist1 (cv w a (s + n)) (cv w a s) = n := by
  have h1 := lip hw a 0 s
  have h2 := lip hw a s n
  have h3 := lip hw a (s + n) (m - (s + n))
  rw [show s + n + (m - (s + n)) = m by omega] at h3
  rw [zero_add] at h1
  have t1 := tri (cv w a m) (cv w a (s + n)) (cv w a 0)
  have t2 := tri (cv w a (s + n)) (cv w a s) (cv w a 0)
  omega

/-- the point next to p on the way to q, both on one x-line -/
theorem between (p q v : V3) (hy : q.y = p.y) (hz : q.z = p.z) (D : ℤ) (hD : q.x = p.x + D)
    (h1 : dist1 v p = 1) (h2 : dist1 q v = D - 1) : v.x = p.x + 1 := by
  unfold dist1 at h1 h2
  have a1 := le_abs_self (v.x - p.x); have a2 := neg_abs_le (v.x - p.x)
  have b1 := le_abs_self (q.x - v.x); have b2 := neg_abs_le (q.x - v.x)
  have c1 := abs_nonneg (v.y - p.y); have c2 := abs_nonneg (v.z - p.z)
  have e1 : |q.y - v.y| = |v.y - p.y| := by rw [hy, abs_sub_comm]
  have e2 : |q.z - v.z| = |v.z - p.z| := by rw [hz, abs_sub_comm]
  rw [e1, e2] at h2
  omega

theorem unit_x_pos (d : ℕ) (hd : d < 6) (h : (unit d).x = 1) : d = 0 := by
  interval_cases d <;> simp_all [unit]

theorem unit_x_neg (d : ℕ) (hd : d < 6) (h : (unit d).x = -1) : d = 1 := by
  interval_cases d <;> simp_all [unit]

theorem tauz (hO : OuterStairStmt) : TauzStmt := by
  intro P w hsh k j hk hj hlow hup he hke horient hjy hjz hjx
  have hw : IsPolygon w := hsh.1.1
  have hn : 4 ≤ w.length := hw.1
  by_contra hc
  push_neg at hc
  have crd2 : ∀ v : V3, crd 2 v = v.z := fun _ => rfl
  obtain ⟨a, m, ha, hm2, hrun, hgeo, -⟩ := hO P w hsh 2 (-1) 0 (by omega) (Or.inr rfl)
    (fun t ht => by have := hlow t ht; rw [crd2]; omega)
    ⟨0, by omega, by rw [vtx_zero]; rfl⟩
    (by obtain ⟨t, ht, h⟩ := hup; exact ⟨t, ht, by rw [crd2]; omega⟩)
    (by simpa using hc)
  -- vertices of the first run
  have hv : ∀ s, s ≤ k → vtx w s = ⟨(s : ℤ), 0, 0⟩ := by
    intro s
    induction s with
    | zero => intro _; rw [vtx_zero]; rfl
    | succ s ih =>
      intro hs
      rw [vtx_succ w s (by omega), ih (by omega), he s (by omega)]
      apply v3_ext'
      · show (s : ℤ) + 1 = _; push_cast; rfl
      · rfl
      · rfl
  -- the position of a vertex in the arc
  have hpos : ∀ i, i < w.length → (vtx w i).z = 0 → ∃ t, t ≤ m ∧ (a + t) % w.length = i ∧ cv w a t = vtx w i := by
    intro i hi hz
    have key : (a + (i + w.length - a) % w.length) % w.length = i := by
      rw [Nat.add_mod_mod, show a + (i + w.length - a) = i + w.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    have hlt : (i + w.length - a) % w.length < w.length := Nat.mod_lt _ (by omega)
    have hcv : cv w a ((i + w.length - a) % w.length) = vtx w i := by unfold cv; rw [key]
    refine ⟨_, (hrun _ hlt).1 ?_, key, hcv⟩
    rw [hcv, crd2, hz]; rfl
  obtain ⟨t0, h0m, h0i, h0v⟩ := hpos 0 (by omega) (by rw [vtx_zero]; rfl)
  obtain ⟨tj, hjm, hji, hjv⟩ := hpos j hj hjz
  have hidx : ∀ s, s < w.length → (a + (t0 + s)) % w.length = s := by
    intro s hs
    rw [← add_assoc, Nat.add_mod, h0i, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs]
  have hrk : ∀ s, s ≤ k → t0 + s ≤ m := by
    intro s
    induction s with
    | zero => intro _; exact h0m
    | succ s ih =>
      intro hs
      have := ih (by omega)
      refine (hrun (t0 + (s + 1)) (by omega)).1 ?_
      unfold cv
      rw [hidx (s + 1) (by omega), hv (s + 1) hs, crd2]; rfl
  have hkm := hrk k le_rfl
  have hkv : cv w a (t0 + k) = ⟨(k : ℤ), 0, 0⟩ := by unfold cv; rw [hidx k hk, hv k le_rfl]
  have h0v' : cv w a t0 = ⟨0, 0, 0⟩ := by rw [h0v, vtx_zero]; rfl
  -- distances on the x-line
  have dline : ∀ (x : ℤ), 0 ≤ (vtx w j).x - x → dist1 (vtx w j) ⟨x, 0, 0⟩ = (vtx w j).x - x := by
    intro x hx
    unfold dist1
    simp only [hjy, hjz, sub_self, abs_zero, add_zero]
    exact abs_of_nonneg hx
  have dk := dline k (by omega)
  have d0 := dline 0 (by omega)
  rcases Nat.lt_or_ge (t0 + k) tj with hlt | hge
  · -- the ray vertex comes later: the letter after the run is e
    have g1 := geo hw a m hgeo (t0 + k) (tj - (t0 + k)) (by omega)
    have g2 := geo hw a m hgeo (t0 + k + 1) (tj - (t0 + k + 1)) (by omega)
    rw [show t0 + k + (tj - (t0 + k)) = tj by omega, hjv, hkv, dk] at g1
    rw [show t0 + k + 1 + (tj - (t0 + k + 1)) = tj by omega, hjv] at g2
    have hs := cv_succ hw a (t0 + k)
    rw [hidx k hk, hkv] at hs
    have hs1 := unit_step (dir w k) (dir_lt6 hw k) ⟨(k : ℤ), 0, 0⟩
    rw [← hs] at hs1
    have hb := between ⟨(k : ℤ), 0, 0⟩ (vtx w j) (cv w a (t0 + k + 1)) hjy hjz ((vtx w j).x - k)
      (by show _ = (k : ℤ) + _; ring) hs1 (by rw [g2]; omega)
    rw [hs] at hb
    have hx : (k : ℤ) + (unit (dir w k)).x = k + 1 := hb
    exact hke (unit_x_pos _ (dir_lt6 hw k) (by omega))
  · -- it comes earlier
    rcases Nat.lt_or_ge tj t0 with h1 | h1
    · have g0 := geo hw a m hgeo tj (t0 - tj) (by omega)
      have gk := geo hw a m hgeo tj (t0 + k - tj) (by omega)
      rw [show tj + (t0 - tj) = t0 by omega, hjv, h0v', symm, d0] at g0
      rw [show tj + (t0 + k - tj) = t0 + k by omega, hjv, hkv, symm, dk] at gk
      have hk0 : k = 0 := by omega
      have g3 := geo hw a m hgeo tj (t0 - 1 - tj) (by omega)
      rw [show tj + (t0 - 1 - tj) = t0 - 1 by omega, hjv, symm] at g3
      have hs := cv_succ hw a (t0 - 1)
      rw [show t0 - 1 + 1 = t0 by omega] at hs
      have hi1 : (a + (t0 - 1)) % w.length = w.length - 1 := by
        have h2 : (a + (t0 - 1) + 1) % w.length = 0 := by
          rw [show a + (t0 - 1) + 1 = a + t0 by omega]; exact h0i
        have h3 := Nat.mod_lt (a + (t0 - 1)) (show 0 < w.length by omega)
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < w.length by omega)] at h2
        by_contra h4
        rw [Nat.mod_eq_of_lt (by omega)] at h2
        omega
      rw [hi1] at hs
      have hs1 := unit_step (dir w (w.length - 1)) (dir_lt6 hw _) (cv w a (t0 - 1))
      rw [← hs, symm, h0v'] at hs1
      have hb := between ⟨0, 0, 0⟩ (vtx w j) (cv w a (t0 - 1)) hjy hjz ((vtx w j).x)
        (by show _ = (0 : ℤ) + _; ring) hs1 (by rw [g3]; omega)
      have hb' : (cv w a (t0 - 1)).x = 1 := by rw [hb]; rfl
      have hx : (cv w a t0).x = (cv w a (t0 - 1)).x + (unit (dir w (w.length - 1))).x := by rw [hs]; rfl
      rw [h0v', hb'] at hx
      have hx' : (0 : ℤ) = 1 + (unit (dir w (w.length - 1))).x := hx
      exact horient hk0 (unit_x_neg _ (dir_lt6 hw _) (by omega))
    · -- inside the first run its x-coordinate is at most k
      have hi : (a + (t0 + (tj - t0))) % w.length = tj - t0 := hidx _ (by omega)
      rw [show t0 + (tj - t0) = tj by omega, hji] at hi
      have := hv j (by omega)
      rw [this] at hjx
      have hjx' : (k : ℤ) < (j : ℤ) := hjx
      omega

end Lean42.LemmaM.Tauz
