/-
  L42.SP.Plane — soundness of the plane-crossing debt (search tag: DMON9, under the hypothesis
  `PlaneOK`, Lemma 3 of the paper).

  Fix an axis and let G t be the coordinate of the vertex v_{t mod N}.  G is periodic (period N) and
  moves by at most one per step.  `ecr G p t` is 1 when the edge from t to t + 1 crosses the mid-plane
  p + 1/2, and `crS G p a n` counts the crossings of the edges a, ..., a + n - 1.
  1. `crS_par`: an edge crosses the mid-plane exactly when its end points are on different sides, so
     crS G p a n has the parity of [G a <= p] + [G (a + n) <= p].  Hence a closed polygon crosses every
     mid-plane an even number of times, and a polygon with vertices on both sides crosses it at least
     once (`total_pos`), so at least twice.
  2. `crS_shift`: by periodicity the count over any N consecutive edges is the total count.
  3. `sum_crS_le`: an edge whose end points differ crosses exactly one mid-plane of the axis (the one
     between its levels) and an edge on another axis crosses none.  So the sum of the crossings of the
     gap over the mid-planes lo, ..., hi - 1 is at most the number of the gap's letters on the axis.
  4. `planeDebt_le`: the placed chain v_{N-T}, ..., v_N = v_0, ..., v_H crosses the mid-plane pl times
     (`crossL_range`), the gap crosses it the rest of the total.  The total is even, at least 2 for
     lo <= p < hi, and at least 4 when lo < p and p + 1 < hi (by `PlaneOK`).  So the gap crosses it at
     least `owe pl need` times, and summing over the mid-planes, `planeDebt` is at most the gap's
     letters on the axis.
-/
import L42.SP.Aot

namespace L42.SP
open Lean42.Spec L42

/-! ## 1. Crossings of a sequence of levels -/

/-- 1 if the step from G t to G (t + 1) crosses the mid-plane p + 1/2 -/
def ecr (G : Nat → Int) (p : Int) (t : Nat) : Nat :=
  if min (G t) (G (t + 1)) = p ∧ G t ≠ G (t + 1) then 1 else 0

/-- the crossings of the steps a, ..., a + n - 1 -/
def crS (G : Nat → Int) (p : Int) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => crS G p a n + ecr G p (a + n)

theorem crS_add (G : Nat → Int) (p : Int) (a m : Nat) : ∀ n, crS G p a (m + n) = crS G p a m + crS G p (a + m) n
  | 0 => rfl
  | n + 1 => by
    rw [← Nat.add_assoc, crS, crS, crS_add G p a m n, show a + (m + n) = a + m + n by omega]
    omega

theorem crS_one_add (G : Nat → Int) (p : Int) (a n : Nat) : crS G p a (1 + n) = ecr G p a + crS G p (a + 1) n := by
  rw [crS_add]; simp [crS]

/-- the count depends only on the levels G a, ..., G (a + n) -/
theorem crS_congr {G G' : Nat → Int} (p : Int) (a : Nat) : ∀ n, (∀ t, a ≤ t → t ≤ a + n → G t = G' t) →
    crS G p a n = crS G' p a n
  | 0, _ => rfl
  | n + 1, h => by
    rw [crS, crS, crS_congr p a n (fun t h1 h2 => h t h1 (by omega))]
    unfold ecr
    rw [h (a + n) (by omega) (by omega), h (a + n + 1) (by omega) (by omega)]

/-- the steps of G change the level by at most one -/
def Step1 (G : Nat → Int) : Prop := ∀ t, G (t + 1) - G t ≤ 1 ∧ G t - G (t + 1) ≤ 1

/-- the side of a level: 1 if it is at most p -/
def side (p x : Int) : Nat := if x ≤ p then 1 else 0

theorem side_le (p x : Int) : side p x ≤ 1 := by unfold side; split <;> omega

theorem ecr_side {G : Nat → Int} (h1 : Step1 G) (p : Int) (t : Nat) :
    (ecr G p t + side p (G t) + side p (G (t + 1))) % 2 = 0 := by
  have := h1 t
  unfold ecr side
  split <;> split <;> split <;> omega

theorem crS_par {G : Nat → Int} (h1 : Step1 G) (p : Int) (a : Nat) : ∀ n,
    (crS G p a n + side p (G a) + side p (G (a + n))) % 2 = 0
  | 0 => by simp only [crS, Nat.add_zero]; unfold side; split <;> omega
  | n + 1 => by
    have ih := crS_par h1 p a n
    have e := ecr_side h1 p (a + n)
    rw [crS, show a + (n + 1) = a + n + 1 by omega]
    omega

/-- two levels on different sides of the mid-plane: some step between them crosses it -/
theorem crS_pos {G : Nat → Int} (h1 : Step1 G) (p : Int) (a n : Nat) (h : side p (G a) ≠ side p (G (a + n))) :
    1 ≤ crS G p a n := by
  have := crS_par h1 p a n
  have := side_le p (G a)
  have := side_le p (G (a + n))
  omega

/-! ## 2. Periodic sequences -/

def Per (G : Nat → Int) (N : Nat) : Prop := ∀ t, G (t + N) = G t

theorem per_mul {G : Nat → Int} {N : Nat} (hP : Per G N) (x : Nat) : ∀ k, G (x + N * k) = G x
  | 0 => by simp
  | k + 1 => by rw [show x + N * (k + 1) = x + N * k + N by rw [Nat.mul_succ]; omega, hP, per_mul hP x k]

theorem per_mod {G : Nat → Int} {N : Nat} (hP : Per G N) (t : Nat) : G t = G (t % N) := by
  conv => lhs; rw [← Nat.mod_add_div t N]
  exact per_mul hP _ _

theorem crS_shift {G : Nat → Int} {N : Nat} (hP : Per G N) (p : Int) : ∀ a, crS G p a N = crS G p 0 N
  | 0 => rfl
  | a + 1 => by
    have e1 := crS_one_add G p a N
    have e2 : crS G p a (N + 1) = crS G p a N + ecr G p (a + N) := rfl
    have e3 : ecr G p (a + N) = ecr G p a := by
      unfold ecr; rw [hP, show a + N + 1 = a + 1 + N by omega, hP]
    rw [Nat.add_comm N 1] at e2
    rw [← crS_shift hP p a]
    omega

/-- the total crossing count of a closed sequence is even -/
theorem total_even {G : Nat → Int} {N : Nat} (h1 : Step1 G) (hP : Per G N) (p : Int) :
    crS G p 0 N % 2 = 0 := by
  have := crS_par h1 p 0 N
  rw [Nat.zero_add, show N = 0 + N by omega, hP] at this
  rw [show (0 : Nat) + N = N by omega] at this
  unfold side at this
  split at this <;> omega

/-- a closed sequence with levels on both sides crosses the mid-plane -/
theorem total_pos {G : Nat → Int} {N : Nat} (h1 : Step1 G) (hP : Per G N) (hN : 0 < N) (p : Int)
    {t1 t2 : Nat} (ht1 : G t1 ≤ p) (ht2 : p < G t2) : 1 ≤ crS G p 0 N := by
  rw [per_mod hP t1] at ht1
  rw [per_mod hP t2] at ht2
  have a1 := Nat.mod_lt t1 hN
  have a2 := Nat.mod_lt t2 hN
  generalize t1 % N = a at ht1 a1
  generalize t2 % N = c at ht2 a2
  by_cases hac : a < c
  · have h := crS_pos h1 p a (c - a) (by
      rw [show a + (c - a) = c by omega]; unfold side; rw [if_pos ht1, if_neg (by omega)]; omega)
    have hs := crS_add G p a (c - a) (N - (c - a))
    rw [show c - a + (N - (c - a)) = N by omega, crS_shift hP] at hs
    omega
  · have h := crS_pos h1 p c (a - c) (by
      rw [show c + (a - c) = a by omega]; unfold side; rw [if_neg (by omega), if_pos ht1]; omega)
    have hs := crS_add G p c (a - c) (N - (a - c))
    rw [show a - c + (N - (a - c)) = N by omega, crS_shift hP] at hs
    omega

/-! ## 3. Summing over the mid-planes -/

theorem sumI_le {f g : Nat → Int} : ∀ K, (∀ i, i < K → f i ≤ g i) → sumI f K ≤ sumI g K
  | 0, _ => Int.le_refl _
  | K + 1, h => by
    have := sumI_le K (fun i hi => h i (by omega))
    have := h K (by omega)
    simp only [sumI]; omega

theorem sumI_add (f g : Nat → Int) : ∀ K, sumI (fun i => f i + g i) K = sumI f K + sumI g K
  | 0 => by simp [sumI]
  | K + 1 => by simp only [sumI]; rw [sumI_add f g K]; omega

theorem sumI_zero : ∀ K, sumI (fun _ => (0 : Int)) K = 0
  | 0 => rfl
  | K + 1 => by simp only [sumI]; rw [sumI_zero K]; rfl

/-- one step crosses at most one of the mid-planes lo, ..., lo + K - 1, and none if it stays -/
theorem sum_ecr (G : Nat → Int) (lo : Int) (t : Nat) : ∀ K, sumI (fun i => (ecr G (lo + (i : Int)) t : Int)) K =
    if G t ≠ G (t + 1) ∧ lo ≤ min (G t) (G (t + 1)) ∧ min (G t) (G (t + 1)) < lo + K then 1 else 0
  | 0 => by simp only [sumI]; split <;> omega
  | K + 1 => by
    simp only [sumI]
    rw [sum_ecr G lo t K]
    unfold ecr
    push_cast
    split <;> split <;> split <;> omega

theorem sum_crS_le (G : Nat → Int) (lo : Int) (K a : Nat) : ∀ n,
    sumI (fun i => (crS G (lo + (i : Int)) a n : Int)) K ≤ tv G a n
  | 0 => by
    have : sumI (fun i => (crS G (lo + (i : Int)) a 0 : Int)) K = sumI (fun _ => (0 : Int)) K := rfl
    rw [this, sumI_zero]; exact Int.le_refl 0
  | n + 1 => by
    have ih := sum_crS_le G lo K a n
    have e : sumI (fun i => (crS G (lo + (i : Int)) a (n + 1) : Int)) K =
        sumI (fun i => (crS G (lo + (i : Int)) a n : Int) + (ecr G (lo + (i : Int)) (a + n) : Int)) K := by
      congr 1
    rw [e, sumI_add, sum_ecr, tv]
    split <;> omega

/-! ## 4. Lists of levels -/

theorem map_range_succ (f : Nat → Int) (n : Nat) :
    (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun i => f (i + 1)) := by
  rw [List.range_succ_eq_map]; simp [Function.comp_def]

/-- the consecutive pairs of the levels G b, ..., G (b + m) cross the mid-plane crS G p b m times -/
theorem crossL_range (G : Nat → Int) (p : Int) : ∀ m b,
    crossL ((List.range (m + 1)).map fun i => G (b + i)) p = crS G p b m
  | 0, b => rfl
  | m + 1, b => by
    have e1 : ((List.range (m + 1 + 1)).map fun i => G (b + i)) =
        G b :: ((List.range (m + 1)).map fun i => G (b + 1 + i)) := by
      rw [map_range_succ]; congr 1; apply List.map_congr_left; intro i _; congr 1; omega
    have e2 : ((List.range (m + 1)).map fun i => G (b + 1 + i)) =
        G (b + 1) :: ((List.range m).map fun i => G (b + 1 + (i + 1))) := by
      rw [map_range_succ]
    have e3 : crS G p b (m + 1) = ecr G p b + crS G p (b + 1) m := by
      rw [show m + 1 = 1 + m by omega, crS_one_add]
    rw [e1, e3, ← crossL_range G p m (b + 1), e2]
    rfl

theorem lmin_mem : ∀ (l : List Int), l ≠ [] → lmin l ∈ l
  | [], h => absurd rfl h
  | [a], _ => by simp [lmin]
  | a :: b :: l, _ => by
    have ih := lmin_mem (b :: l) (by simp)
    show min a (lmin (b :: l)) ∈ a :: b :: l
    rcases Int.le_total a (lmin (b :: l)) with h | h
    · rw [Int.min_eq_left h]; simp
    · rw [Int.min_eq_right h]; exact List.mem_cons_of_mem _ ih

theorem lmax_mem : ∀ (l : List Int), l ≠ [] → lmax l ∈ l
  | [], h => absurd rfl h
  | [a], _ => by simp [lmax]
  | a :: b :: l, _ => by
    have ih := lmax_mem (b :: l) (by simp)
    show max a (lmax (b :: l)) ∈ a :: b :: l
    rcases Int.le_total a (lmax (b :: l)) with h | h
    · rw [Int.max_eq_right h]; exact List.mem_cons_of_mem _ ih
    · rw [Int.max_eq_left h]; simp

/-! ## 5. The levels of a closed polygon -/

theorem isCoord_crd {A : Nat} (hA : A < 3) : IsCoord' (crd A) A := by
  match A, hA with
  | 0, _ =>
    have e : crd 0 = fun v => v.x := by funext v; simp [crd]
    rw [e]; exact isCoord_x
  | 1, _ =>
    have e : crd 1 = fun v => v.y := by funext v; simp [crd]
    rw [e]; exact isCoord_y'
  | 2, _ =>
    have e : crd 2 = fun v => v.z := by funext v; simp [crd]
    rw [e]; exact isCoord_z'

/-- the level on axis A of the vertex v_{t mod N} -/
def Gw (w : List Nat) (A : Nat) (t : Nat) : Int := crd A (vtx w (t % w.length))

theorem tv_congr {G G' : Nat → Int} (a : Nat) : ∀ n, (∀ t, a ≤ t → t ≤ a + n → G t = G' t) →
    tv G a n = tv G' a n
  | 0, _ => rfl
  | n + 1, h => by
    rw [tv, tv, tv_congr a n (fun t h1 h2 => h t h1 (by omega)), h (a + n) (by omega) (by omega),
      h (a + n + 1) (by omega) (by omega)]

theorem filter_crS (g : Nat → Int) (p : Int) : ∀ n,
    ((List.range n).filter fun t => decide (min (g t) (g (t + 1)) = p ∧ g t ≠ g (t + 1))).length =
      crS g p 0 n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, filter_crS g p n, crS, Nat.zero_add]
    unfold ecr
    by_cases h : min (g n) (g (n + 1)) = p ∧ g n ≠ g (n + 1)
    · rw [if_pos h]; simp only [List.filter_cons, List.filter_nil, decide_eq_true h, ↓reduceIte,
        List.length_cons, List.length_nil]
    · rw [if_neg h]; simp only [List.filter_cons, List.filter_nil, decide_eq_false h,
        Bool.false_eq_true, ↓reduceIte, List.length_nil]

section
variable {w : List Nat} (hp : IsPolygon w) {A : Nat}
include hp

omit hp in
theorem Gw_per : Per (Gw w A) w.length := by
  intro t; unfold Gw; rw [Nat.add_mod_right]

theorem Gw_eq {t : Nat} (ht : t ≤ w.length) : Gw w A t = crd A (vtx w t) := by
  unfold Gw
  by_cases h : t < w.length
  · rw [Nat.mod_eq_of_lt h]
  · rw [show t = w.length by omega, Nat.mod_self, vtx_zero, hp.2.2.1]

theorem Gw_step (hA : A < 3) : Step1 (Gw w A) := by
  have hn : 0 < w.length := by have := hp.1; omega
  intro t
  have e1 : Gw w A t = Gw w A (t % w.length) := per_mod Gw_per t
  have e2 : Gw w A (t + 1) = Gw w A (t % w.length + 1) := by
    rw [per_mod Gw_per (t + 1), per_mod Gw_per (t % w.length + 1), Nat.add_mod t 1,
      Nat.add_mod (t % w.length) 1, Nat.mod_mod]
  have hj := Nat.mod_lt t hn
  generalize t % w.length = j at e1 e2 hj
  rw [e1, e2, Gw_eq hp (by omega), Gw_eq hp (by omega), vtx_succ hj, (isCoord_crd hA).add]
  have hu := (isCoord_crd hA).unit _ (dir_lt hp.2.1 j)
  have : (crd A (unit (dir w j))).natAbs ≤ 1 := by split at hu <;> omega
  omega

theorem crossCount_eq (p : Int) : crossCount w A p = crS (Gw w A) p 0 w.length := by
  unfold crossCount
  rw [filter_crS (fun t => crd A (vtx w t))]
  exact crS_congr p 0 w.length (fun t _ h2 => (Gw_eq hp (by omega)).symm)

/-- the plane debt of the placed chain is at most the gap's letters on the axis -/
theorem planeDebtC_le (hpl : PlaneOK w) (hA : A < 3) (H T : Nat) (hH : H + T < w.length) :
    planeDebtC ((List.range (H + T + 1)).map fun m => Gw w A (w.length - T + m)) ≤
      (countAxis A (gapL w H T) : Int) := by
  have hn : 0 < w.length := by omega
  have h1 := Gw_step hp hA
  have hP := Gw_per (w := w) (A := A)
  generalize hcs : ((List.range (H + T + 1)).map fun m => Gw w A (w.length - T + m)) = cs
  have hne : cs ≠ [] := by rw [← hcs]; simp
  have hlo := lmin_mem cs hne
  have hhi := lmax_mem cs hne
  unfold planeDebtC
  generalize lmin cs = lo at hlo
  generalize lmax cs = hi at hhi
  rw [← hcs] at hlo hhi
  obtain ⟨m1, -, hm1⟩ := List.mem_map.1 hlo
  obtain ⟨m2, -, hm2⟩ := List.mem_map.1 hhi
  have hgap := sum_crS_le (Gw w A) lo (hi - lo).toNat H (w.length - T - H)
  rw [tv_congr H (w.length - T - H) (fun t _ h2 => Gw_eq hp (by omega)),
    tv_count hp.2.1 (isCoord_crd hA) H (w.length - T - H) (by omega)] at hgap
  refine Int.le_trans (sumI_le _ (fun i hi' => ?_)) hgap
  dsimp only
  have hi2 : (i : Int) < hi - lo := Int.lt_toNat.1 hi'
  generalize hpp : lo + (i : Int) = p
  -- the placed chain, the gap and the total
  have hpl' : crossL cs p = crS (Gw w A) p (w.length - T) (H + T) := by
    rw [← hcs]; exact crossL_range (Gw w A) p (H + T) (w.length - T)
  have hsplit := crS_add (Gw w A) p H (w.length - T - H) (H + T)
  rw [show w.length - T - H + (H + T) = w.length by omega, crS_shift hP,
    show H + (w.length - T - H) = w.length - T by omega] at hsplit
  have hev := total_even h1 hP p
  have hpos := total_pos h1 hP hn p (t1 := w.length - T + m1) (t2 := w.length - T + m2)
    (by rw [hm1]; omega) (by rw [hm2]; omega)
  have h4 : lo < p ∧ p + 1 < hi → 4 ≤ crS (Gw w A) p 0 w.length := by
    intro ⟨ha, hb⟩
    rw [← crossCount_eq hp]
    exact hpl A hA p ⟨(w.length - T + m1) % w.length, Nat.mod_lt _ hn, by
        show Gw w A (w.length - T + m1) < p; rw [hm1]; exact ha⟩
      ⟨(w.length - T + m2) % w.length, Nat.mod_lt _ hn, by
        show p + 1 < Gw w A (w.length - T + m2); rw [hm2]; exact hb⟩
  rw [hpl']
  unfold owe
  split <;> split <;> omega

end

/-! ## 6. The test at w's node -/

section
variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
include hS hN

theorem planeDebt_le (hpl : PlaneOK w) {A : Nat} (hA : A < 3) {co : Nat → Int}
    (hco : ∀ v, InB v → co (pk v) = crd A v) {H T : Nat} (hH : H + T < w.length) :
    planeDebt co ((List.range (H + T + 1)).map fun m => Pv w ((w.length - T + m) % w.length)) ≤
      (countAxis A (gapL w H T) : Int) := by
  unfold planeDebt
  rw [List.map_map]
  have e : (co ∘ fun m => Pv w ((w.length - T + m) % w.length)) = fun m => Gw w A (w.length - T + m) := by
    funext m
    exact hco _ (vtx_inB hS hN (Nat.le_of_lt (Nat.mod_lt _ (by omega))))
  rw [e]
  exact planeDebtC_le hS.1 hpl hA H T hH

/-- `aotOkP` holds at w's node when the debts are at most the gap's letters on each axis -/
theorem aotOkP_gap {H T : Nat} (hH : H + T < w.length) (pl : List Ob)
    (hpl : ∀ ob ∈ pl, ∃ x ∈ ob, Gap w H T x) {dx dy dz : Int}
    (hx : dx ≤ (countAxis 0 (gapL w H T) : Int)) (hy : dy ≤ (countAxis 1 (gapL w H T) : Int))
    (hz : dz ≤ (countAxis 2 (gapL w H T) : Int)) :
    aotOkP w.length (cntOf (placed w H T)) (Pv w H) (Pv w (w.length - T)) pl dx dy dz = true := by
  have nx := axNeed_gap hS hN isCoord_x (co := cx) (fun v hv => cx_pk hv) hH pl hpl
  have ny := axNeed_gap hS hN isCoord_y' (co := cy) (fun v hv => cy_pk hv) hH pl hpl
  have nz := axNeed_gap hS hN isCoord_z' (co := cz) (fun v hv => cz_pk hv) hH pl hpl
  have s0 := countAxis_split w (Nat.le_of_lt hH) 0
  have s1 := countAxis_split w (Nat.le_of_lt hH) 1
  have s2 := countAxis_split w (Nat.le_of_lt hH) 2
  have e0 := count_even hS.1 isCoord_x
  have e1 := count_even hS.1 isCoord_y'
  have e2 := count_even hS.1 isCoord_z'
  have hsum := countAxis_sum w hS.1.2.1
  have hord := hS.2.2.2.1
  have L0 := evenUp_le (n := (countAxis 0 (placed w H T) : Int) +
      max (axNeed cx (Pv w H) (Pv w (w.length - T)) pl) dx) (F := (countAxis 0 w : Int)) (by omega) (by omega)
  have L1 := evenUp_le (n := (countAxis 1 (placed w H T) : Int) +
      max (axNeed cy (Pv w H) (Pv w (w.length - T)) pl) dy) (F := (countAxis 1 w : Int)) (by omega) (by omega)
  have L2 := evenUp_le (n := (countAxis 2 (placed w H T) : Int) +
      max (axNeed cz (Pv w H) (Pv w (w.length - T)) pl) dz) (F := (countAxis 2 w : Int)) (by omega) (by omega)
  unfold aotOkP cntOf
  simp only [decide_eq_true_eq]
  omega

/-- the travel test of a step passes at w's node (with the plane debts when `pln`, under `PlaneOK`) -/
theorem aotStep_gap (pln : Bool) (hpo : pln = true → PlaneOK w) {H T : Nat} (hH : H + T < w.length)
    (pl : List Ob) (hpl : ∀ ob ∈ pl, ∃ x ∈ ob, Gap w H T x) :
    aotStep pln w.length (cntOf (placed w H T)) (Pv w H) (Pv w (w.length - T)) pl
      ((List.range (H + T + 1)).map fun m => Pv w ((w.length - T + m) % w.length)) = true := by
  unfold aotStep
  cases pln with
  | false => exact aotOk_gap hS hN hH pl hpl
  | true =>
    have hP := hpo rfl
    exact aotOkP_gap hS hN hH pl hpl
      (planeDebt_le hS hN hP (A := 0) (by omega) (fun v hv => by rw [cx_pk hv]; simp [crd]) hH)
      (planeDebt_le hS hN hP (A := 1) (by omega) (fun v hv => by rw [cy_pk hv]; simp [crd]) hH)
      (planeDebt_le hS hN hP (A := 2) (by omega) (fun v hv => by rw [cz_pk hv]; simp [crd]) hH)

end

end L42.SP
