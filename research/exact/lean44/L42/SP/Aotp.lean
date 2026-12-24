/-
  L42.SP.Aotp — soundness of the per-plane travel test `aotpOk` (U2 `-aotp`, lemma P1 of
  research/exact/dmon2/DMON2.md).

  Setting as in L42.SP.Aot and L42.SP.Plane: w has `Survive`, N = w.length <= maxN, the node has H head and
  T tail letters, and the gap walk of w runs from v_H to v_M, M = N - T.  Fix an axis A and write G t for
  the level of v_t on A (`Gw w A t`).

  Let cs be the levels of the placed chain v_M, ..., v_N = v_0, ..., v_H (in this order).  Let l and h be
  the levels `sglRange` computes: the least and the greatest level among the two ends of the gap and the
  single-site obligations.  Both are attained by G on [H, M] (`sglRange_ok`).  Let mn = min (lmin cs) l and
  mx = max (lmax cs) h: both are levels of vertices of the polygon.

  For a mid-plane p + 1/2 with mn <= p < mx let f_p be the number of edges of the gap that cross it.
  1. `owedP_le`: f_p >= owedP.  The polygon has a vertex at level mn <= p and one at level mx > p, so it
     crosses the plane an even number of times (`total_even`), at least twice (`total_pos`), and at least
     four times when `n4`, mn < p and p + 1 < mx, by `PlaneOK` (Lemma 3).  The placed chain crosses it
     `crossL cs p` times (`crossL_range`) and the rest of the crossings are the gap's.
  2. `routeCr_le`: if G visits x at time tx and y at time ty, H <= tx <= ty <= M, then
     f_p >= swc(G H, x) + swc(x, y) + swc(y, G M): the three stretches [H, tx], [tx, ty], [ty, M] of the
     gap are disjoint, and a stretch whose end levels lie on different sides of the plane crosses it
     (`crS_pos`).
  3. `routeTot_le`: with (x, y) = (l, h) if the gap visits l before h, and (h, l) otherwise,
     the sum over the planes mn, ..., mx - 1 of max (owedP, routeCr) is at most the sum of the f_p, which is
     at most the gap's letters on the axis (`sum_crS_le`).  The minimum of the two sums in `routeNeedC` is
     at most the one of the true order.
  4. `aotpOk_gap`: the final count on an axis is even and at least the placed count plus
     max (axNeed, routeNeed), exactly as in `aotOk_gap`.
-/
import L42.SP.Plane

namespace L42.SP
open Lean42.Spec L42

/-! ## 1. One leg of the route -/

theorem swc_eq_side (p a b : Int) : swc p a b = if side p a = side p b then 0 else 1 := by
  unfold swc side
  by_cases ha : a ≤ p <;> by_cases hb : b ≤ p <;> simp [ha, hb]

/-- a stretch of G whose end levels lie on different sides of the plane crosses it -/
theorem swc_le_crS {G : Nat → Int} (h1 : Step1 G) (p : Int) (a n : Nat) :
    swc p (G a) (G (a + n)) ≤ (crS G p a n : Int) := by
  by_cases h : side p (G a) = side p (G (a + n))
  · rw [swc_eq_side, if_pos h]; omega
  · rw [swc_eq_side, if_neg h]
    have := crS_pos h1 p a n h
    omega

/-- the three legs H -> tx -> ty -> M of the gap are disjoint stretches -/
theorem routeCr_le {G : Nat → Int} (h1 : Step1 G) (p : Int) {H tx ty M : Nat}
    (hx : H ≤ tx) (hxy : tx ≤ ty) (hy : ty ≤ M) :
    routeCr p (G H) (G tx) (G ty) (G M) ≤ (crS G p H (M - H) : Int) := by
  have e1 : crS G p H (M - H) = crS G p H (tx - H) + crS G p tx (ty - tx) + crS G p ty (M - ty) := by
    have a1 := crS_add G p H (tx - H) ((M - H) - (tx - H))
    have a2 := crS_add G p tx (ty - tx) (M - ty)
    rw [show tx - H + ((M - H) - (tx - H)) = M - H by omega, show H + (tx - H) = tx by omega] at a1
    rw [show ty - tx + (M - ty) = M - tx by omega, show tx + (ty - tx) = ty by omega] at a2
    rw [a1, show (M - H) - (tx - H) = M - tx by omega, a2]
    omega
  have l1 := swc_le_crS h1 p H (tx - H)
  have l2 := swc_le_crS h1 p tx (ty - tx)
  have l3 := swc_le_crS h1 p ty (M - ty)
  rw [show H + (tx - H) = tx by omega] at l1
  rw [show tx + (ty - tx) = ty by omega] at l2
  rw [show ty + (M - ty) = M by omega] at l3
  unfold routeCr
  rw [e1]
  push_cast
  omega

/-! ## 2. The debt of one plane -/

section
variable {w : List Nat} (hp : IsPolygon w) {A : Nat}
include hp

/-- the gap crosses the plane at least `owedP` times, if the polygon has vertices at levels mn <= p
    and mx > p -/
theorem owedP_le (n4 : Bool) (hpl : n4 = true → PlaneOK w) (hA : A < 3) (H T : Nat) (hH : H + T < w.length)
    {mn mx p : Int} (ta tb : Nat) (hta : Gw w A ta = mn) (htb : Gw w A tb = mx)
    (hlo : mn ≤ p) (hhi : p < mx) :
    owedP n4 ((List.range (H + T + 1)).map fun m => Gw w A (w.length - T + m)) mn mx p ≤
      (crS (Gw w A) p H (w.length - T - H) : Int) := by
  have hn : 0 < w.length := by omega
  have h1 := Gw_step hp hA
  have hP := Gw_per (w := w) (A := A)
  have hpl' : crossL ((List.range (H + T + 1)).map fun m => Gw w A (w.length - T + m)) p =
      crS (Gw w A) p (w.length - T) (H + T) := crossL_range (Gw w A) p (H + T) (w.length - T)
  have hsplit := crS_add (Gw w A) p H (w.length - T - H) (H + T)
  rw [show w.length - T - H + (H + T) = w.length by omega, crS_shift hP,
    show H + (w.length - T - H) = w.length - T by omega] at hsplit
  have hev := total_even h1 hP p
  have hpos := total_pos h1 hP hn p (t1 := ta) (t2 := tb) (by omega) (by omega)
  have h4 : n4 = true → mn < p → p + 1 < mx → 4 ≤ crS (Gw w A) p 0 w.length := by
    intro hn4 ha hb
    rw [← crossCount_eq hp]
    exact hpl hn4 A hA p ⟨ta % w.length, Nat.mod_lt _ hn, by
        show Gw w A ta < p; rw [hta]; exact ha⟩
      ⟨tb % w.length, Nat.mod_lt _ hn, by
        show p + 1 < Gw w A tb; rw [htb]; exact hb⟩
  have key : ∀ need : Int, need ≤ (crS (Gw w A) p 0 w.length : Int) →
      owe ((crS (Gw w A) p (w.length - T) (H + T) : Nat) : Int) need ≤
        (crS (Gw w A) p H (w.length - T - H) : Int) := by
    intro need hneed
    unfold owe
    split <;> omega
  unfold owedP
  rw [hpl']
  apply key
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have := h4 hc.1.1 hc.1.2 hc.2
    omega
  · omega

end

/-! ## 3. The sum over the planes -/

/-- the one-pass sums are the two sums `routeTot` -/
theorem routeSum_eq (n4 : Bool) (cs : List Int) (mn mx c0 ct l h : Int) : ∀ k,
    routeSum n4 cs mn mx c0 ct l h k =
      (sumI (fun i => max (owedP n4 cs mn mx (mn + (i : Int))) (routeCr (mn + (i : Int)) c0 l h ct)) k,
       sumI (fun i => max (owedP n4 cs mn mx (mn + (i : Int))) (routeCr (mn + (i : Int)) c0 h l ct)) k)
  | 0 => rfl
  | k + 1 => by
    rw [routeSum, routeSum_eq n4 cs mn mx c0 ct l h k]
    rfl

section
variable {w : List Nat} (hp : IsPolygon w) {A : Nat}
include hp

/-- if the gap visits x at time tx and y at time ty >= tx, the sum for the route (x, y) is at most the
    gap's letters on the axis (as total variation) -/
theorem routeTot_le (n4 : Bool) (hpl : n4 = true → PlaneOK w) (hA : A < 3) (H T : Nat)
    (hH : H + T < w.length) {cs : List Int}
    (hcs : cs = (List.range (H + T + 1)).map fun m => Gw w A (w.length - T + m))
    {mn mx : Int} (ta tb : Nat) (hta : Gw w A ta = mn) (htb : Gw w A tb = mx)
    {x y : Int} {tx ty : Nat} (hx : H ≤ tx) (hxy : tx ≤ ty) (hy : ty ≤ w.length - T)
    (hgx : Gw w A tx = x) (hgy : Gw w A ty = y) :
    routeTot n4 cs mn mx (Gw w A H) (Gw w A (w.length - T)) x y ≤ tv (Gw w A) H (w.length - T - H) := by
  subst hcs
  have h1 := Gw_step hp hA
  unfold routeTot
  refine Int.le_trans (sumI_le (g := fun i => (crS (Gw w A) (mn + (i : Int)) H (w.length - T - H) : Int))
    _ (fun i hi => ?_)) (sum_crS_le (Gw w A) mn _ H (w.length - T - H))
  have hi2 : (i : Int) < mx - mn := Int.lt_toNat.1 hi
  dsimp only
  apply Int.max_le.2
  refine ⟨?_, ?_⟩
  · exact owedP_le hp n4 hpl hA H T hH ta tb hta htb (by omega) (by omega)
  · have := routeCr_le h1 (mn + (i : Int)) hx hxy hy
    rw [hgx, hgy] at this
    exact this

/-- the per-plane bound is at most the gap's letters on the axis -/
theorem routeNeedC_le (n4 : Bool) (hpl : n4 = true → PlaneOK w) (hA : A < 3) (H T : Nat)
    (hH : H + T < w.length) {l h : Int} {tl th : Nat}
    (hl1 : H ≤ tl) (hl2 : tl ≤ w.length - T) (hgl : Gw w A tl = l)
    (hh1 : H ≤ th) (hh2 : th ≤ w.length - T) (hgh : Gw w A th = h) :
    routeNeedC n4 ((List.range (H + T + 1)).map fun m => Gw w A (w.length - T + m))
      (Gw w A H) (Gw w A (w.length - T)) l h ≤ (countAxis A (gapL w H T) : Int) := by
  obtain ⟨cs, hcs⟩ : ∃ cs : List Int,
      cs = (List.range (H + T + 1)).map fun m => Gw w A (w.length - T + m) := ⟨_, rfl⟩
  rw [← hcs]
  have hne : cs ≠ [] := by rw [hcs]; simp
  have hat : ∀ x ∈ cs, ∃ m, Gw w A (w.length - T + m) = x := by
    intro x hx
    rw [hcs] at hx
    obtain ⟨m, -, hm⟩ := List.mem_map.1 hx
    exact ⟨m, hm⟩
  obtain ⟨m1, hm1⟩ := hat _ (lmin_mem cs hne)
  obtain ⟨m2, hm2⟩ := hat _ (lmax_mem cs hne)
  -- the levels mn and mx are attained
  have hmn : ∃ ta, Gw w A ta = min (lmin cs) l := by
    rcases Int.le_total (lmin cs) l with h' | h'
    · exact ⟨w.length - T + m1, by rw [Int.min_eq_left h', hm1]⟩
    · exact ⟨tl, by rw [Int.min_eq_right h', hgl]⟩
  have hmx : ∃ tb, Gw w A tb = max (lmax cs) h := by
    rcases Int.le_total (lmax cs) h with h' | h'
    · exact ⟨th, by rw [Int.max_eq_right h', hgh]⟩
    · exact ⟨w.length - T + m2, by rw [Int.max_eq_left h', hm2]⟩
  obtain ⟨ta, hta⟩ := hmn
  obtain ⟨tb, htb⟩ := hmx
  have hgap : tv (Gw w A) H (w.length - T - H) = (countAxis A (gapL w H T) : Int) := by
    rw [tv_congr H (w.length - T - H) (fun t _ h2 => Gw_eq hp (by omega)),
      tv_count hp.2.1 (isCoord_crd hA) H (w.length - T - H) (by omega)]
    rfl
  rw [← hgap]
  unfold routeNeedC
  dsimp only
  rw [routeSum_eq]
  have e1 : routeTot n4 cs (min (lmin cs) l) (max (lmax cs) h) (Gw w A H) (Gw w A (w.length - T)) l h =
      sumI (fun i => max (owedP n4 cs (min (lmin cs) l) (max (lmax cs) h) (min (lmin cs) l + (i : Int)))
        (routeCr (min (lmin cs) l + (i : Int)) (Gw w A H) l h (Gw w A (w.length - T))))
        (max (lmax cs) h - min (lmin cs) l).toNat := rfl
  have e2 : routeTot n4 cs (min (lmin cs) l) (max (lmax cs) h) (Gw w A H) (Gw w A (w.length - T)) h l =
      sumI (fun i => max (owedP n4 cs (min (lmin cs) l) (max (lmax cs) h) (min (lmin cs) l + (i : Int)))
        (routeCr (min (lmin cs) l + (i : Int)) (Gw w A H) h l (Gw w A (w.length - T))))
        (max (lmax cs) h - min (lmin cs) l).toNat := rfl
  rw [← e1, ← e2]
  rcases Nat.le_total tl th with hord | hord
  · exact Int.le_trans (Int.min_le_left _ _)
      (routeTot_le hp n4 hpl hA H T hH hcs ta tb hta htb hl1 hord hh2 hgl hgh)
  · exact Int.le_trans (Int.min_le_right _ _)
      (routeTot_le hp n4 hpl hA H T hH hcs ta tb hta htb hh1 hord hl2 hgh hgl)

end

/-! ## 4. The test at w's node -/

section
variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
include hS hN

theorem routeNeed_gap (n4 : Bool) (hpl : n4 = true → PlaneOK w) {A : Nat} (hA : A < 3) {co : Nat → Int}
    (hco : ∀ v, InB v → co (pk v) = crd A v) {H T : Nat} (hH : H + T < w.length) (pl : List Ob)
    (hpg : ∀ ob ∈ pl, ∃ x ∈ ob, Gap w H T x) :
    routeNeed n4 co (Pv w H) (Pv w (w.length - T)) pl
      ((List.range (H + T + 1)).map fun m => Pv w ((w.length - T + m) % w.length)) ≤
      (countAxis A (gapL w H T) : Int) := by
  have hco' : ∀ m, m ≤ w.length → co (Pv w m) = Gw w A m := by
    intro m hm
    rw [Gw_eq hS.1 hm]
    exact hco _ (vtx_inB hS hN hm)
  have hs : SitesIn (Pv w) H (w.length - T) pl := by
    intro ob hob
    obtain ⟨x, hx, p, hp1, hp2, he⟩ := hpg ob hob
    exact ⟨x, hx, p, by omega, by omega, he⟩
  have e1 : co (Pv w H) = Gw w A H := hco' H (by omega)
  have e2 : co (Pv w (w.length - T)) = Gw w A (w.length - T) := hco' _ (by omega)
  have ha : Att (Gw w A) H (w.length - T) (Gw w A H) := ⟨H, Nat.le_refl _, by omega, rfl⟩
  have hb : Att (Gw w A) H (w.length - T) (Gw w A (w.length - T)) := ⟨w.length - T, by omega, Nat.le_refl _, rfl⟩
  have h0 : RangeOK (Gw w A) H (w.length - T) (min (Gw w A H) (Gw w A (w.length - T)))
      (max (Gw w A H) (Gw w A (w.length - T))) :=
    ⟨ha.min hb, ha.max hb, by omega, by omega, by omega, by omega⟩
  have hr := sglRange_ok (co := co) (P := Pv w) (g := Gw w A) (a := H) (b := w.length - T)
    (fun m _ hm2 => hco' m (by omega)) pl _ _ hs h0
  obtain ⟨⟨tl, hl1, hl2, hgl⟩, ⟨th, hh1, hh2, hgh⟩, -⟩ := hr
  have hcs : (((List.range (H + T + 1)).map fun m => Pv w ((w.length - T + m) % w.length)).map co) =
      (List.range (H + T + 1)).map fun m => Gw w A (w.length - T + m) := by
    rw [List.map_map]
    congr 1
    funext m
    exact hco _ (vtx_inB hS hN (Nat.le_of_lt (Nat.mod_lt _ (by omega))))
  unfold routeNeed
  dsimp only
  rw [hcs, e1, e2]
  exact routeNeedC_le hS.1 n4 hpl hA H T hH hl1 hl2 hgl hh1 hh2 hgh

/-- `aotpOk` holds at w's node (with the plane hypothesis when `n4`) -/
theorem aotpOk_gap (n4 : Bool) (hpo : n4 = true → PlaneOK w) {H T : Nat} (hH : H + T < w.length)
    (pl : List Ob) (hpl : ∀ ob ∈ pl, ∃ x ∈ ob, Gap w H T x) :
    aotpOk n4 w.length (cntOf (placed w H T)) (Pv w H) (Pv w (w.length - T)) pl
      ((List.range (H + T + 1)).map fun m => Pv w ((w.length - T + m) % w.length)) = true := by
  have nx := axNeed_gap hS hN isCoord_x (co := cx) (fun v hv => cx_pk hv) hH pl hpl
  have ny := axNeed_gap hS hN isCoord_y' (co := cy) (fun v hv => cy_pk hv) hH pl hpl
  have nz := axNeed_gap hS hN isCoord_z' (co := cz) (fun v hv => cz_pk hv) hH pl hpl
  have rx := routeNeed_gap hS hN n4 hpo (A := 0) (by omega) (co := cx)
    (fun v hv => by rw [cx_pk hv]; simp [crd]) hH pl hpl
  have ry := routeNeed_gap hS hN n4 hpo (A := 1) (by omega) (co := cy)
    (fun v hv => by rw [cy_pk hv]; simp [crd]) hH pl hpl
  have rz := routeNeed_gap hS hN n4 hpo (A := 2) (by omega) (co := cz)
    (fun v hv => by rw [cz_pk hv]; simp [crd]) hH pl hpl
  have s0 := countAxis_split w (Nat.le_of_lt hH) 0
  have s1 := countAxis_split w (Nat.le_of_lt hH) 1
  have s2 := countAxis_split w (Nat.le_of_lt hH) 2
  have e0 := count_even hS.1 isCoord_x
  have e1 := count_even hS.1 isCoord_y'
  have e2 := count_even hS.1 isCoord_z'
  have hsum := countAxis_sum w hS.1.2.1
  have hord := hS.2.2.2.1
  have L0 := evenUp_le (n := (countAxis 0 (placed w H T) : Int) +
      max (axNeed cx (Pv w H) (Pv w (w.length - T)) pl) (routeNeed n4 cx (Pv w H) (Pv w (w.length - T)) pl
        ((List.range (H + T + 1)).map fun m => Pv w ((w.length - T + m) % w.length))))
    (F := (countAxis 0 w : Int)) (by omega) (by omega)
  have L1 := evenUp_le (n := (countAxis 1 (placed w H T) : Int) +
      max (axNeed cy (Pv w H) (Pv w (w.length - T)) pl) (routeNeed n4 cy (Pv w H) (Pv w (w.length - T)) pl
        ((List.range (H + T + 1)).map fun m => Pv w ((w.length - T + m) % w.length))))
    (F := (countAxis 1 w : Int)) (by omega) (by omega)
  have L2 := evenUp_le (n := (countAxis 2 (placed w H T) : Int) +
      max (axNeed cz (Pv w H) (Pv w (w.length - T)) pl) (routeNeed n4 cz (Pv w H) (Pv w (w.length - T)) pl
        ((List.range (H + T + 1)).map fun m => Pv w ((w.length - T + m) % w.length))))
    (F := (countAxis 2 w : Int)) (by omega) (by omega)
  unfold aotpOk cntOf
  simp only [decide_eq_true_eq]
  omega

/-- the travel test of a step passes at w's node, with or without the per-plane bound -/
theorem aotStepP_gap (ap pln : Bool) (hpo : pln = true → PlaneOK w) {H T : Nat} (hH : H + T < w.length)
    (pl : List Ob) (hpl : ∀ ob ∈ pl, ∃ x ∈ ob, Gap w H T x) :
    aotStepP ap pln w.length (cntOf (placed w H T)) (Pv w H) (Pv w (w.length - T)) pl
      ((List.range (H + T + 1)).map fun m => Pv w ((w.length - T + m) % w.length)) = true := by
  unfold aotStepP
  cases ap with
  | false => exact aotStep_gap hS hN pln hpo hH pl hpl
  | true => exact aotpOk_gap hS hN pln hpo hH pl hpl

end

end L42.SP
