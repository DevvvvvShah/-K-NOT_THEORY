import L42.Search
import U2rs.Proofs.TreeL42

/-! Part 1 of 3 of `U2rs.Proofs.Leaf` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
namespace U2rsLeaf
open L42
open L42.TreeL42

/-- the Rust letter `dirs[i]` at a cyclic index -/
@[inline] def dirAt (w : List Nat) (i : Nat) : Nat := w.getD (i % w.length) 0

theorem rv_rv (d : Nat) : rv (rv d) = d := by
  unfold rv; split <;> split <;> omega

theorem axis_rv (d : Nat) : Lean42.Spec.axis (rv d) = Lean42.Spec.axis d := by
  unfold rv Lean42.Spec.axis; split <;> omega

theorem rv_ne (d : Nat) : rv d ≠ d := by
  unfold rv; split <;> omega

/-- the first index u >= t with p u holds: if p is false on t <= x < u and true at u, the search returns u -/
theorem firstFrom_eq (p : Nat → Bool) (u : Nat) : ∀ (fuel t : Nat), t ≤ u → u - t < fuel →
    (∀ x, t ≤ x → x < u → p x = false) → p u = true → firstFrom p t fuel = u := by
  intro fuel
  induction fuel with
  | zero => intro t _ h; omega
  | succ f ih =>
    intro t htu hf hbefore hu
    unfold firstFrom
    cases hpt : p t with
    | true =>
      simp only [ite_true]
      rcases Nat.lt_or_ge t u with h | h
      · rw [hbefore t (Nat.le_refl t) h] at hpt; exact absurd hpt (by simp)
      · omega
    | false =>
      have htne : t ≠ u := fun e => by
        rw [e] at hpt; rw [hpt] at hu; exact Bool.false_ne_true hu
      simp only [Bool.false_eq_true, ite_false]
      exact ih (t + 1) (by omega) (by omega) (fun x hx1 hx2 => hbefore x (by omega) hx2) hu

theorem firstFrom_ge (p : Nat → Bool) : ∀ (fuel t : Nat), t ≤ firstFrom p t fuel := by
  intro fuel
  induction fuel with
  | zero => intro t; simp [firstFrom]
  | succ f ih =>
    intro t
    unfold firstFrom
    split
    · exact Nat.le_refl t
    · exact Nat.le_trans (Nat.le_succ t) (ih (t + 1))

theorem firstFrom_le (p : Nat → Bool) : ∀ (fuel t : Nat), firstFrom p t fuel ≤ t + fuel := by
  intro fuel
  induction fuel with
  | zero => intro t; simp [firstFrom]
  | succ f ih =>
    intro t
    unfold firstFrom
    split
    · omega
    · have := ih (t + 1); omega

/-- DMON4 and the counts: the same tests on the word as `full_ok` -/
theorem leaf_dmon4 (occ : Array Bool) (w : List Nat) (pos : Array Nat) (hok : leafOk occ w pos = true) :
    w.getD 0 0 < rv (w.getD (w.length - 1) 0) := by
  unfold leafOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨D4, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
  have e0 : 0 % w.length = 0 := Nat.zero_mod _
  have e1 : (w.length - 1) % w.length = w.length - 1 := by
    rcases Nat.eq_zero_or_pos w.length with h | h
    · simp [h]
    · exact Nat.mod_eq_of_lt (by omega)
  simpa [e0, e1] using D4

/-- the counts `z <= y <= x` (DMON5) are the same test as `full_counts` -/
theorem leaf_counts (occ : Array Bool) (w : List Nat) (pos : Array Nat) (hok : leafOk occ w pos = true) :
    Lean42.Spec.countAxis 2 w ≤ Lean42.Spec.countAxis 1 w ∧ Lean42.Spec.countAxis 1 w ≤ Lean42.Spec.countAxis 0 w := by
  unfold leafOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨-, D5a⟩, D5b⟩, -⟩, -⟩, -⟩ := hok
  exact ⟨D5a, D5b⟩

/-- Rust `full_no_back` rejects `dirs[i] = rv dirs[i+2]`. Model: -/
def NoBack (w : List Nat) : Prop :=
  ∀ i < w.length, w.getD i 0 ≠ rv (w.getD ((i + 2) % w.length) 0)

/-- named hypothesis: no reversal of `a` on its own axis two places later (distinct vertices) -/
def NoSameUTurn (w : List Nat) : Prop :=
  ∀ i < w.length, Lean42.Spec.axis (w.getD ((i + 1) % w.length) 0) = Lean42.Spec.axis (w.getD i 0) →
    w.getD i 0 ≠ rv (w.getD ((i + 2) % w.length) 0)

/-- named hypothesis: no cyclic adjacent reversal (distinct vertices) -/
def NoAdj (w : List Nat) : Prop :=
  ∀ i < w.length, w.getD ((i + 1) % w.length) 0 ≠ rv (w.getD i 0)

/-- the axis-of-`a` curtain test at j: if the next letter of j's axis, at distance t, is the inverse of w_j, then an
    occupied site lies next to the stretch (Rust `full_pair`, with the pairs (j, next on the same axis)) -/
def PairOk (occ : Array Bool) (w : List Nat) (pos : Array Nat) (j : Nat) : Prop :=
  let x := j
  let a := w.getD (x % w.length) 0
  let t := firstFrom (fun t => Lean42.Spec.axis (w.getD ((x + t) % w.length) 0) == Lean42.Spec.axis a) 1 (w.length - 1)
  w.getD ((x + t) % w.length) 0 = rv a →
    ∃ u, 2 ≤ u ∧ u ≤ t - 1 ∧ occAt occ (back (pos.getD ((x + u) % w.length) 0) a) = true

theorem no_back_of_leafOk (occ : Array Bool) (w : List Nat) (pos : Array Nat)
    (hok : leafOk occ w pos = true) (hS : NoSameUTurn w) : NoBack w := by
  intro i hi h
  have hn : 3 ≤ w.length := by
    rcases Nat.lt_or_ge w.length 3 with hlt | hge
    · exfalso
      have h2 : (i + 2) % w.length = i := by
        rcases (show w.length = 1 ∨ w.length = 2 by omega) with e | e <;> rw [e] <;> omega
      rw [h2] at h
      exact rv_ne _ h.symm
    · exact hge
  by_cases hax : Lean42.Spec.axis (w.getD ((i + 1) % w.length) 0) = Lean42.Spec.axis (w.getD i 0)
  · exact hS i hi hax h
  · exfalso
    unfold leafOk at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, D6⟩, -⟩ := hok
    have D6i := D6 i hi
    have hax2 : Lean42.Spec.axis (w.getD ((i + 2) % w.length) 0) = Lean42.Spec.axis (w.getD i 0) := by
      rw [h, axis_rv]
    have hF : firstFrom (fun t => Lean42.Spec.axis (w.getD ((i + t) % w.length) 0) ==
        Lean42.Spec.axis (w.getD (i % w.length) 0)) 1 (w.length - 1) = 2 := by
      apply firstFrom_eq _ 2 (w.length - 1) 1 (by omega) (by omega)
      · intro x hx1 hx2
        have hx : x = 1 := by omega
        subst hx
        simp only [Nat.mod_eq_of_lt hi]
        simpa using hax
      · simp only [Nat.mod_eq_of_lt hi]
        simpa using hax2
    have h' : w.getD ((i + 2) % w.length) 0 = rv (w.getD i 0) := by
      rw [h, rv_rv]
    have hc : (w.getD ((i + 2) % w.length) 0 == rv (w.getD i 0)) = true := by
      rw [h']; exact beq_self_eq_true _
    rw [hF, Nat.mod_eq_of_lt hi, hc] at D6i
    simp [hn] at D6i

/-- the curtain pair at j (`PairOk`) follows from `leafOk` and `NoAdj`: a next letter on the same axis that is the
    inverse of w_j at distance 1 is excluded by `NoAdj`; at distance t >= 2 DMON6 (`leafOk`) asks for an occupied
    site in `[2, t-1]` -/
theorem pair_of_leafOk (occ : Array Bool) (w : List Nat) (pos : Array Nat)
    (hok : leafOk occ w pos = true) (hA : NoAdj w) (j : Nat) (hj : j < w.length) :
    PairOk occ w pos j := by
  dsimp only [PairOk]
  intro hcond
  have hok' := hok
  unfold leafOk at hok'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok'
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, D6⟩, -⟩ := hok'
  have D6j := D6 j hj
  have hge : 1 ≤ firstFrom (fun t => Lean42.Spec.axis (w.getD ((j + t) % w.length) 0) ==
      Lean42.Spec.axis (w.getD (j % w.length) 0)) 1 (w.length - 1) := firstFrom_ge _ _ _
  have hle : firstFrom (fun t => Lean42.Spec.axis (w.getD ((j + t) % w.length) 0) ==
      Lean42.Spec.axis (w.getD (j % w.length) 0)) 1 (w.length - 1) ≤ w.length := by
    have := firstFrom_le (fun t => Lean42.Spec.axis (w.getD ((j + t) % w.length) 0) ==
      Lean42.Spec.axis (w.getD (j % w.length) 0)) (w.length - 1) 1
    omega
  generalize firstFrom (fun t => Lean42.Spec.axis (w.getD ((j + t) % w.length) 0) ==
      Lean42.Spec.axis (w.getD (j % w.length) 0)) 1 (w.length - 1) = t at hcond D6j hge hle ⊢
  rcases (show t = 1 ∨ 2 ≤ t by omega) with h1 | h2
  · exfalso
    rw [h1, Nat.mod_eq_of_lt hj] at hcond
    exact hA j hj hcond
  · have hne : t ≠ w.length := by
      intro e
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at hcond
      exact rv_ne _ hcond.symm
    have hb : (w.getD ((j + t) % w.length) 0 == rv (w.getD (j % w.length) 0)) = true := by
      simpa using hcond
    rw [if_pos ⟨⟨hb, by omega⟩, by omega⟩] at D6j
    obtain ⟨j', hj'mem, hF'⟩ := List.any_eq_true.mp D6j
    refine ⟨j' + 2, by omega, ?_, ?_⟩
    · have := List.mem_range.mp hj'mem
      omega
    · rw [← Nat.add_assoc]
      simpa using hF'

/-- The list-level part of Rust `full_ok` that `leafOk` implies: DMON4, the counts, `NoBack` (full_no_back) and the
    curtain pairs (full_pair), under the named hypotheses `NoSameUTurn` and `NoAdj`. Not included: `full_psi` (DMON7)
    and the generated Aeneas function. -/
theorem full_ok_model_of_leafOk (occ : Array Bool) (w : List Nat) (pos : Array Nat)
    (hok : leafOk occ w pos = true) (hS : NoSameUTurn w) (hA : NoAdj w) :
    w.getD 0 0 < rv (w.getD (w.length - 1) 0) ∧
    (Lean42.Spec.countAxis 2 w ≤ Lean42.Spec.countAxis 1 w ∧ Lean42.Spec.countAxis 1 w ≤ Lean42.Spec.countAxis 0 w) ∧
    NoBack w ∧
    ∀ j, j < w.length → PairOk occ w pos j :=
  ⟨leaf_dmon4 occ w pos hok, leaf_counts occ w pos hok,
    no_back_of_leafOk occ w pos hok hS, fun j hj => pair_of_leafOk occ w pos hok hA j hj⟩

/-! ## Distinct vertices of a closed walk give `NoAdj` and `NoSameUTurn`

`ChainT P W` (forward chain): consecutive positions `p, q` are joined by the letter `e` when `mv p e = q`.
A leaf gives a closed walk `walkClosed P W`: the vertices `P` are distinct and at least 1 (occupancy), and each
letter moves from its vertex to the next one, cyclically. -/

def ChainT : List Nat → List Nat → Prop
  | p :: q :: ps, e :: es => mv p e = q ∧ ChainT (q :: ps) es
  | [_], [] => True
  | _, _ => False

theorem chainT_snoc (M : List Nat) : ∀ (L : List Nat) (e x : Nat), ChainT L M → L.length = M.length + 1 →
    (∀ q, L.getLast? = some q → mv q e = x) → ChainT (L ++ [x]) (M ++ [e]) := by
  induction M with
  | nil =>
    intro L e x _ hl hlast
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hl)
    exact ⟨hlast p rfl, trivial⟩
  | cons e0 M' ih =>
    intro L e x h hl hlast
    match L, hl with
    | p :: q :: ps, hl =>
      obtain ⟨h1, h2⟩ : mv p e0 = q ∧ ChainT (q :: ps) M' := h
      have hl2 : (q :: ps).length = M'.length + 1 := by simp only [List.length_cons] at hl ⊢; omega
      have hlast2 : ∀ r, (q :: ps).getLast? = some r → mv r e = x := by
        intro r hr
        apply hlast r
        rw [TreeL42.cons_getLast p (q :: ps) (by simp)]
        exact hr
      have ih' := ih (q :: ps) e x h2 hl2 hlast2
      simp only [List.cons_append] at ih'
      show mv p e0 = q ∧ ChainT (q :: (ps ++ [x])) (M' ++ [e])
      exact ⟨h1, ih'⟩

/-- a chain across a junction letter `e` (from the last position of `A` to the head of `B`) -/
theorem chainT_glue (C : List Nat) : ∀ (A B D : List Nat) (e : Nat), ChainT A C → A.length = C.length + 1 →
    B ≠ [] → (∀ q, A.getLast? = some q → mv q e = B.headD 0) → ChainT B D →
    ChainT (A ++ B) (C ++ e :: D) := by
  induction C with
  | nil =>
    intro A B D e h hl hB hj hBD
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hl)
    obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil hB
    have h1 : mv p e = b := by simpa using hj p rfl
    show mv p e = b ∧ ChainT (b :: B') D
    exact ⟨h1, hBD⟩
  | cons c0 C' ih =>
    intro A B D e h hl hB hj hBD
    match A, hl with
    | p :: q :: ps, hl =>
      obtain ⟨h1, h2⟩ : mv p c0 = q ∧ ChainT (q :: ps) C' := h
      have hl2 : (q :: ps).length = C'.length + 1 := by simp only [List.length_cons] at hl ⊢; omega
      have hj2 : ∀ r, (q :: ps).getLast? = some r → mv r e = B.headD 0 := by
        intro r hr
        apply hj r
        rw [TreeL42.cons_getLast p (q :: ps) (by simp)]
        exact hr
      have ih' := ih (q :: ps) B D e h2 hl2 hB hj2 hBD
      show mv p c0 = q ∧ ChainT ((q :: ps) ++ B) (C' ++ e :: D)
      exact ⟨h1, ih'⟩

theorem getD_mem' (P : List Nat) (i : Nat) (h : i < P.length) : P.getD i 0 ∈ P := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem nodup_getD_inj : ∀ (P : List Nat), P.Nodup → ∀ a b : Nat, a < P.length → b < P.length → a ≠ b →
    P.getD a 0 ≠ P.getD b 0
  | [], _, a, _, ha, _, _ => absurd ha (Nat.not_lt_zero _)
  | x :: P, hP, a, b, ha, hb, hab => by
    obtain ⟨hx, hP'⟩ := List.nodup_cons.mp hP
    cases a with
    | zero =>
      cases b with
      | zero => exact absurd rfl hab
      | succ b =>
        rw [List.getD_cons_zero, List.getD_cons_succ]
        intro e
        exact hx (e ▸ getD_mem' P b (by simp at hb; omega))
    | succ a =>
      cases b with
      | zero =>
        rw [List.getD_cons_zero, List.getD_cons_succ]
        intro e
        exact hx (e.symm ▸ getD_mem' P a (by simp at ha; omega))
      | succ b =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        exact nodup_getD_inj P hP' a b (by simp at ha; omega) (by simp at hb; omega) (by omega)

/-- `(y + t) % L ≠ y` for 1 <= t < L and y < L -/
theorem mod_shift_ne (L y t : Nat) (hy : y < L) (ht : 1 ≤ t) (htL : t < L) : (y + t) % L ≠ y := by
  rcases Nat.lt_or_ge (y + t) L with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

theorem mv_cancel (p d : Nat) (hp : 4096 ≤ p) (hd : d < 6) :
    mv (mv p d) (rv d) = p ∧ mv (mv p (rv d)) d = p := by
  refine ⟨?_, ?_⟩ <;>
    rcases TreeL42.six_cases d hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mv, rv] <;> omega

theorem axis_eq_cases (x y : Nat) (h : Lean42.Spec.axis x = Lean42.Spec.axis y) : x = y ∨ x = rv y := by
  unfold Lean42.Spec.axis at h
  unfold rv
  split <;> omega

/-- a closed walk with distinct vertices (all >= 1) of length >= 3 has no cyclic adjacent reversal and no
    same-axis U-turn -/
theorem noAdj_noU (P W : List Nat) (hl : P.length = W.length) (hP : P.Nodup) (hpos : ∀ x ∈ P, 4096 ≤ x)
    (hW6 : ∀ x ∈ W, x < 6) (hL3 : 3 ≤ W.length)
    (hwalk : ∀ k < W.length, mv (P.getD k 0) (W.getD k 0) = P.getD ((k + 1) % W.length) 0) :
    NoAdj W ∧ NoSameUTurn W := by
  have hW6' : ∀ k < W.length, W.getD k 0 < 6 := fun k hk => by
    apply hW6
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk
  have hPk : ∀ k < W.length, 4096 ≤ P.getD k 0 := fun k hk =>
    hpos _ (getD_mem' P k (by omega))
  have hnad : NoAdj W := by
    intro i hi h
    have hj1 : (i + 1) % W.length < W.length := Nat.mod_lt _ (by omega)
    have w1 := hwalk i hi
    have w2 := hwalk ((i + 1) % W.length) hj1
    rw [h] at w2
    rw [← w1, (mv_cancel _ _ (hPk i hi) (hW6' i hi)).1, Nat.mod_add_mod] at w2
    -- w2 : P i = P ((i + 1 + 1) % L)
    have hlt : (i + 1 + 1) % W.length < P.length := by rw [hl]; exact Nat.mod_lt _ (by omega)
    have hne : (i + 1 + 1) % W.length ≠ i := mod_shift_ne W.length i 2 hi (by omega) (by omega)
    exact nodup_getD_inj P hP i _ (by rw [hl]; exact hi) hlt (fun e => hne e.symm) w2
  refine ⟨hnad, ?_⟩
  intro i hi hax h
  rcases axis_eq_cases _ _ hax with ha' | ha'
  · have hj1 : (i + 1) % W.length < W.length := Nat.mod_lt _ (by omega)
    have hj2 : (i + 1 + 1) % W.length < W.length := Nat.mod_lt _ (by omega)
    have hc : W.getD ((i + 1 + 1) % W.length) 0 = rv (W.getD i 0) := by rw [h, rv_rv]
    have w1 := hwalk i hi
    have w2 := hwalk ((i + 1) % W.length) hj1
    rw [ha'] at w2
    rw [Nat.mod_add_mod] at w2
    have w3 := hwalk ((i + 1 + 1) % W.length) hj2
    rw [hc] at w3
    have hpj1 := hPk ((i + 1) % W.length) hj1
    have ha6 := hW6' i hi
    rw [← w2] at w3
    rw [(mv_cancel _ _ hpj1 ha6).1] at w3
    rw [Nat.mod_add_mod] at w3
    have hne : (i + 1 + 1 + 1) % W.length ≠ (i + 1) % W.length := by
      have := mod_shift_ne W.length ((i + 1) % W.length) 2 hj1 (by omega) (by omega)
      rw [Nat.mod_add_mod] at this
      exact this
    have hlt : (i + 1 + 1 + 1) % W.length < P.length := by
      rw [hl]; exact Nat.mod_lt _ (by omega)
    exact nodup_getD_inj P hP _ _ (by rw [hl]; exact hj1) hlt (fun e => hne e.symm) w3
  · exact hnad i hi ha'

/-! ## The occupancy and walk invariant of a state -/

theorem occAt_set (occ : Array Bool) (nx p : Nat) (h : nx < occ.size) :
    occAt (occ.set! nx true) p = true ↔ p = nx ∨ occAt occ p = true := by
  unfold occAt
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  by_cases hp : p = nx
  · subst hp; simp [h]
  · have hne : nx ≠ p := fun e => hp e.symm
    simp [hp, hne, Array.getElem?_setIfInBounds]

theorem occAt_replicate (p : Nat) : occAt (Array.replicate NS false) p = false := by
  unfold occAt
  rw [Array.getD_eq_getD_getElem?]
  rcases Nat.lt_or_ge p NS with h | h
  · simp [Array.getElem?_replicate, h]
  · simp [Array.getElem?_eq_none_iff, h]

theorem headD_eq (tp : List Nat) (hne : tp ≠ []) (a b : Nat) : tp.headD a = tp.headD b := by
  cases tp with
  | nil => exact absurd rfl hne
  | cons x xs => rfl

theorem dropLast_snoc_ORG (tp : List Nat) (h : tp.getLast? = some ORG) : tp.dropLast ++ [ORG] = tp := by
  rcases tp.eq_nil_or_concat with h0 | ⟨L, a, rfl⟩
  · subst h0; simp at h
  · simp at h
    subst h
    simp

theorem reverse_getD_ORG (hp : List Nat) (h : hp.getLast? = some ORG) : hp.reverse.getD 0 0 = ORG := by
  rcases hp.eq_nil_or_concat with h0 | ⟨L, a, rfl⟩
  · subst h0; simp at h
  · simp at h
    subst h
    simp

theorem nodup_ins (A X : List Nat) (x : Nat) (h : (A ++ X).Nodup) (hx : x ∉ A ++ X) :
    (A ++ x :: X).Nodup := by
  obtain ⟨hA, hX, hdisj⟩ := List.nodup_append.mp h
  rw [List.nodup_append]
  refine ⟨hA, List.nodup_cons.mpr ⟨fun hm => hx (List.mem_append.mpr (Or.inr hm)), hX⟩, ?_⟩
  intro a ha b hb heq
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact hx (List.mem_append.mpr (Or.inl (heq ▸ ha)))
  · exact hdisj a ha b hb' heq

end U2rsLeaf
