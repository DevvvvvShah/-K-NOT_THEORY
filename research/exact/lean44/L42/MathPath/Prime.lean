/-
  Lemma 3 for prime knots (`PlaneStmt`), from `SweepStmt`, `GeodesicStmt`, `RunsStmt`.
  The statements follow MATH_LEDGER.md, "Prime.lean".  The proof is complete (no open goals).
-/
import L42.MathPath.Defs

namespace Lean42.MathPath
open Lean42 Lean42.Spec Lean42.LemmaM

/-! ## Polygon geometry: a closed polygon cut by a plane into two arcs -/

/-- the midpoint of two points -/
def mid (x y : Pt) : Pt := (1 / 2 : ℚ) • (x + y)

/-- vertex number a + t of a word, as a point of `Pt` -/
def cvP (w : List ℕ) (a t : ℕ) : Pt := toPt (cv w a t)

/-- the crossing point on the edge from vertex a - 1 to vertex a -/
def XP (w : List ℕ) (a : ℕ) : Pt := mid (cvP w a (w.length - 1)) (cvP w a 0)

/-- the crossing point on the edge from vertex a + m to vertex a + m + 1 -/
def YP (w : List ℕ) (a m : ℕ) : Pt := mid (cvP w a m) (cvP w a (m + 1))

/-- the upper arc: vertices a, ..., a + m -/
def upP (w : List ℕ) (a m : ℕ) : List Pt := (List.range (m + 1)).map (cvP w a)

/-- the lower arc: vertices a + m + 1, ..., a + n - 1 -/
def loP (w : List ℕ) (a m : ℕ) : List Pt :=
  (List.range (w.length - m - 1)).map (fun t => cvP w a (m + 1 + t))

/-! ### Edges of an arc and of the closed polygon -/

theorem chain_split_gen (l r : List Pt) (Y P Q : Pt) :
    chain (P :: (l ++ Y :: r) ++ [Q]) = chain (P :: (l ++ [Y])) ++ chain (Y :: (r ++ [Q])) := by
  induction l generalizing P with
  | nil => simp [chain]
  | cons a l ih =>
    have h1 := ih a
    simp only [List.cons_append, List.append_assoc, List.singleton_append] at h1
    simp only [List.cons_append, List.append_assoc, List.singleton_append, chain, h1]

theorem edges_split (l r : List Pt) (X Y : Pt) :
    edges (X :: (l ++ Y :: r)) = chain (X :: (l ++ [Y])) ++ chain (Y :: (r ++ [X])) := by
  unfold edges
  rw [show (X :: (l ++ Y :: r)).take 1 = [X] from by simp]
  exact chain_split_gen l r Y X X

theorem exists_first_edge (x : Pt) (m : List Pt) (hm : m ≠ []) : ∃ q, (x, q) ∈ chain (x :: m) := by
  obtain ⟨q, m', rfl⟩ := List.exists_cons_of_ne_nil hm
  exact ⟨q, by simp [chain]⟩

theorem exists_last_edge : ∀ (P : List Pt) (y : Pt), P ≠ [] → ∃ p, (p, y) ∈ chain (P ++ [y])
  | [], _, h => absurd rfl h
  | [a], y, _ => ⟨a, by simp [chain]⟩
  | a :: b :: P, y, _ => by
    obtain ⟨p, hp⟩ := exists_last_edge (b :: P) y (by simp)
    exact ⟨p, by simp only [List.cons_append, chain]; exact List.mem_cons_of_mem _ hp⟩

/-- the point `x` (the first point of an arc) is an end of every edge of the arc that contains it -/
theorem endpt_first {x : Pt} {m : List Pt} (hA : ArcSimple (x :: m)) (hm : m ≠ [])
    {e : Pt × Pt} (he : e ∈ chain (x :: m)) (hx : x ∈ seg e.1 e.2) : x = e.1 ∨ x = e.2 := by
  obtain ⟨q, hq⟩ := exists_first_edge x m hm
  by_cases h : (x, q) = e
  · rw [← h]; exact Or.inl rfl
  · exact (hA.2 (x, q) hq e he h x (left_mem_seg _ _) hx).2

/-- the last point of an arc is an end of every edge of the arc that contains it -/
theorem endpt_last {y : Pt} {P : List Pt} (hA : ArcSimple (P ++ [y])) (hP : P ≠ [])
    {e : Pt × Pt} (he : e ∈ chain (P ++ [y])) (hy : y ∈ seg e.1 e.2) : y = e.1 ∨ y = e.2 := by
  obtain ⟨p, hp⟩ := exists_last_edge P y hP
  by_cases h : (p, y) = e
  · rw [← h]; exact Or.inr rfl
  · exact (hA.2 (p, y) hp e he h y (right_mem_seg _ _) hy).2

theorem not_pair_YX {X Y : Pt} {r : List Pt} (hr : r ≠ []) (hYr : Y ∉ r) (hXr : X ∉ r)
    (hXY : X ≠ Y) : (Y, X) ∉ chain (Y :: (r ++ [X])) := by
  obtain ⟨r0, r', rfl⟩ := List.exists_cons_of_ne_nil hr
  intro h
  simp only [List.cons_append, chain, List.mem_cons] at h
  rcases h with h | h
  · have : X = r0 := (Prod.mk.inj h).2
    exact hXr (by simp [this])
  · have hY : Y ∈ r0 :: (r' ++ [X]) := (chain_mem _ h).1
    rcases List.mem_cons.1 hY with h1 | h1
    · exact hYr (by simp [h1])
    · rcases List.mem_append.1 h1 with h2 | h2
      · exact hYr (by simp [h2])
      · exact hXY (List.mem_singleton.1 h2).symm

theorem pairOK_symm {e e' : Pt × Pt} (h : PairOK e e') : PairOK e' e := by
  intro x hx hx'
  obtain ⟨h1, h2⟩ := h x hx' hx
  exact ⟨h2, h1⟩

theorem nodup_split {α : Type*} {P Q : List α} (h : (P ++ Q).Nodup) :
    P.Nodup ∧ Q.Nodup ∧ ∀ a ∈ P, ∀ b ∈ Q, a ≠ b :=
  ⟨(List.nodup_append.1 h).1, (List.nodup_append.1 h).2.1,
    fun a ha b hb hab => (List.nodup_append.1 h).2.2 a ha b hb hab⟩

theorem seg_hz {p q x : Pt} (hx : x ∈ seg p q) :
    ∃ s : ℚ, 0 ≤ s ∧ s ≤ 1 ∧ hz x = (1 - s) * hz p + s * hz q := by
  obtain ⟨s, h0, h1, rfl⟩ := mem_seg.1 hx
  exact ⟨s, h0, h1, by simp [hz]; ring⟩

/-- an edge of the lower arc `Y :: r ++ [X]` meets the level `t` only at its ends, which are `X` or `Y` -/
theorem lower_pt {σ t : ℚ} {X Y : Pt} {r : List Pt}
    (hX : σ * hz X = t) (hY : σ * hz Y = t) (hr : ∀ z ∈ r, σ * hz z < t) (hr0 : r ≠ [])
    (hYr : Y ∉ r) (hXr : X ∉ r) (hXY : X ≠ Y)
    {p q x : Pt} (he : (p, q) ∈ chain (Y :: (r ++ [X]))) (hx : x ∈ seg p q) (ht : t ≤ σ * hz x) :
    (x = p ∨ x = q) ∧ (x = X ∨ x = Y) := by
  have hdl : (Y :: (r ++ [X])).dropLast = Y :: r := by
    have : Y :: (r ++ [X]) = (Y :: r) ++ [X] := by simp
    rw [this, List.dropLast_concat]
  have hp : p ∈ Y :: r := by
    have hm : p ∈ (chain (Y :: (r ++ [X]))).map Prod.fst := List.mem_map_of_mem he
    rw [chain_fst, hdl] at hm; exact hm
  have hq : q ∈ r ++ [X] := by
    have hm : q ∈ (chain (Y :: (r ++ [X]))).map Prod.snd := List.mem_map_of_mem he
    rw [chain_snd] at hm; exact hm
  have gp : σ * hz p ≤ t := by
    rcases List.mem_cons.1 hp with h | h
    · rw [h, hY]
    · exact (hr p h).le
  have gq : σ * hz q ≤ t := by
    rcases List.mem_append.1 hq with h | h
    · exact (hr q h).le
    · rw [List.mem_singleton.1 h, hX]
  have hpY : σ * hz p = t → p = Y := by
    intro h
    rcases List.mem_cons.1 hp with h' | h'
    · exact h'
    · exact absurd h (ne_of_lt (hr p h'))
  have hqX : σ * hz q = t → q = X := by
    intro h
    rcases List.mem_append.1 hq with h' | h'
    · exact absurd h (ne_of_lt (hr q h'))
    · exact List.mem_singleton.1 h'
  obtain ⟨s, hs0, hs1, hxs⟩ := mem_seg.1 hx
  have hzx : σ * hz x = (1 - s) * (σ * hz p) + s * (σ * hz q) := by
    rw [hxs]; simp [hz]; ring
  rcases eq_or_lt_of_le hs0 with h0 | h0
  · -- s = 0: x = p
    have hx' : x = p := by rw [hxs, ← h0]; simp
    have hpt : σ * hz p = t := le_antisymm gp (by rw [← hx']; exact ht)
    exact ⟨Or.inl hx', Or.inr (hx'.trans (hpY hpt))⟩
  · rcases eq_or_lt_of_le hs1 with h1 | h1
    · -- s = 1: x = q
      have hx' : x = q := by rw [hxs, h1]; simp
      have hqt : σ * hz q = t := le_antisymm gq (by rw [← hx']; exact ht)
      exact ⟨Or.inr hx', Or.inl (hx'.trans (hqX hqt))⟩
    · -- 0 < s < 1: both ends at level t, i.e. the edge is (Y, X)
      exfalso
      have P1 : 0 ≤ (1 - s) * (t - σ * hz p) := mul_nonneg (by linarith) (by linarith)
      have P2 : 0 ≤ s * (t - σ * hz q) := mul_nonneg (by linarith) (by linarith)
      have Sum : (1 - s) * (t - σ * hz p) + s * (t - σ * hz q) ≤ 0 := by nlinarith
      have A : (1 - s) * (t - σ * hz p) = 0 := le_antisymm (by linarith) P1
      have B : s * (t - σ * hz q) = 0 := le_antisymm (by linarith) P2
      have hpt : σ * hz p = t := by
        rcases mul_eq_zero.1 A with h | h
        · linarith
        · linarith
      have hqt : σ * hz q = t := by
        rcases mul_eq_zero.1 B with h | h
        · linarith
        · linarith
      have hpe := hpY hpt
      have hqe := hqX hqt
      subst hpe
      subst hqe
      exact not_pair_YX hr0 hYr hXr hXY he

/-- Prime.lean, step 1: a simple closed polygon made of an arc above the level `t` (ends on it) and
    an arc strictly below it.  Points at the level are only the two ends. -/
theorem glue_simple {σ t : ℚ} (hσ : σ = 1 ∨ σ = -1) {X Y : Pt} {l r : List Pt}
    (hX : σ * hz X = t) (hY : σ * hz Y = t)
    (hl : ∀ x ∈ l, t ≤ σ * hz x) (hr : ∀ x ∈ r, σ * hz x < t)
    (hr0 : r ≠ [])
    (hA : ArcSimple (X :: (l ++ [Y]))) (hB : ArcSimple (Y :: (r ++ [X]))) :
    Simple (X :: (l ++ Y :: r)) := by
  have hA' : ArcSimple ((X :: l) ++ [Y]) := hA
  have hAnd := hA.1
  have hBnd := hB.1
  -- nodup information of the two arcs
  obtain ⟨hXY_ne, hXnot⟩ := (List.nodup_cons.1 hAnd)
  obtain ⟨hlnd, hYl_nd, hYl⟩ := nodup_split (P := l) (Q := [Y]) hXnot
  have hYl' : ∀ a ∈ l, a ≠ Y := fun a ha => hYl a ha Y (by simp)
  have hXl : X ∉ l := fun h => hXY_ne (by simp [h])
  have hXY : X ≠ Y := fun h => hXY_ne (by simp [h])
  obtain ⟨hBX, hBnd'⟩ := List.nodup_cons.1 hBnd
  obtain ⟨hrnd, -, hXr'⟩ := nodup_split (P := r) (Q := [X]) hBnd'
  have hYr : Y ∉ r := fun h => hBX (by simp [h])
  have hXr : X ∉ r := fun h => hXr' X h X (by simp) rfl
  have hr_ne_X : ∀ z ∈ r, z ≠ X := fun z hz' h => hXr (h ▸ hz')
  have hYr_ne : ∀ z ∈ r, z ≠ Y := fun z hz' h => hYr (h ▸ hz')
  -- the full polygon
  have hnd : (X :: (l ++ Y :: r)).Nodup := by
    refine List.nodup_cons.2 ⟨?_, ?_⟩
    · intro h
      rcases List.mem_append.1 h with h | h
      · exact hXl h
      · rcases List.mem_cons.1 h with h | h
        · exact hXY h
        · exact hXr h
    · refine List.nodup_append.2 ⟨hlnd, List.nodup_cons.2 ⟨hYr, hrnd⟩, ?_⟩
      intro a ha b hb hab
      rcases List.mem_cons.1 hb with h | h
      · exact hYl' a ha (hab ▸ h)
      · have h1 := hl a ha
        have h2 := hr b h
        rw [hab] at h1
        linarith
  have hE : edges (X :: (l ++ Y :: r)) = chain (X :: (l ++ [Y])) ++ chain (Y :: (r ++ [X])) := by
    unfold edges
    rw [show (X :: (l ++ Y :: r)).take 1 = [X] from by simp]
    exact chain_split_gen l r Y X X
  -- every point of an upper edge is at least t; every point of a lower edge at most t
  have upLev : ∀ e ∈ chain (X :: (l ++ [Y])), ∀ x ∈ seg e.1 e.2, t ≤ σ * hz x := by
    intro e he x hx
    have hm := chain_mem _ he
    have lev : ∀ z ∈ X :: (l ++ [Y]), t ≤ σ * hz z := by
      intro z hz'
      rcases List.mem_cons.1 hz' with h | h
      · rw [h, hX]
      · rcases List.mem_append.1 h with h | h
        · exact hl z h
        · rw [List.mem_singleton.1 h, hY]
    obtain ⟨s, hs0, hs1, hzs⟩ := seg_hz hx
    have k1 := lev e.1 hm.1
    have k2 := lev e.2 hm.2
    have key : σ * hz x = (1 - s) * (σ * hz e.1) + s * (σ * hz e.2) := by rw [hzs]; ring
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 k1), mul_nonneg hs0 (sub_nonneg.2 k2)]
  have cross : ∀ e ∈ chain (X :: (l ++ [Y])), ∀ e' ∈ chain (Y :: (r ++ [X])), PairOK e e' := by
    intro e he e' he' x hx hx'
    have hlow := lower_pt hX hY hr hr0 hYr hXr hXY he' hx' (upLev e he x hx)
    obtain ⟨hl1, hl2⟩ := hlow
    have hxe : x ∈ seg e.1 e.2 := hx
    refine ⟨?_, hl1⟩
    rcases hl2 with h | h
    · have hXe : X ∈ seg e.1 e.2 := h ▸ hxe
      rcases endpt_first hA (by simp) he hXe with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (h.trans h')
    · have hYe : Y ∈ seg e.1 e.2 := h ▸ hxe
      rcases endpt_last hA' (by simp) he hYe with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (h.trans h')
  refine ⟨?_, hnd, ?_⟩
  · have : 0 < r.length := List.length_pos_of_ne_nil hr0
    simp only [List.length_cons, List.length_append, List.length_singleton]
    omega
  · intro e he e' he' hne
    rw [hE] at he he'
    rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 he' with he' | he'
    · exact hA.2 e he e' he' hne
    · exact cross e he e' he'
    · exact pairOK_symm (cross e' he' e he)
    · exact hB.2 e he e' he' hne


/-- one cyclic step of the vertex walk of a polygon -/
theorem cyc_step {w : List ℕ} (hw : IsPolygon w) (s : ℕ) :
    toPt (vtx w ((s + 1) % w.length)) = toPt (vtx w (s % w.length)) + upt (dir w (s % w.length)) := by
  have hn : 0 < w.length := by have := hw.1; omega
  have h1 : 1 % w.length = 1 := Nat.mod_eq_of_lt (by have := hw.1; omega)
  have hk : s % w.length < w.length := Nat.mod_lt _ hn
  have e : (s + 1) % w.length = (s % w.length + 1) % w.length := by
    rw [Nat.add_mod s 1 w.length, h1]
  by_cases h : s % w.length + 1 < w.length
  · rw [e, Nat.mod_eq_of_lt h, vtx_succ w _ hk, toPt_add]
    rfl
  · have hk1 : s % w.length + 1 = w.length := by omega
    rw [e, hk1, Nat.mod_self, vtx_zero, toPt_zero]
    have hs := vtx_succ w _ hk
    rw [hk1] at hs
    have h0 : vtx w (s % w.length) + unit (dir w (s % w.length)) = 0 := by
      rw [← hs]; exact hw.2.2.1
    have := congrArg toPt h0
    rw [toPt_add, toPt_zero] at this
    exact this.symm ▸ by simp [upt]

theorem dir_lt {w : List ℕ} (hd : ∀ d ∈ w, d < 6) (x : ℕ) : dir w x < 6 := by
  unfold dir
  rcases lt_or_ge x w.length with h | h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    simp only [Option.getD_some]
    exact hd _ (List.getElem_mem h)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
    simp

/-- the directions of the `k` steps of the walk starting at position `s` (cyclically) -/
def dirsFrom (w : List ℕ) (s k : ℕ) : List ℕ :=
  (List.range k).map (fun i => dir w ((s + i) % w.length))

theorem dirsFrom_succ (w : List ℕ) (s k : ℕ) :
    dirsFrom w s (k + 1) = dir w (s % w.length) :: dirsFrom w (s + 1) k := by
  unfold dirsFrom
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg (List.cons _) ?_
  apply List.map_congr_left
  intro a _
  show dir w ((s + (a + 1)) % w.length) = dir w ((s + 1 + a) % w.length)
  rw [show s + (a + 1) = s + 1 + a by omega]

theorem walk_vtx {w : List ℕ} (hw : IsPolygon w) (s k : ℕ) :
    toPt (vtx w ((s + k) % w.length)) = toPt (vtx w (s % w.length)) + usum (dirsFrom w s k) := by
  induction k generalizing s with
  | zero => simp [dirsFrom]
  | succ k ih =>
    rw [dirsFrom_succ, usum_cons, show s + (k + 1) = s + 1 + k by omega, ih (s + 1), cyc_step hw s,
      add_assoc]

theorem ptwalk_vtx {w : List ℕ} (hw : IsPolygon w) (s k : ℕ) :
    ptwalk (toPt (vtx w (s % w.length))) (dirsFrom w s k) =
      (List.range k).map (fun i => toPt (vtx w ((s + i) % w.length))) := by
  induction k generalizing s with
  | zero => simp [dirsFrom]
  | succ k ih =>
    rw [dirsFrom_succ, ptwalk_cons, ← cyc_step hw s, ih (s + 1), List.range_succ_eq_map,
      List.map_cons, List.map_map]
    refine congrArg (List.cons _) ?_
    apply List.map_congr_left
    intro a _
    show toPt (vtx w ((s + 1 + a) % w.length)) = toPt (vtx w ((s + (a + 1)) % w.length))
    rw [show s + (a + 1) = s + 1 + a by omega]

theorem hz_cvP (w : List ℕ) (a t : ℕ) : hz (cvP w a t) = ((crd 2 (cv w a t) : ℤ) : ℚ) := by
  unfold hz cvP toPt crd
  simp

theorem hz_mid (x y : Pt) : hz (mid x y) = (hz x + hz y) / 2 := by
  unfold hz mid
  simp
  ring

theorem dist1_z (u v : V3) : |u.z - v.z| ≤ dist1 u v := by
  unfold dist1
  have h1 := abs_nonneg (u.x - v.x)
  have h2 := abs_nonneg (u.y - v.y)
  linarith

theorem upP_form {w : List ℕ} (a : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ l, upP w a m = cvP w a 0 :: (l ++ [cvP w a m]) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨(List.range k).map (fun t => cvP w a (t + 1)), ?_⟩
  unfold upP
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.range_succ, List.map_append]
  simp [Function.comp_def]

theorem loP_cons {w : List ℕ} (a m : ℕ) (hm : m + 2 ≤ w.length) :
    ∃ lo1, loP w a m = cvP w a (m + 1) :: lo1 := by
  have hpos : w.length - m - 1 = (w.length - m - 2) + 1 := by omega
  refine ⟨(List.range (w.length - m - 2)).map (fun t => cvP w a (m + 1 + (t + 1))), ?_⟩
  unfold loP
  rw [hpos, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

theorem loP_snoc {w : List ℕ} (a m : ℕ) (hm : m + 2 ≤ w.length) :
    ∃ lo2, loP w a m = lo2 ++ [cvP w a (w.length - 1)] := by
  have hpos : w.length - m - 1 = (w.length - m - 2) + 1 := by omega
  refine ⟨(List.range (w.length - m - 2)).map (fun t => cvP w a (m + 1 + t)), ?_⟩
  unfold loP
  rw [hpos, List.range_succ, List.map_append]
  congr 1
  simp only [List.map_cons, List.map_nil]
  congr 2
  omega

theorem loP_mem {w : List ℕ} {a m : ℕ} {x : Pt} (hx : x ∈ loP w a m) :
    ∃ t, m < t ∧ t < w.length ∧ x = cvP w a t := by
  unfold loP at hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  refine ⟨m + 1 + k, by omega, ?_, rfl⟩
  have := List.mem_range.1 hk
  omega

/-- the vertex list of the lower run from `B` -/
theorem pts_eq {w : List ℕ} (a m : ℕ) (hm : m + 2 ≤ w.length) (hw : IsPolygon w) :
    ptwalk (cvP w a m) (dirsFrom w (a + m) (w.length - m)) = cvP w a m :: loP w a m := by
  have hpos : w.length - m = (w.length - m - 1) + 1 := by omega
  have h := ptwalk_vtx hw (a + m) (w.length - m)
  rw [show cvP w a m = toPt (vtx w ((a + m) % w.length)) from rfl, h]
  unfold loP
  rw [hpos, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg (List.cons _) ?_
  apply List.map_congr_left
  intro t _
  show toPt (vtx w ((a + m + (t + 1)) % w.length)) = cvP w a (m + 1 + t)
  unfold cvP cv
  rw [show a + m + (t + 1) = a + (m + 1 + t) by omega]

/-- the two arcs of a simple closed polygon, cut at two of its points, are simple arcs -/
theorem simple_arcs {X Y : Pt} {l r : List Pt} (h : Simple (X :: (l ++ Y :: r))) :
    ArcSimple (X :: (l ++ [Y])) ∧ ArcSimple (Y :: (r ++ [X])) := by
  obtain ⟨-, hnd, hp⟩ := h
  have hE := edges_split l r X Y
  obtain ⟨hXnot, hrest⟩ := List.nodup_cons.1 hnd
  have hsubY : List.Sublist (Y :: r) (X :: (l ++ Y :: r)) :=
    List.Sublist.cons X (List.sublist_append_right l (Y :: r))
  have hYr_nd : (Y :: r).Nodup := List.Nodup.sublist hsubY hnd
  obtain ⟨hYr, hr_nd⟩ := List.nodup_cons.1 hYr_nd
  have hXr : X ∉ r := fun h' => hXnot (by simp [h'])
  have hXY : X ≠ Y := fun h' => hXnot (by simp [h'])
  have hsubA : List.Sublist (X :: (l ++ [Y])) (X :: (l ++ Y :: r)) :=
    List.Sublist.cons₂ X (List.Sublist.append_left (List.singleton_sublist.2 (by simp : Y ∈ Y :: r)) l)
  have hndA : (X :: (l ++ [Y])).Nodup := List.Nodup.sublist hsubA hnd
  have hndB : (Y :: (r ++ [X])).Nodup := by
    refine List.nodup_cons.2 ⟨?_, ?_⟩
    · intro h'
      rcases List.mem_append.1 h' with h'' | h''
      · exact hYr h''
      · exact hXY (List.mem_singleton.1 h'').symm
    · refine List.nodup_append.2 ⟨hr_nd, List.nodup_singleton X, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton.1 hb] at hab
      exact hXr (hab ▸ ha)
  refine ⟨⟨hndA, fun e he e' he' hne => hp e ?_ e' ?_ hne⟩,
    ⟨hndB, fun e he e' he' hne => hp e ?_ e' ?_ hne⟩⟩
  · rw [hE]; exact List.mem_append_left _ he
  · rw [hE]; exact List.mem_append_left _ he'
  · rw [hE]; exact List.mem_append_right _ he
  · rw [hE]; exact List.mem_append_right _ he'

/-- a point of a segment at level at least `t`, starting strictly below `t`, is the far end -/
theorem seg_end_hi {σ t : ℚ} {p q x : Pt} (hp : σ * hz p < t) (hq : σ * hz q ≤ t)
    (hx : x ∈ seg p q) (ht : t ≤ σ * hz x) : x = q := by
  obtain ⟨s, hs0, hs1, rfl⟩ := mem_seg.1 hx
  have hz' : σ * hz (p + s • (q - p)) = σ * hz p + s * (σ * hz q - σ * hz p) := by
    simp [hz]; ring
  rw [hz'] at ht
  by_cases hs : s = 1
  · subst hs; simp
  · exfalso
    have hs1' : s < 1 := lt_of_le_of_ne hs1 hs
    nlinarith [mul_pos (sub_pos.2 hs1') (sub_pos.2 hp), mul_nonneg hs0 (sub_nonneg.2 hq)]

/-- the symmetric form: a point at level at least `t`, with the end strictly below, is the start -/
theorem seg_end_lo {σ t : ℚ} {p q x : Pt} (hp : σ * hz p ≤ t) (hq : σ * hz q < t)
    (hx : x ∈ seg p q) (ht : t ≤ σ * hz x) : x = p := by
  have hx' : x ∈ seg q p := by rw [seg, Set.pair_comm]; exact hx
  exact seg_end_hi hq hp hx' ht

/-- a triangle with all vertices at level at least `t` lies at level at least `t` -/
theorem tri_hi {σ t : ℚ} {a b c x : Pt} (ha : t ≤ σ * hz a) (hb : t ≤ σ * hz b)
    (hc : t ≤ σ * hz c) (hx : x ∈ tri a b c) : t ≤ σ * hz x := by
  have hconv : Convex ℚ {y : Pt | t ≤ σ * hz y} := by
    rintro y hy z hz' u v hu hv huv
    have hy' : t ≤ σ * hz y := hy
    have hz'' : t ≤ σ * hz z := hz'
    have ht : t = u * t + v * t := by rw [← add_mul, huv, one_mul]
    show t ≤ σ * hz (u • y + v • z)
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy' hz'' ⊢
    nlinarith [mul_le_mul_of_nonneg_left hy' hu, mul_le_mul_of_nonneg_left hz'' hv]
  have hsub : tri a b c ⊆ {y : Pt | t ≤ σ * hz y} := by
    refine convexHull_min ?_ hconv
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with h | h | h <;> subst h
    · exact ha
    · exact hb
    · exact hc
  exact hsub hx

/-- on the chain `Y :: (r ++ [X])` with `r` strictly below `t`, every edge has an endpoint strictly below -/
theorem chain_below {σ t : ℚ} (X : Pt) : ∀ (r : List Pt) (Y : Pt), (∀ x ∈ r, σ * hz x < t) → r ≠ [] →
    σ * hz X ≤ t → σ * hz Y ≤ t → ∀ e ∈ chain (Y :: (r ++ [X])), σ * hz e.1 < t ∨ σ * hz e.2 < t := by
  intro r
  induction r with
  | nil => intro Y _ h; exact absurd rfl h
  | cons r0 rest ih =>
    intro Y hr _ hX hY e he
    have hr0 : σ * hz r0 < t := hr r0 (by simp)
    simp only [List.cons_append, chain] at he
    rcases List.mem_cons.1 he with h | h
    · subst h; exact Or.inr hr0
    · by_cases hrest : rest = []
      · subst hrest
        simp only [List.nil_append, chain, List.mem_singleton] at h
        subst h; exact Or.inl hr0
      · exact ih r0 (fun x hx => hr x (by simp [hx])) hrest hX hr0.le e h

/-- all points of `Y :: (r ++ [X])` lie at level at most `t` -/
theorem below_le {σ t : ℚ} {X Y : Pt} {r : List Pt} (hr : ∀ x ∈ r, σ * hz x < t)
    (hX : σ * hz X = t) (hY : σ * hz Y = t) {z : Pt} (hz0 : z ∈ Y :: (r ++ [X])) :
    σ * hz z ≤ t := by
  rcases List.mem_cons.1 hz0 with h | h
  · subst h; exact hY.le
  · rcases List.mem_append.1 h with h' | h'
    · exact (hr z h').le
    · rw [List.mem_singleton.1 h']; exact hX.le

/-- a point of `Y :: (r ++ [X])` at level at least `t` is `X` or `Y` -/
theorem hi_mem {σ t : ℚ} {X Y : Pt} {r : List Pt} (hr : ∀ x ∈ r, σ * hz x < t) {z : Pt}
    (hz0 : z ∈ Y :: (r ++ [X])) (ht : t ≤ σ * hz z) : z = X ∨ z = Y := by
  rcases List.mem_cons.1 hz0 with h | h
  · exact Or.inr h
  · rcases List.mem_append.1 h with h' | h'
    · exact absurd (hr z h') (not_lt.2 ht)
    · exact Or.inl (List.mem_singleton.1 h')

/-- a point of the triangle lying on the arc `Y :: (r ++ [X])` is one of its two ends -/
theorem tri_arc_tail {σ t : ℚ} {X Y : Pt} {r : List Pt} (hr : ∀ x ∈ r, σ * hz x < t)
    (hX : σ * hz X = t) (hY : σ * hz Y = t) (hr0 : r ≠ [])
    {a b c x : Pt} (ha : t ≤ σ * hz a) (hb : t ≤ σ * hz b) (hc : t ≤ σ * hz c)
    (htri : x ∈ tri a b c) (hxa : x ∈ aset (Y :: (r ++ [X]))) : x = X ∨ x = Y := by
  obtain ⟨e, he, hxe⟩ := hxa
  have hmem := chain_mem _ he
  have hxt := tri_hi ha hb hc htri
  rcases chain_below X r Y hr hr0 hX.le hY.le e he with h1 | h2
  · have hx2 : x = e.2 := seg_end_hi h1 (below_le hr hX hY hmem.2) hxe hxt
    have ht2 : t ≤ σ * hz e.2 := by rw [← hx2]; exact hxt
    rw [hx2]; exact hi_mem hr hmem.2 ht2
  · have hx1 : x = e.1 := seg_end_lo (below_le hr hX hY hmem.1) h2 hxe hxt
    have ht1 : t ≤ σ * hz e.1 := by rw [← hx1]; exact hxt
    rw [hx1]; exact hi_mem hr hmem.1 ht1

theorem simple_rot1 {L : List Pt} (h : Simple L) : Simple (L.rotate 1) := by
  obtain ⟨h3, hnd, hp⟩ := h
  refine ⟨by simpa using h3, List.nodup_rotate.2 hnd, ?_⟩
  intro e he e' he' hne
  exact hp e (mem_edges_rotate.1 he) e' (mem_edges_rotate.1 he') hne

theorem simple_rotate_iter {L : List Pt} (h : Simple L) (k : ℕ) : Simple (L.rotate k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h2 := simple_rot1 ih
    rwa [List.rotate_rotate] at h2

theorem simple_of_rotate_iter {L : List Pt} {k : ℕ} (hk : k ≤ L.length) (h : Simple (L.rotate k)) :
    Simple L := by
  have e : (L.rotate k).rotate (L.length - k) = L := by
    rw [List.rotate_rotate, show k + (L.length - k) = L.length by omega, List.rotate_length]
  rw [← e]
  exact simple_rotate_iter h _

/-- an arc whose first point is `X`, last point is `Y`, with at least two points -/
def ArcEnds (X Y : Pt) (L : List Pt) : Prop :=
  L.head? = some X ∧ L.getLast? = some Y ∧ 2 ≤ L.length

theorem arcEnds_form {X Y : Pt} {L : List Pt} (h : ArcEnds X Y L) : ∃ m, L = X :: (m ++ [Y]) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases L with
  | nil => simp at h3
  | cons x M =>
    have hx : x = X := Option.some.inj h1
    subst hx
    have hM : M ≠ [] := by rintro rfl; simp at h3
    have hlast : M.getLast hM = Y := by
      rw [List.getLast?_cons, List.getLast?_eq_getLast hM] at h2
      simpa using h2
    refine ⟨M.dropLast, ?_⟩
    rw [← hlast, List.dropLast_append_getLast hM]

theorem getLast?_ins (U W : List Pt) (a b c : Pt) :
    (U ++ a :: b :: W).getLast? = (U ++ a :: c :: b :: W).getLast? := by
  rw [List.getLast?_append, List.getLast?_append]
  cases W <;> simp

theorem getLast?_cons_eq {u : Pt} {M M' : List Pt} (h : M.getLast? = M'.getLast?) :
    (u :: M).getLast? = (u :: M').getLast? := by
  cases M <;> cases M' <;> simp_all [List.getLast?_cons]

theorem arcEnds_move {σ t : ℚ} {L L' : List Pt} (h : ArcMove σ t L L') {X Y : Pt} :
    ArcEnds X Y L ↔ ArcEnds X Y L' := by
  obtain ⟨U, V, a, b, c, hL, hL', -⟩ := h
  subst hL hL'
  unfold ArcEnds
  cases U with
  | nil => simp
  | cons u U' =>
    have hk := getLast?_ins U' V a b c
    constructor
    · rintro ⟨h1, h2, h3⟩
      simp only [List.cons_append] at h1 h2 h3 ⊢
      refine ⟨h1, ?_, ?_⟩
      · rw [← getLast?_cons_eq hk]; exact h2
      · simp only [List.length_cons, List.length_append] at h3 ⊢; omega
    · rintro ⟨h1, h2, h3⟩
      simp only [List.cons_append] at h1 h2 h3 ⊢
      refine ⟨h1, ?_, ?_⟩
      · rw [getLast?_cons_eq hk]; exact h2
      · simp only [List.length_cons, List.length_append] at h3 ⊢; omega

theorem arcEnds_eqv {σ t : ℚ} {X Y : Pt} {a b : List Pt} (h : Relation.EqvGen (ArcMove σ t) a b) :
    ArcEnds X Y a ↔ ArcEnds X Y b := by
  induction h with
  | rel x y hxy => exact arcEnds_move hxy
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- the polygon `X :: (m ++ Y :: r)` is covered by its two arcs -/
theorem pset_split (X Y : Pt) (m r : List Pt) :
    pset (X :: (m ++ Y :: r)) ⊆ aset (X :: (m ++ [Y])) ∪ aset (Y :: (r ++ [X])) := by
  rintro x ⟨e, he, hx⟩
  rw [edges_split] at he
  rcases List.mem_append.1 he with h | h
  · exact Or.inl ⟨e, h, hx⟩
  · exact Or.inr ⟨e, h, hx⟩

theorem aset_first (X Y : Pt) (m : List Pt) : X ∈ aset (X :: (m ++ [Y])) := by
  rcases m with _ | ⟨m0, ms⟩
  · exact ⟨(X, Y), by simp [chain], left_mem_seg X Y⟩
  · exact ⟨(X, m0), by simp [chain], left_mem_seg X m0⟩

theorem aset_last (X Y : Pt) (m : List Pt) : Y ∈ aset (X :: (m ++ [Y])) := by
  induction m generalizing X with
  | nil => exact ⟨(X, Y), by simp [chain], right_mem_seg X Y⟩
  | cons m0 ms ih =>
    obtain ⟨e, he, hx⟩ := ih m0
    refine ⟨e, ?_, hx⟩
    simp only [List.cons_append, chain]
    exact List.mem_cons_of_mem _ he

/-- rotation: a Delta move at a segment of a polygon, written with the rest of the polygon in front -/
theorem equiv_of_insert {U V : List Pt} {a b c : Pt}
    (hP : Simple (U ++ a :: b :: V)) (hQ : Simple (U ++ a :: c :: b :: V))
    (h : ∀ x, x ∈ tri a b c → x ∈ pset (U ++ a :: b :: V) → x ∈ seg a b) :
    Equiv (U ++ a :: b :: V) (U ++ a :: c :: b :: V) := by
  have e1 : (U ++ a :: b :: V).rotate U.length = a :: b :: (V ++ U) := by
    rw [List.rotate_append_length_eq]; simp
  have e2 : (U ++ a :: c :: b :: V).rotate U.length = a :: c :: b :: (V ++ U) := by
    rw [List.rotate_append_length_eq]; simp
  have hP' : Simple (a :: b :: (V ++ U)) := e1 ▸ simple_rotate_iter hP _
  have hQ' : Simple (a :: c :: b :: (V ++ U)) := e2 ▸ simple_rotate_iter hQ _
  have htri : ∀ x, x ∈ tri a b c → x ∈ pset (a :: b :: (V ++ U)) → x ∈ seg a b := by
    intro x hx hxp
    apply h x hx
    have hr : x ∈ pset ((U ++ a :: b :: V).rotate U.length) := by rw [e1]; exact hxp
    obtain ⟨e, he, hxe⟩ := hr
    exact ⟨e, (mem_edges_rotate_iter _).1 he, hxe⟩
  have d := deltaMove_mk hP' hQ' htri
  have s1 := Equiv.rotate (U ++ a :: b :: V) U.length
  have s2 := Equiv.rotate (U ++ a :: c :: b :: V) U.length
  rw [e1] at s1
  rw [e2] at s2
  exact s1.trans ((Equiv.of_delta d).trans (Equiv.symm s2))

/-- one Delta move of an arc with ends `X`, `Y` gives a Delta move of the polygon `L ++ r` -/
theorem arc_step {σ t : ℚ} (hσ : σ = 1 ∨ σ = -1) {X Y : Pt} {r : List Pt}
    (hX : σ * hz X = t) (hY : σ * hz Y = t)
    (hr : ∀ x ∈ r, σ * hz x < t) (hr0 : r ≠ []) (hB : ArcSimple (Y :: (r ++ [X])))
    {L L' : List Pt} (hE : ArcEnds X Y L) (hm : ArcMove σ t L L') :
    Equiv (L ++ r) (L' ++ r) := by
  have hE' : ArcEnds X Y L' := (arcEnds_move hm).1 hE
  obtain ⟨U, V, a, b, c, hL, hL', hAs, hAs', htri, hhalf⟩ := hm
  obtain ⟨m, hLm⟩ := arcEnds_form hE
  obtain ⟨m', hLm'⟩ := arcEnds_form hE'
  have hLx : ∀ x ∈ L, x ∈ L' := by
    intro x hx
    rw [hL] at hx
    rw [hL']
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    tauto
  have eqL : L ++ r = U ++ a :: b :: (V ++ r) := by rw [hL]; simp
  have eqL' : L' ++ r = U ++ a :: c :: b :: (V ++ r) := by rw [hL']; simp
  have eqM : L ++ r = X :: (m ++ Y :: r) := by rw [hLm]; simp
  have eqM' : L' ++ r = X :: (m' ++ Y :: r) := by rw [hLm']; simp
  have hA : ArcSimple (X :: (m ++ [Y])) := by rw [← hLm]; exact hAs
  have hA' : ArcSimple (X :: (m' ++ [Y])) := by rw [← hLm']; exact hAs'
  have hl : ∀ x ∈ m, t ≤ σ * hz x := by
    intro x hx
    apply hhalf x
    have : x ∈ L := by rw [hLm]; simp [hx]
    exact hLx x this
  have hl' : ∀ x ∈ m', t ≤ σ * hz x := by
    intro x hx
    apply hhalf x
    rw [hLm']
    simp [hx]
  have hsL : Simple (L ++ r) := by
    rw [eqM]
    exact glue_simple hσ hX hY hl hr hr0 hA hB
  have hsL' : Simple (L' ++ r) := by
    rw [eqM']
    exact glue_simple hσ hX hY hl' hr hr0 hA' hB
  have htri' : ∀ x, x ∈ tri a b c → x ∈ pset (U ++ a :: b :: (V ++ r)) → x ∈ seg a b := by
    intro x hx hxp
    rw [← eqL] at hxp
    have hxp2 : x ∈ pset (X :: (m ++ Y :: r)) := by rw [← eqM]; exact hxp
    have key : x ∈ aset L → x ∈ seg a b := by
      intro hxL
      have hmem : x ∈ tri a b c ∩ aset L := ⟨hx, hxL⟩
      rw [htri] at hmem
      exact hmem
    have ha : t ≤ σ * hz a := hhalf a (by rw [hL']; simp)
    have hb : t ≤ σ * hz b := hhalf b (by rw [hL']; simp)
    have hc : t ≤ σ * hz c := hhalf c (by rw [hL']; simp)
    rcases pset_split X Y m r hxp2 with h1 | h2
    · exact key (by rw [hLm]; exact h1)
    · rcases tri_arc_tail hr hX hY hr0 ha hb hc hx h2 with h | h
      · exact key (by rw [hLm, h]; exact aset_first X Y m)
      · exact key (by rw [hLm, h]; exact aset_last X Y m)
  have hPS : Simple (U ++ a :: b :: (V ++ r)) := by rw [← eqL]; exact hsL
  have hQS : Simple (U ++ a :: c :: b :: (V ++ r)) := by rw [← eqL']; exact hsL'
  rw [eqL, eqL']
  exact equiv_of_insert hPS hQS htri'

/-- a whole class of arc moves keeps the polygon `L ++ r` equivalent -/
theorem arc_chain {σ t : ℚ} (hσ : σ = 1 ∨ σ = -1) {X Y : Pt} {r : List Pt}
    (hX : σ * hz X = t) (hY : σ * hz Y = t)
    (hr : ∀ x ∈ r, σ * hz x < t) (hr0 : r ≠ []) (hB : ArcSimple (Y :: (r ++ [X])))
    {a b : List Pt} (h : Relation.EqvGen (ArcMove σ t) a b) :
    ArcEnds X Y a → Equiv (a ++ r) (b ++ r) := by
  induction h with
  | rel x y hxy => intro hE; exact arc_step hσ hX hY hr hr0 hB hE hxy
  | refl => intro _; exact Equiv.refl _
  | symm x y hxy ih =>
    intro hE
    exact Equiv.symm (ih ((arcEnds_eqv hxy).2 hE))
  | trans x y z hxy hyz ih1 ih2 =>
    intro hE
    exact Equiv.trans (ih1 hE) (ih2 ((arcEnds_eqv hxy).1 hE))

/-- Prime.lean, step 2: an arc trivial on one side (`ArcTrivial`) gives an equivalence of the whole
    closed polygon with the straight polygon `X :: Y :: r` -/
theorem arc_equiv {σ t : ℚ} (hσ : σ = 1 ∨ σ = -1) {X Y : Pt} {l r : List Pt}
    (hX : σ * hz X = t) (hY : σ * hz Y = t)
    (hl : ∀ x ∈ l, t ≤ σ * hz x) (hr : ∀ x ∈ r, σ * hz x < t)
    (hl0 : l ≠ []) (hr0 : r ≠ []) (hS : Simple (X :: (l ++ Y :: r)))
    (hT : ArcTrivial σ t X l Y) :
    Equiv (X :: (l ++ Y :: r)) (X :: Y :: r) := by
  obtain ⟨-, hB⟩ := simple_arcs hS
  have hE : ArcEnds X Y (X :: (l ++ [Y])) := by
    unfold ArcEnds
    refine ⟨rfl, ?_, ?_⟩
    · rw [List.getLast?_cons, List.getLast?_concat]; rfl
    · simp only [List.length_cons, List.length_append, List.length_singleton]; omega
  have h := arc_chain hσ hX hY hr hr0 hB hT hE
  have e1 : (X :: (l ++ [Y])) ++ r = X :: (l ++ Y :: r) := by simp
  have e2 : [X, Y] ++ r = X :: Y :: r := by simp
  rw [e1, e2] at h
  exact h

/-! ### Segment facts used for insertion -/

theorem seg_sub_left {a b c : Pt} (hc : c ∈ seg a b) : seg a c ⊆ seg a b := by
  intro x hx
  obtain ⟨s, hs0, hs1, hcs⟩ := mem_seg.1 hc
  obtain ⟨u, hu0, hu1, hxu⟩ := mem_seg.1 hx
  rw [mem_seg]
  refine ⟨u * s, mul_nonneg hu0 hs0, by nlinarith, ?_⟩
  rw [hxu, hcs]; module

theorem seg_sub_right {a b c : Pt} (hc : c ∈ seg a b) : seg c b ⊆ seg a b := by
  intro x hx
  obtain ⟨s, hs0, hs1, hcs⟩ := mem_seg.1 hc
  obtain ⟨v, hv0, hv1, hxv⟩ := mem_seg.1 hx
  rw [mem_seg]
  refine ⟨s + v * (1 - s), by nlinarith, by nlinarith, ?_⟩
  rw [hxv, hcs]; module

/-- a point of `[a,c]` and of `[c,b]`, with `c` strictly inside `[a,b]`, is `c` -/
theorem seg_inner_unique {a b c x : Pt} (hab : a ≠ b) (hc : c ∈ seg a b) (hca : c ≠ a) (hcb : c ≠ b)
    (h1 : x ∈ seg a c) (h2 : x ∈ seg c b) : x = c := by
  obtain ⟨s, hs0, hs1, hcs⟩ := mem_seg.1 hc
  obtain ⟨u, hu0, hu1, hxu⟩ := mem_seg.1 h1
  obtain ⟨v, hv0, hv1, hxv⟩ := mem_seg.1 h2
  have hs_ne : s ≠ 0 := by
    rintro rfl; apply hca; rw [hcs]; simp
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have e1 : x = a + (u * s) • (b - a) := by rw [hxu, hcs]; module
  have e2 : x = a + (s + v * (1 - s)) • (b - a) := by rw [hxv, hcs]; module
  have h3 : (u * s) • (b - a) = (s + v * (1 - s)) • (b - a) := add_left_cancel (e1.symm.trans e2)
  have h4 : (u * s - (s + v * (1 - s))) • (b - a) = 0 := by rw [sub_smul, h3, sub_self]
  have h5 : u * s - (s + v * (1 - s)) = 0 := (smul_eq_zero.mp h4).resolve_right hba
  have h6 : (1 - u) * s = 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hu1) hs0, mul_nonneg hv0 (sub_nonneg.2 hs1)]
  have hu : u = 1 := by
    rcases mul_eq_zero.mp h6 with h | h
    · linarith
    · exact absurd h hs_ne
  rw [hxu, hu, one_smul]; abel

/-- inserting a point strictly inside an edge of a simple polygon, at the front -/
theorem insert_front {a b c : Pt} {R : List Pt} (hc : c ∈ seg a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hS : Simple (a :: b :: R)) : Simple (a :: c :: b :: R) := by
  obtain ⟨h3, hnd, hP⟩ := hS
  have hn1 : a ∉ b :: R := (List.nodup_cons.1 hnd).1
  have hn2 : b ∉ R := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
  have hn3 : R.Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2
  have hab : a ≠ b := fun h => hn1 (by simp [h])
  have hO : edges (a :: b :: R) = (a, b) :: chain (b :: (R ++ [a])) := edges_cons_cons a b R
  have hE : edges (a :: c :: b :: R) = (a, c) :: (c, b) :: chain (b :: (R ++ [a])) := by
    simp [edges, chain]
  have hdl : (b :: (R ++ [a])).dropLast = b :: R := by
    have : b :: (R ++ [a]) = (b :: R) ++ [a] := by simp
    rw [this, List.dropLast_concat]
  have hab_mem : (a, b) ∈ edges (a :: b :: R) := by rw [hO]; simp
  have hTold : ∀ f ∈ chain (b :: (R ++ [a])), f ∈ edges (a :: b :: R) := by
    intro f hf; rw [hO]; exact List.mem_cons_of_mem _ hf
  have hfst : ∀ f ∈ chain (b :: (R ++ [a])), f ≠ (a, b) := by
    intro f hf hfa
    have hm : f.1 ∈ (chain (b :: (R ++ [a]))).map Prod.fst := List.mem_map_of_mem hf
    rw [chain_fst, hdl] at hm
    rw [hfa] at hm
    exact hn1 (by simpa using hm)
  refine ⟨by simp, ?_, ?_⟩
  · -- nodup
    have hcR : c ∉ R := by
      intro hcR
      have hf : c ∈ (edges (a :: b :: R)).map Prod.fst := by rw [edges_fst]; simp [hcR]
      obtain ⟨e, he, hef⟩ := List.mem_map.1 hf
      have hne : (a, b) ≠ e := by
        intro h; rw [← h] at hef; exact hca hef.symm
      obtain ⟨h1, _⟩ := hP (a, b) hab_mem e he hne c hc (by rw [← hef]; exact left_mem_seg _ _)
      rcases h1 with h1 | h1
      · exact hca h1
      · exact hcb h1
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hn2, hn3⟩⟩⟩
    · intro h
      simp only [List.mem_cons] at h
      rcases h with h | h | h
      · exact hca h.symm
      · exact hn1 (by simp [h])
      · exact hn1 (by simp [h])
    · intro h
      simp only [List.mem_cons] at h
      rcases h with h | h
      · exact hcb h
      · exact hcR h
  · -- pairs
    intro e he e' he' hne
    rw [hE] at he he'
    simp only [List.mem_cons] at he he'
    rcases he with rfl | rfl | he <;> rcases he' with rfl | rfl | he'
    · exact absurd rfl hne
    · intro x hx hx'
      have hxc : x = c := seg_inner_unique hab hc hca hcb hx hx'
      rw [hxc]; simp
    · intro x hx hx'
      have hxab := seg_sub_left hc hx
      obtain ⟨h1, h2⟩ := hP (a, b) hab_mem _ (hTold _ he') (fun h => hfst _ he' h.symm) x hxab hx'
      rcases h1 with h1 | h1
      · exact ⟨Or.inl h1, h2⟩
      · exfalso
        rw [h1] at hx
        exact hcb (seg_inner_unique hab hc hca hcb hx (right_mem_seg c b)).symm
    · intro x hx hx'
      have hxc : x = c := seg_inner_unique hab hc hca hcb hx' hx
      rw [hxc]; simp
    · exact absurd rfl hne
    · intro x hx hx'
      have hxab := seg_sub_right hc hx
      obtain ⟨h1, h2⟩ := hP (a, b) hab_mem _ (hTold _ he') (fun h => hfst _ he' h.symm) x hxab hx'
      rcases h1 with h1 | h1
      · exfalso
        rw [h1] at hx
        exact hca (seg_inner_unique hab hc hca hcb (left_mem_seg a c) hx).symm
      · exact ⟨Or.inr h1, h2⟩
    · intro x hx hx'
      have hxab := seg_sub_left hc hx'
      obtain ⟨h1, h2⟩ := hP (a, b) hab_mem _ (hTold _ he) (fun h => hfst _ he h.symm) x hxab hx
      rcases h1 with h1 | h1
      · exact ⟨h2, Or.inl h1⟩
      · exfalso
        rw [h1] at hx'
        exact hcb (seg_inner_unique hab hc hca hcb hx' (right_mem_seg c b)).symm
    · intro x hx hx'
      have hxab := seg_sub_right hc hx'
      obtain ⟨h1, h2⟩ := hP (a, b) hab_mem _ (hTold _ he) (fun h => hfst _ he h.symm) x hxab hx
      rcases h1 with h1 | h1
      · exfalso
        rw [h1] at hx'
        exact hca (seg_inner_unique hab hc hca hcb (left_mem_seg a c) hx').symm
      · exact ⟨h2, Or.inr h1⟩
    · exact hP _ (hTold _ he) _ (hTold _ he') hne

theorem tri_sub_seg {a b c : Pt} (hc : c ∈ seg a b) : tri a b c ⊆ seg a b := by
  intro x hx
  unfold tri at hx
  refine convexHull_min ?_ (convex_convexHull ℚ _) hx
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact left_mem_seg _ _
  · exact right_mem_seg _ _
  · exact hc

/-- inserting a point of an edge (not an end) keeps a simple polygon simple and is a Delta move -/
theorem insert_inner {U V : List Pt} {a b c : Pt} (hc : c ∈ seg a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hS : Simple (U ++ a :: b :: V)) :
    Simple (U ++ a :: c :: b :: V) ∧ Equiv (U ++ a :: b :: V) (U ++ a :: c :: b :: V) := by
  have hk : U.length ≤ (U ++ a :: b :: V).length := by simp
  have hk' : U.length ≤ (U ++ a :: c :: b :: V).length := by simp
  have r1 : (U ++ a :: b :: V).rotate U.length = a :: b :: (V ++ U) := by
    rw [List.rotate_append_length_eq]; simp
  have r2 : (U ++ a :: c :: b :: V).rotate U.length = a :: c :: b :: (V ++ U) := by
    rw [List.rotate_append_length_eq]; simp
  have hS1 : Simple (a :: b :: (V ++ U)) := by
    rw [← r1]; exact simple_rotate_iter hS _
  have hS2 : Simple (a :: c :: b :: (V ++ U)) := insert_front hc hca hcb hS1
  have hSU : Simple (U ++ a :: c :: b :: V) := by
    apply simple_of_rotate_iter hk'
    rw [r2]; exact hS2
  refine ⟨hSU, ?_⟩
  have hD : DeltaMove (a :: b :: (V ++ U)) (a :: c :: b :: (V ++ U)) := by
    apply deltaMove_mk hS1 hS2
    intro x hx _
    exact tri_sub_seg hc hx
  have e1 : Equiv (U ++ a :: b :: V) (a :: b :: (V ++ U)) := by
    rw [← r1]; exact Equiv.rotate _ _
  have e2 : Equiv (a :: c :: b :: (V ++ U)) (U ++ a :: c :: b :: V) := by
    rw [← r2]; exact (Equiv.rotate _ _).symm
  exact e1.trans ((Equiv.of_delta hD).trans e2)

/-! ## Words -/

/-- the polygon of a word is its vertex list -/
theorem wpoly_eq_vtx (w : List ℕ) :
    wpoly w = (List.range w.length).map (fun t => toPt (vtx w t)) := by
  have key : wpoly w = (List.range w.length).map (fun t => usum (w.take t)) := by
    suffices h : ∀ (l : List ℕ) (v : Pt),
        ptwalk v l = (List.range l.length).map (fun t => v + usum (l.take t)) by
      simpa [wpoly] using h w 0
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      intro v
      rw [ptwalk_cons, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Function.comp_def, add_assoc]
  rw [key]
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  exact (toPt_vtx w t (by omega)).symm

/-- the polygon of a word, started at any of its vertices, is equivalent to it -/
theorem equiv_rot_cv {w : List ℕ} (hw : IsPolygon w) (a : ℕ) :
    Equiv (wpoly w) ((List.range w.length).map (fun t => toPt (cv w a t))) := by
  have hn : 0 < w.length := by have := hw.1; omega
  have e : (List.range w.length).map (fun t => toPt (cv w a t)) = (wpoly w).rotate a := by
    rw [wpoly_eq_vtx]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_rotate, List.length_map,
        List.length_range, cv]
      simp only [add_comm a i]
  rw [e]
  exact Equiv.rotate _ a

/-- triangle inequality for `dist1` -/
theorem dist1_tri (u v x : V3) : dist1 u x ≤ dist1 u v + dist1 v x := by
  unfold dist1
  have h1 := abs_sub_le u.x v.x x.x
  have h2 := abs_sub_le u.y v.y x.y
  have h3 := abs_sub_le u.z v.z x.z
  linarith

/-- a walk of unit steps (the step bound for `i < k`) moves at most `k` in `dist1` -/
theorem walk_le (f : ℕ → V3) (s k : ℕ) (h : ∀ i, i < k → dist1 (f (s + i + 1)) (f (s + i)) ≤ 1) :
    dist1 (f (s + k)) (f s) ≤ (k : ℤ) := by
  induction k with
  | zero => simp [dist1]
  | succ k ih =>
    have ih' := ih (fun i hi => h i (by omega))
    have hk := h k (by omega)
    have e : s + (k + 1) = s + k + 1 := by omega
    have := dist1_tri (f (s + k + 1)) (f (s + k)) (f s)
    rw [e]
    push_cast
    linarith

/-- one unit step changes `dist1` by at most one -/
theorem dist1_unit_le (v : V3) (d : ℕ) (hd : d < 6) : dist1 (v + unit d) v ≤ 1 := by
  interval_cases d <;> simp [dist1, unit]

/-- consecutive vertices of a polygon, cyclically -/
theorem dist1_vtx_cyc {w : List ℕ} (hw : IsPolygon w) (k : ℕ) (hk : k < w.length) :
    dist1 (vtx w ((k + 1) % w.length)) (vtx w k) ≤ 1 := by
  have hd : ∀ d ∈ w, d < 6 := hw.2.1
  have hdk : dir w k < 6 := hd _ (by unfold dir; rw [List.getD_eq_getElem?_getD]; simp [hk])
  by_cases h : k + 1 < w.length
  · rw [Nat.mod_eq_of_lt h, vtx_succ w k hk]
    exact dist1_unit_le _ _ hdk
  · have hk' : k + 1 = w.length := by omega
    have e0 : vtx w 0 = vtx w (k + 1) := by rw [hk', hw.2.2.1, vtx_zero]
    rw [hk', Nat.mod_self, e0, vtx_succ w k hk]
    exact dist1_unit_le _ _ hdk

/-- the vertices of a word, read cyclically from a, are a unit walk -/
theorem cv_step {w : List ℕ} (hw : IsPolygon w) (a j : ℕ) :
    dist1 (cv w a (j + 1)) (cv w a j) ≤ 1 := by
  have hn : 0 < w.length := by have := hw.1; omega
  unfold cv
  have h1 : 1 % w.length = 1 := Nat.mod_eq_of_lt (by have := hw.1; omega)
  have e : (a + (j + 1)) % w.length = ((a + j) % w.length + 1) % w.length := by
    rw [← add_assoc, Nat.add_mod (a + j) 1 w.length, h1]
  rw [e]
  exact dist1_vtx_cyc hw _ (Nat.mod_lt _ hn)

/-- the arc from vertex a to vertex a + m, through a vertex at height p + 2, has at least two more
    steps than its end-to-end distance -/
theorem arc_len {w : List ℕ} (hw : IsPolygon w) (a m : ℕ) (p : ℤ)
    (hB : crd 2 (cv w a m) = p + 1) (hA : crd 2 (cv w a 0) = p + 1)
    (hhigh : ∃ t, t ≤ m ∧ p + 2 ≤ crd 2 (cv w a t)) :
    dist1 (cv w a m) (cv w a 0) + 2 ≤ (m : ℤ) := by
  obtain ⟨t, htm, ht⟩ := hhigh
  have s0 := walk_le (fun s => cv w a s) 0 t (fun i _ => cv_step hw a (0 + i))
  have s1 := walk_le (fun s => cv w a s) t (m - t) (fun i _ => cv_step hw a (t + i))
  simp only [zero_add] at s0
  rw [show t + (m - t) = m by omega] at s1
  have hz : ∀ v : V3, crd 2 v = v.z := fun v => by simp [crd]
  rw [hz] at hB hA ht
  have hzt : (1 : ℤ) ≤ |(cv w a t).z - (cv w a 0).z| := by
    have := le_abs_self ((cv w a t).z - (cv w a 0).z); omega
  have hzm : (1 : ℤ) ≤ |(cv w a m).z - (cv w a t).z| := by
    have := neg_le_abs ((cv w a m).z - (cv w a t).z); omega
  have hc : ((m - t : ℕ) : ℤ) = (m : ℤ) - (t : ℤ) := by omega
  rw [hc] at s1
  unfold dist1 at s0 s1 ⊢
  have ex := abs_sub_le (cv w a m).x (cv w a t).x (cv w a 0).x
  have ey := abs_sub_le (cv w a m).y (cv w a t).y (cv w a 0).y
  have ez : |(cv w a m).z - (cv w a 0).z| = 0 := by rw [hA, hB, sub_self, abs_zero]
  linarith

theorem mid_mem_seg (x y : Pt) : mid x y ∈ seg x y := by
  rw [mem_seg]
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  ext i
  simp [mid]
  ring

theorem mid_ne_left {x y : Pt} (h : x ≠ y) : mid x y ≠ x := by
  intro e
  apply h
  ext i
  have := congrFun e i
  simp [mid] at this
  linarith

theorem mid_ne_right {x y : Pt} (h : x ≠ y) : mid x y ≠ y := by
  intro e
  apply h
  ext i
  have := congrFun e i
  simp [mid] at this
  linarith

theorem simple_adj_ne {U V : List Pt} {a b : Pt} (h : Simple (U ++ a :: b :: V)) : a ≠ b := by
  intro hab
  have hsub : List.Sublist (a :: b :: V) (U ++ a :: b :: V) := List.sublist_append_right U _
  have hnd := List.Nodup.sublist hsub h.2.1
  rw [List.nodup_cons] at hnd
  exact hnd.1 (by simp [hab])

theorem up_lo_rot {w : List ℕ} (hw : IsPolygon w) {a m : ℕ} (hm : m + 2 ≤ w.length) :
    upP w a m ++ loP w a m = (wpoly w).rotate a := by
  have hn : 0 < w.length := by have := hw.1; omega
  have hsplit : upP w a m ++ loP w a m = (List.range w.length).map (fun t => toPt (cv w a t)) := by
    conv_rhs => rw [show w.length = (m + 1) + (w.length - m - 1) by omega]
    simp only [upP, loP, List.range_add, List.map_append, List.map_map]
    rfl
  have hrot : (List.range w.length).map (fun t => toPt (cv w a t)) = (wpoly w).rotate a := by
    rw [wpoly_eq_vtx]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_rotate, List.length_map,
        List.length_range, cv]
      simp only [add_comm a i]
  exact hsplit.trans hrot

/-- the height of a point of the lower run is at most `p` -/
theorem lo_hz_lt {w : List ℕ} {a m : ℕ} {p : ℤ} (hlo : ∀ t, m < t → t < w.length → crd 2 (cv w a t) ≤ p)
    {x : Pt} (hx : x ∈ loP w a m) : hz x < (p : ℚ) + 1 := by
  obtain ⟨t, h1, h2, rfl⟩ := loP_mem hx
  rw [hz_cvP]
  have h := hlo t h1 h2
  have h' : ((crd 2 (cv w a t) : ℤ) : ℚ) ≤ (p : ℚ) := by exact_mod_cast h
  linarith

theorem lam0_simple {w : List ℕ} (hw : IsPolygon w) {a m : ℕ} {p : ℤ} (ha : a < w.length)
    (hm : m + 2 ≤ w.length) (hm1 : 1 ≤ m) (hA : crd 2 (cv w a 0) = p + 1)
    (hB : crd 2 (cv w a m) = p + 1) (hlo : ∀ t, m < t → t < w.length → crd 2 (cv w a t) ≤ p) :
    Simple (cvP w a 0 :: (cvP w a m :: loP w a m)) := by
  have hS0 : Simple (upP w a m ++ loP w a m) := by
    rw [up_lo_rot hw hm]; exact simple_rotate_iter (simple_wpoly hw) a
  obtain ⟨l, hl⟩ := upP_form (w := w) a hm1
  rw [hl] at hS0
  have hS2 : Simple (cvP w a 0 :: (l ++ cvP w a m :: loP w a m)) := by
    simpa [List.append_assoc] using hS0
  obtain ⟨-, hBarc⟩ := simple_arcs hS2
  have hAB : cvP w a 0 ≠ cvP w a m := fun h => (List.nodup_cons.1 hS2.2.1).1 (by simp [h])
  have hAr : ArcSimple (cvP w a 0 :: ([] ++ [cvP w a m])) := by
    refine ⟨by simp [hAB], ?_⟩
    intro e he e' he' hne
    simp only [List.nil_append, chain, List.mem_singleton] at he he'
    exact absurd (he.trans he'.symm) hne
  have hX : (1 : ℚ) * hz (cvP w a 0) = (p : ℚ) + 1 := by
    rw [one_mul, hz_cvP, hA]; push_cast; ring
  have hY : (1 : ℚ) * hz (cvP w a m) = (p : ℚ) + 1 := by
    rw [one_mul, hz_cvP, hB]; push_cast; ring
  have hr0 : loP w a m ≠ [] := by
    obtain ⟨lo1, h1⟩ := loP_cons a m hm
    rw [h1]; simp
  have hG := glue_simple (σ := 1) (t := (p : ℚ) + 1) (Or.inl rfl) (X := cvP w a 0)
    (Y := cvP w a m) (l := []) (r := loP w a m) hX hY (by simp)
    (fun x hx => by rw [one_mul]; exact lo_hz_lt hlo hx) (by simpa using hr0) hAr hBarc
  simpa using hG

theorem rot_one (x : Pt) (L : List Pt) : (x :: L).rotate 1 = L ++ [x] := by
  have h := List.rotate_append_length_eq [x] L
  simpa using h

theorem qprime {w : List ℕ} (hw : IsPolygon w) {a m : ℕ} {p : ℤ} (ha : a < w.length)
    (hm : m + 2 ≤ w.length) (hm1 : 1 ≤ m) (hA : crd 2 (cv w a 0) = p + 1)
    (hB : crd 2 (cv w a m) = p + 1) (hlo : ∀ t, m < t → t < w.length → crd 2 (cv w a t) ≤ p) :
    Simple (XP w a :: (cvP w a 0 :: (cvP w a m :: (YP w a m :: loP w a m)))) ∧
      Equiv (cvP w a 0 :: (cvP w a m :: loP w a m))
        (XP w a :: (cvP w a 0 :: (cvP w a m :: (YP w a m :: loP w a m)))) := by
  have hΛ := lam0_simple hw ha hm hm1 hA hB hlo
  obtain ⟨lo1, hL1⟩ := loP_cons a m hm
  obtain ⟨lo2, hL2⟩ := loP_snoc a m hm
  -- insert `YP` between `B` and the next vertex
  have hΛ1 : Simple ([cvP w a 0] ++ cvP w a m :: cvP w a (m + 1) :: lo1) := by
    rw [hL1] at hΛ; exact hΛ
  have hne_B : cvP w a m ≠ cvP w a (m + 1) := simple_adj_ne hΛ1
  have hY : YP w a m ∈ seg (cvP w a m) (cvP w a (m + 1)) := by
    unfold YP; exact mid_mem_seg _ _
  obtain ⟨hS1, eA⟩ := insert_inner hY (mid_ne_left hne_B) (mid_ne_right hne_B) hΛ1
  have eA' : Equiv (cvP w a 0 :: (cvP w a m :: loP w a m))
      (cvP w a 0 :: (cvP w a m :: YP w a m :: loP w a m)) := by
    rw [hL1]; simpa using eA
  have hS2 : Simple (cvP w a 0 :: (cvP w a m :: YP w a m :: loP w a m)) := by
    rw [hL1]; simpa using hS1
  -- rotate so that the last vertex `Vn1` comes first
  have hL2' : cvP w a 0 :: (cvP w a m :: YP w a m :: loP w a m)
      = (cvP w a 0 :: (cvP w a m :: YP w a m :: lo2)) ++ [cvP w a (w.length - 1)] := by
    rw [hL2]; simp
  have eR : Equiv (cvP w a 0 :: (cvP w a m :: YP w a m :: loP w a m))
      (cvP w a (w.length - 1) :: (cvP w a 0 :: (cvP w a m :: YP w a m :: lo2))) := by
    rw [hL2']
    have h := Equiv.rotate ((cvP w a 0 :: (cvP w a m :: YP w a m :: lo2)) ++ [cvP w a (w.length - 1)])
      (cvP w a 0 :: (cvP w a m :: YP w a m :: lo2)).length
    rw [List.rotate_append_length_eq] at h
    exact h
  have hSR : Simple (cvP w a (w.length - 1) :: (cvP w a 0 :: (cvP w a m :: YP w a m :: lo2))) := by
    have h := simple_rotate_iter (L := (cvP w a 0 :: (cvP w a m :: YP w a m :: lo2)) ++
      [cvP w a (w.length - 1)]) (by rw [← hL2']; exact hS2) (cvP w a 0 :: (cvP w a m :: YP w a m :: lo2)).length
    rw [List.rotate_append_length_eq] at h
    exact h
  -- insert `XP` between the last vertex and `A`
  have hne_A : cvP w a (w.length - 1) ≠ cvP w a 0 := simple_adj_ne (U := []) (by simpa using hSR)
  have hX : XP w a ∈ seg (cvP w a (w.length - 1)) (cvP w a 0) := by
    unfold XP; exact mid_mem_seg _ _
  obtain ⟨hS3, eC⟩ := insert_inner (U := []) hX (mid_ne_left hne_A) (mid_ne_right hne_A)
    (by simpa using hSR)
  have hS3' : Simple (cvP w a (w.length - 1) :: (XP w a :: (cvP w a 0 :: (cvP w a m :: YP w a m :: lo2)))) := by
    simpa using hS3
  have eC' : Equiv (cvP w a (w.length - 1) :: (cvP w a 0 :: (cvP w a m :: YP w a m :: lo2)))
      (cvP w a (w.length - 1) :: (XP w a :: (cvP w a 0 :: (cvP w a m :: YP w a m :: lo2)))) := by
    simpa using eC
  -- rotate back: the last vertex goes to the end
  have hSQ : Simple (XP w a :: (cvP w a 0 :: (cvP w a m :: (YP w a m :: loP w a m)))) := by
    have h := simple_rotate_iter hS3' 1
    rw [rot_one] at h
    rw [hL2]; simpa using h
  refine ⟨hSQ, ?_⟩
  have eF : Equiv (cvP w a (w.length - 1) :: (XP w a :: (cvP w a 0 :: (cvP w a m :: YP w a m :: lo2))))
      (XP w a :: (cvP w a 0 :: (cvP w a m :: (YP w a m :: loP w a m)))) := by
    have h := Equiv.rotate (cvP w a (w.length - 1) :: (XP w a :: (cvP w a 0 :: (cvP w a m :: YP w a m :: lo2)))) 1
    rw [rot_one] at h
    rw [hL2]
    simpa using h
  exact eA'.trans (eR.trans (eC'.trans eF))

/-- a horizontal vector is the displacement of a geodesic -/
theorem exists_ell_P (v : V3) (hz0 : v.z = 0) :
    ∃ i dx j dy, dx < 2 ∧ (dy = 2 ∨ dy = 3) ∧ usum (ell i dx j dy) = toPt v ∧
      ((i + j : ℕ) : ℤ) = |v.x| + |v.y| := by
  have hrep : ∀ (a d : ℕ), usum (List.replicate a d) = (a : ℚ) • upt d := by
    intro a d
    induction a with
    | zero => simp
    | succ a ih => rw [List.replicate_succ, usum_cons, ih]; push_cast; rw [add_smul, one_smul, add_comm]
  have hx : ∃ dx, dx < 2 ∧ ((v.x.natAbs : ℕ) : ℚ) • upt dx = ![(v.x : ℚ), 0, 0] := by
    rcases le_total 0 v.x with h | h
    · refine ⟨0, by omega, ?_⟩
      have : ((v.x.natAbs : ℕ) : ℚ) = v.x := by rw [Nat.cast_natAbs, abs_of_nonneg h]
      rw [this]; ext i; fin_cases i <;> simp [upt, toPt, unit]
    · refine ⟨1, by omega, ?_⟩
      have : ((v.x.natAbs : ℕ) : ℚ) = -v.x := by rw [Nat.cast_natAbs, abs_of_nonpos h]; push_cast; ring
      rw [this]; ext i; fin_cases i <;> simp [upt, toPt, unit]
  have hy : ∃ dy, (dy = 2 ∨ dy = 3) ∧ ((v.y.natAbs : ℕ) : ℚ) • upt dy = ![0, (v.y : ℚ), 0] := by
    rcases le_total 0 v.y with h | h
    · refine ⟨2, by omega, ?_⟩
      have : ((v.y.natAbs : ℕ) : ℚ) = v.y := by rw [Nat.cast_natAbs, abs_of_nonneg h]
      rw [this]; ext i; fin_cases i <;> simp [upt, toPt, unit]
    · refine ⟨3, by omega, ?_⟩
      have : ((v.y.natAbs : ℕ) : ℚ) = -v.y := by rw [Nat.cast_natAbs, abs_of_nonpos h]; push_cast; ring
      rw [this]; ext i; fin_cases i <;> simp [upt, toPt, unit]
  obtain ⟨dx, h1, h2⟩ := hx
  obtain ⟨dy, h3, h4⟩ := hy
  refine ⟨v.x.natAbs, dx, v.y.natAbs, dy, h1, h3, ?_, by push_cast; simp⟩
  unfold ell
  rw [usum_append, hrep, hrep, h2, h4]
  ext i; fin_cases i <;> simp [toPt, hz0]

theorem crd_two (v : V3) : crd 2 v = v.z := by simp [crd]

theorem lo_hz_half {w : List ℕ} {a m : ℕ} {p : ℤ}
    (hlo : ∀ t, m < t → t < w.length → crd 2 (cv w a t) ≤ p) {x : Pt} (hx : x ∈ loP w a m) :
    hz x < (p : ℚ) + 1 / 2 := by
  obtain ⟨t, h1, h2, rfl⟩ := loP_mem hx
  rw [hz_cvP]
  have h := hlo t h1 h2
  have h' : ((crd 2 (cv w a t) : ℤ) : ℚ) ≤ (p : ℚ) := by exact_mod_cast h
  linarith

theorem toPt_v_sub (A3 B3 : V3) (h : A3.z = B3.z) :
    toPt ⟨B3.x - A3.x, B3.y - A3.y, 0⟩ = toPt B3 - toPt A3 := by
  ext i
  fin_cases i <;> simp [toPt, h]

theorem data_equiv {w : List ℕ} (hw : IsPolygon w) {a m : ℕ} (ha : a < w.length)
    (hm : m + 2 ≤ w.length) :
    Simple (XP w a :: (upP w a m ++ YP w a m :: loP w a m)) ∧
      Equiv (XP w a :: (upP w a m ++ YP w a m :: loP w a m)) (wpoly w) := by
  have hn : 0 < w.length := by have := hw.1; omega
  have hsplit : upP w a m ++ loP w a m = (List.range w.length).map (fun t => toPt (cv w a t)) := by
    conv_rhs => rw [show w.length = (m + 1) + (w.length - m - 1) by omega]
    simp only [upP, loP, List.range_add, List.map_append, List.map_map]
    rfl
  have hrot : (List.range w.length).map (fun t => toPt (cv w a t)) = (wpoly w).rotate a := by
    rw [wpoly_eq_vtx]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_rotate, List.length_map,
        List.length_range, cv]
      simp only [add_comm a i]
  have hQ : Simple (wpoly w) := simple_wpoly hw
  have hrot' : upP w a m ++ loP w a m = (wpoly w).rotate a := hsplit.trans hrot
  have hS0 : Simple (upP w a m ++ loP w a m) := by
    rw [hrot']; exact simple_rotate_iter hQ a
  have e0 : Equiv (wpoly w) (upP w a m ++ loP w a m) := by
    rw [hrot']; exact Equiv.rotate _ a
  -- the four decompositions of the two arcs
  obtain ⟨up1, hA1⟩ : ∃ up1, upP w a m = up1 ++ [cvP w a m] :=
    ⟨(List.range m).map (cvP w a), by
      unfold upP; rw [List.range_succ, List.map_append]; simp⟩
  obtain ⟨upt, hA2⟩ : ∃ upt, upP w a m = cvP w a 0 :: upt :=
    ⟨(List.range m).map (fun t => cvP w a (t + 1)), by
      unfold upP; rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl⟩
  obtain ⟨lo1, hB1⟩ : ∃ lo1, loP w a m = cvP w a (m + 1) :: lo1 := by
    have hpos : w.length - m - 1 = (w.length - m - 2) + 1 := by omega
    refine ⟨(List.range (w.length - m - 2)).map (fun t => cvP w a (m + 1 + (t + 1))), ?_⟩
    unfold loP
    rw [hpos, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  obtain ⟨lo2, hB2⟩ : ∃ lo2, loP w a m = lo2 ++ [cvP w a (w.length - 1)] := by
    have hpos : w.length - m - 1 = (w.length - m - 2) + 1 := by omega
    refine ⟨(List.range (w.length - m - 2)).map (fun t => cvP w a (m + 1 + t)), ?_⟩
    unfold loP
    rw [hpos, List.range_succ, List.map_append]
    congr 1
    simp only [List.map_cons, List.map_nil]
    congr 2
    omega
  have hAB : upP w a m ++ loP w a m = up1 ++ cvP w a m :: cvP w a (m + 1) :: lo1 := by
    rw [hA1, hB1]; simp
  have hBA : loP w a m ++ upP w a m = lo2 ++ cvP w a (w.length - 1) :: cvP w a 0 :: upt := by
    rw [hB2, hA2]; simp
  -- step 1: the midpoint YP between the arcs
  have hne1 : cvP w a m ≠ cvP w a (m + 1) := by
    apply simple_adj_ne (U := up1) (V := lo1)
    rw [← hAB]; exact hS0
  have hS1 : Simple (up1 ++ cvP w a m :: cvP w a (m + 1) :: lo1) := by
    rw [← hAB]; exact hS0
  obtain ⟨hS2, e2⟩ := insert_inner (mid_mem_seg (cvP w a m) (cvP w a (m + 1)))
    (mid_ne_left hne1) (mid_ne_right hne1) hS1
  have hT1 : up1 ++ cvP w a m :: YP w a m :: cvP w a (m + 1) :: lo1 =
      upP w a m ++ YP w a m :: loP w a m := by
    rw [hA1, hB1]; simp
  have hS2' : Simple (upP w a m ++ YP w a m :: loP w a m) := by
    rw [← hT1]; exact hS2
  have e2' : Equiv (upP w a m ++ loP w a m) (upP w a m ++ YP w a m :: loP w a m) := by
    rw [hAB, ← hT1]; exact e2
  -- step 2: rotate so that the arcs are swapped
  have e3 : Equiv (upP w a m ++ YP w a m :: loP w a m)
      (YP w a m :: loP w a m ++ upP w a m) := by
    have h := Equiv.rotate (upP w a m ++ YP w a m :: loP w a m) (upP w a m).length
    rw [List.rotate_append_length_eq] at h
    exact h
  have hS3 : Simple (YP w a m :: loP w a m ++ upP w a m) := by
    have h := simple_rotate_iter hS2' (upP w a m).length
    rw [List.rotate_append_length_eq] at h
    exact h
  -- step 3: the midpoint XP between the two ends of the polygon
  have hBA' : YP w a m :: loP w a m ++ upP w a m =
      (YP w a m :: lo2) ++ cvP w a (w.length - 1) :: cvP w a 0 :: upt := by
    rw [hB2, hA2]; simp
  have hS4 : Simple ((YP w a m :: lo2) ++ cvP w a (w.length - 1) :: cvP w a 0 :: upt) := by
    rw [← hBA']; exact hS3
  have hne2 : cvP w a (w.length - 1) ≠ cvP w a 0 := simple_adj_ne hS4
  obtain ⟨hS5, e5⟩ := insert_inner (a := cvP w a (w.length - 1)) (b := cvP w a 0)
    (c := XP w a) (by unfold XP; exact mid_mem_seg _ _) (mid_ne_left hne2) (mid_ne_right hne2) hS4
  have hBX : (YP w a m :: loP w a m) ++ (XP w a :: upP w a m) =
      (YP w a m :: lo2) ++ cvP w a (w.length - 1) :: XP w a :: cvP w a 0 :: upt := by
    rw [hB2, hA2]; simp
  have hSX : Simple ((YP w a m :: loP w a m) ++ (XP w a :: upP w a m)) := by
    rw [hBX]; exact hS5
  have e4 : Equiv (YP w a m :: loP w a m ++ upP w a m)
      ((YP w a m :: loP w a m) ++ (XP w a :: upP w a m)) := by
    rw [hBA', hBX]; exact e5
  have e6 : Equiv ((YP w a m :: loP w a m) ++ (XP w a :: upP w a m))
      (XP w a :: (upP w a m ++ YP w a m :: loP w a m)) := by
    have h := Equiv.rotate ((YP w a m :: loP w a m) ++ (XP w a :: upP w a m)) (YP w a m :: loP w a m).length
    rw [List.rotate_append_length_eq] at h
    simpa using h
  have hS6 : Simple (XP w a :: (upP w a m ++ YP w a m :: loP w a m)) := by
    have h := simple_rotate_iter hSX (YP w a m :: loP w a m).length
    rw [List.rotate_append_length_eq] at h
    simpa using h
  refine ⟨hS6, ?_⟩
  exact (e0.trans (e2'.trans (e3.trans (e4.trans e6)))).symm


/-! ## The core: a trivial upper side gives a shorter word (uses Sweep and Geodesic) -/

/-- Prime.lean, step 5.  Axis z, level p, upper run a..a+m (heights p+1 at the ends, at least p+2 inside).
    If the upper arc is trivial (as a polygon: `XP :: up ++ YP :: lo` is equivalent to `X :: Y :: lo`), then
    the shortest word can be replaced by a shorter one of the same knot type: contradiction. -/
theorem v3_eq (u v : V3) (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp_all

theorem isAffInj_add_P (t : Pt) : IsAffInj (· + t) :=
  ⟨LinearMap.id, t, Function.injective_id, fun _ => rfl⟩

theorem core_up (hS : SweepStmt) (hG : GeodesicStmt) {P : List Pt} {w : List ℕ} (hw : Shortest P w)
    {a m : ℕ} {p : ℤ} (ha : a < w.length) (hm : m + 2 ≤ w.length)
    (hA : crd 2 (cv w a 0) = p + 1) (hB : crd 2 (cv w a m) = p + 1)
    (hup : ∀ t, t ≤ m → p + 1 ≤ crd 2 (cv w a t))
    (hlo : ∀ t, m < t → t < w.length → crd 2 (cv w a t) ≤ p)
    (hhigh : ∃ t, t ≤ m ∧ p + 2 ≤ crd 2 (cv w a t))
    (hT : Equiv (XP w a :: (upP w a m ++ YP w a m :: loP w a m)) (XP w a :: YP w a m :: loP w a m)) :
    False := by
  obtain ⟨hK, hmin⟩ := hw
  obtain ⟨hpoly, f, hf, hequiv⟩ := hK
  have hdist := arc_len hpoly a m p hB hA hhigh
  have hd0 : 0 ≤ dist1 (cv w a m) (cv w a 0) := by unfold dist1; positivity
  have hm1 : 1 ≤ m := by omega
  have hQW := (data_equiv hpoly ha hm).2
  have hΛ := lam0_simple hpoly ha hm hm1 hA hB hlo
  have hAB : cvP w a 0 ≠ cvP w a m := fun h => (List.nodup_cons.1 hΛ.2.1).1 (by simp [h])
  -- heights of the two neighbours of the arc, and of the crossing points
  have hz0 : (cv w a 0).z = p + 1 := by rw [← crd_two]; exact hA
  have hzm : (cv w a m).z = p + 1 := by rw [← crd_two]; exact hB
  have hVn1 : crd 2 (cv w a (w.length - 1)) = p := by
    have hc := cv_step hpoly a (w.length - 1)
    have hwrap : cv w a (w.length - 1 + 1) = cv w a 0 := by
      unfold cv
      rw [show w.length - 1 + 1 = w.length by omega, Nat.add_mod_right]
      simp
    rw [hwrap] at hc
    have hl := hlo (w.length - 1) (by omega) (by omega)
    have h3 := abs_le.1 ((dist1_z (cv w a 0) (cv w a (w.length - 1))).trans hc)
    rw [crd_two]
    rw [crd_two] at hl
    omega
  have hVm1 : crd 2 (cv w a (m + 1)) = p := by
    have hc := cv_step hpoly a m
    have hl := hlo (m + 1) (by omega) (by omega)
    have h3 := abs_le.1 ((dist1_z (cv w a (m + 1)) (cv w a m)).trans hc)
    rw [crd_two]
    rw [crd_two] at hl
    omega
  have hzA : hz (cvP w a 0) = (p : ℚ) + 1 := by rw [hz_cvP, hA]; push_cast; ring
  have hzB : hz (cvP w a m) = (p : ℚ) + 1 := by rw [hz_cvP, hB]; push_cast; ring
  have hzX : hz (XP w a) = (p : ℚ) + 1 / 2 := by
    unfold XP; rw [hz_mid, hzA, hz_cvP, hVn1]; push_cast; ring
  have hzY : hz (YP w a m) = (p : ℚ) + 1 / 2 := by
    unfold YP; rw [hz_mid, hzB, hz_cvP, hVm1]; push_cast; ring
  -- the Sweep polygon and its equivalence with the straightened arc
  obtain ⟨hQ'S, eQ'⟩ := qprime hpoly ha hm hm1 hA hB hlo
  have hR : loP w a m ≠ [] := by
    obtain ⟨lo1, h1⟩ := loP_cons a m hm
    rw [h1]; simp
  have hPw1 : List.Pairwise (fun x y => hz x < hz y) [XP w a, cvP w a 0] := by
    refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
    intro b hb
    rw [List.mem_singleton] at hb
    subst hb
    show hz (XP w a) < hz (cvP w a 0)
    rw [hzX, hzA]; linarith
  have hPw2 : List.Pairwise (fun x y => hz y < hz x) [cvP w a m, YP w a m] := by
    refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
    intro b hb
    rw [List.mem_singleton] at hb
    subst hb
    show hz (YP w a m) < hz (cvP w a m)
    rw [hzY, hzB]; linarith
  have hSw := hS (XP w a) (YP w a m) [cvP w a 0] [cvP w a m] (loP w a m)
    (by simpa using hQ'S) hR (hzX.trans hzY.symm)
    (fun x hx => by rw [hzX]; exact lo_hz_half hlo hx) hPw1 hPw2
  have eXY : Equiv (XP w a :: (cvP w a 0 :: (cvP w a m :: (YP w a m :: loP w a m))))
      (XP w a :: YP w a m :: loP w a m) := by
    simpa using hSw.2
  have hΛeq : Equiv (cvP w a 0 :: (cvP w a m :: loP w a m)) (wpoly w) :=
    eQ'.trans (eXY.trans (hT.symm.trans hQW))
  have hA0 : cvP w a 0 = toPt (vtx w (a % w.length)) := by simp [cvP, cv]
  have hB0 : cvP w a m = toPt (vtx w ((a + m) % w.length)) := rfl
  have hn : 0 < w.length := by have := hpoly.1; omega
  have hur : usum (dirsFrom w (a + m) (w.length - m)) = cvP w a 0 - cvP w a m := by
    have h := walk_vtx hpoly (a + m) (w.length - m)
    rw [show a + m + (w.length - m) = a + w.length by omega, Nat.add_mod_right] at h
    rw [hA0, hB0, h]
    abel
  have hvsub : toPt ⟨(cv w a m).x - (cv w a 0).x, (cv w a m).y - (cv w a 0).y, 0⟩
      = cvP w a m - cvP w a 0 := by
    have hzeq : (cv w a m).z = (cv w a 0).z := by rw [crd_two] at hA hB; omega
    have := toPt_v_sub (cv w a 0) (cv w a m) (by rw [crd_two] at hA hB; omega)
    exact this
  obtain ⟨i, dx, j, dy, hdx, hdy, husum, hlen⟩ :=
    exists_ell_P ⟨(cv w a m).x - (cv w a 0).x, (cv w a m).y - (cv w a 0).y, 0⟩ rfl
  have hUE : usum (ell i dx j dy) = cvP w a m - cvP w a 0 := husum.trans hvsub
  have hsum : usum (ell i dx j dy) + usum (dirsFrom w (a + m) (w.length - m)) = 0 := by
    rw [hUE, hur]; abel
  have hdist' : ((i + j : ℕ) : ℤ) ≤ (m : ℤ) - 2 := by
    have hz' : (cv w a m).z - (cv w a 0).z = 0 := by rw [crd_two] at hA hB; omega
    unfold dist1 at hdist
    simp only [hz', abs_zero, add_zero] at hdist
    simp only at hlen
    omega
  have h1 : 1 ≤ i + j := by
    by_contra hc
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    have h0 : usum (ell 0 dx 0 dy) = 0 := by simp [ell, usum]
    rw [hUE] at h0
    exact hAB (sub_eq_zero.1 h0).symm
  have h2 : 2 ≤ (dirsFrom w (a + m) (w.length - m)).length := by
    simp [dirsFrom]; omega
  have hd6 : ∀ d ∈ dirsFrom w (a + m) (w.length - m), d < 6 := by
    intro d hd
    unfold dirsFrom at hd
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hd
    exact dir_lt hpoly.2.1 _
  have hloNd : (cvP w a m :: loP w a m).Nodup := (List.nodup_cons.1 hΛ.2.1).2
  have hnd : (ptwalk (usum (ell i dx j dy)) (dirsFrom w (a + m) (w.length - m))).Nodup := by
    rw [hUE, sub_eq_add_neg, ptwalk_translate, pts_eq (w := w) a m hm hpoly]
    exact List.Nodup.map (add_left_injective _) hloNd
  have htail : ∀ x ∈ (ptwalk (usum (ell i dx j dy)) (dirsFrom w (a + m) (w.length - m))).tail,
      hz x < 0 := by
    rw [hUE, sub_eq_add_neg, ptwalk_translate, pts_eq (w := w) a m hm hpoly]
    intro x hx
    simp only [List.map_cons, List.tail_cons] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have hyz := lo_hz_half hlo hy
    have hzneg : hz (y + -cvP w a 0) = hz y - hz (cvP w a 0) := by
      simp [hz, sub_eq_add_neg]
    rw [hzneg, hzA]
    linarith
  have hG2 := hG i dx j dy (dirsFrom w (a + m) (w.length - m)) hdx hdy h1 h2 hd6 hsum hnd htail
  have hEq0 : (0 : Pt) :: ptwalk (usum (ell i dx j dy)) (dirsFrom w (a + m) (w.length - m)) =
      (cvP w a 0 :: (cvP w a m :: loP w a m)).map (· + -cvP w a 0) := by
    rw [hUE, sub_eq_add_neg, ptwalk_translate, pts_eq (w := w) a m hm hpoly]
    simp
  have hG3 := hG2.2
  rw [hEq0] at hG3
  have hEqW : Equiv (wpoly (ell i dx j dy ++ dirsFrom w (a + m) (w.length - m)))
      ((wpoly w).map (· + -cvP w a 0)) :=
    hG3.trans (Equiv.map (isAffInj_add_P _) hΛeq)
  have hKT : KnotType P (ell i dx j dy ++ dirsFrom w (a + m) (w.length - m)) := by
    unfold KnotType
    refine ⟨hG2.1, f, hf, ?_⟩
    exact hEqW.trans ((Equiv.map (isAffInj_add_P _) hequiv).trans
      (Equiv.translate (P.map (symMat f)) (-cvP w a 0)).symm)
  have hle := hmin _ hKT
  simp only [List.length_append, dirsFrom, List.length_map, List.length_range, ell,
    List.length_replicate] at hle
  omega

/-! ## Helpers for the lower case and the other axes: letter symmetries -/

/-- letter map exchanging the axes x and z -/
def symX (d : ℕ) : ℕ := if d = 0 then 4 else if d = 1 then 5 else if d = 4 then 0 else if d = 5 then 1 else d

/-- letter map exchanging the axes y and z -/
def symY (d : ℕ) : ℕ := if d = 2 then 4 else if d = 3 then 5 else if d = 4 then 2 else if d = 5 then 3 else d

theorem isSymSymX : IsSym symX := by
  unfold IsSym
  refine ⟨fun d hd => ?_, fun a b ha hb h => ?_, fun d hd => ?_⟩
  · interval_cases d <;> simp [symX]
  · interval_cases a <;> interval_cases b <;> simp_all [symX]
  · interval_cases d <;> simp [symX, rev]

theorem isSymSymY : IsSym symY := by
  unfold IsSym
  refine ⟨fun d hd => ?_, fun a b ha hb h => ?_, fun d hd => ?_⟩
  · interval_cases d <;> simp [symY]
  · interval_cases a <;> interval_cases b <;> simp_all [symY]
  · interval_cases d <;> simp [symY, rev]

theorem toPtZ2 (v : V3) : toPt v 2 = (v.z : ℚ) := by simp [toPt]
theorem toPtX0 (v : V3) : toPt v 0 = (v.x : ℚ) := by simp [toPt]
theorem toPtY1 (v : V3) : toPt v 1 = (v.y : ℚ) := by simp [toPt]

theorem symMatSymXZ (x : Pt) : symMat symX x 2 = x 0 := by
  simp [symMat, upt, toPt, unit, symX]

theorem symMatSymYZ (x : Pt) : symMat symY x 2 = x 1 := by
  simp [symMat, upt, toPt, unit, symY]

theorem symMatMid (f : ℕ → ℕ) (x y : Pt) : symMat f (mid x y) = mid (symMat f x) (symMat f y) := by
  unfold mid; rw [symMat_smul, symMat_add]

/-- the word of the letters mapped by a symmetry: its vertices are the images -/
theorem vtxGmap {g : ℕ → ℕ} (hg : IsSym g) {w : List ℕ} (hw : IsPolygon w) {i : ℕ}
    (hi : i ≤ w.length) : toPt (vtx (w.map g) i) = symMat g (toPt (vtx w i)) := by
  rw [toPt_vtx (w.map g) i (by simpa using hi), toPt_vtx w i hi, ← List.map_take, usum_map hg]
  exact fun d hd => hw.2.1 d (List.mem_of_mem_take hd)

theorem cvMod (L : List ℕ) (a t : ℕ) : cv L (a % L.length) t = cv L a t := by
  unfold cv; rw [Nat.mod_add_mod]

theorem cvAdd (L : List ℕ) (a s t : ℕ) : cv L (a + s) t = cv L a (s + t) := by
  unfold cv; rw [show a + s + t = a + (s + t) by omega]

theorem cvWrap (L : List ℕ) (a s : ℕ) : cv L a (s + L.length) = cv L a s := by
  unfold cv
  rw [show a + (s + L.length) = (a + s) + L.length by omega, Nat.add_mod_right]

theorem cvPWrap (L : List ℕ) (a s : ℕ) : cvP L a (s + L.length) = cvP L a s := by
  unfold cvP; rw [cvWrap]

theorem cvSurj {w : List ℕ} {a : ℕ} (ha : a < w.length) {s : ℕ} (hs : s < w.length) :
    ∃ r, r < w.length ∧ cv w a r = vtx w s := by
  refine ⟨(s + (w.length - a)) % w.length, Nat.mod_lt _ (by omega), ?_⟩
  unfold cv
  congr 1
  rw [Nat.add_mod_mod, show a + (s + (w.length - a)) = s + w.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hs]

theorem symCv {g : ℕ → ℕ} (hg : IsSym g) {w : List ℕ} (hw : IsPolygon w) (b t : ℕ) :
    toPt (cv (w.map g) b t) = symMat g (toPt (cv w b t)) := by
  unfold cv
  rw [List.length_map]
  exact vtxGmap hg hw (Nat.le_of_lt (Nat.mod_lt _ (by have := hw.1; omega)))

theorem crd2SymX {w : List ℕ} (hw : IsPolygon w) {i : ℕ} (hi : i ≤ w.length) :
    crd 2 (vtx (w.map symX) i) = crd 0 (vtx w i) := by
  have e := congrArg (fun x : Pt => x 2) (vtxGmap isSymSymX hw hi)
  simp only [symMatSymXZ, toPtZ2, toPtX0] at e
  simp [crd]
  exact_mod_cast e

theorem crd2SymY {w : List ℕ} (hw : IsPolygon w) {i : ℕ} (hi : i ≤ w.length) :
    crd 2 (vtx (w.map symY) i) = crd 1 (vtx w i) := by
  have e := congrArg (fun x : Pt => x 2) (vtxGmap isSymSymY hw hi)
  simp only [symMatSymYZ, toPtZ2, toPtY1] at e
  simp [crd]
  exact_mod_cast e

theorem crd2Zflip {w : List ℕ} (hw : IsPolygon w) {i : ℕ} (hi : i ≤ w.length) :
    crd 2 (vtx (w.map zflip) i) = - crd 2 (vtx w i) := by
  have e := congrArg (fun x : Pt => x 2) (vtxGmap isSym_zflip hw hi)
  simp only [symMat_zflip, mirror, toPtZ2] at e
  simp [crd] at e ⊢
  exact_mod_cast e

theorem crd2CvZflip {w : List ℕ} (hw : IsPolygon w) (b t : ℕ) :
    crd 2 (cv (w.map zflip) b t) = - crd 2 (cv w b t) := by
  unfold cv
  rw [List.length_map]
  exact crd2Zflip hw (Nat.le_of_lt (Nat.mod_lt _ (by have := hw.1; omega)))

theorem crossCountCongr {w w' : List ℕ} {A A' : ℕ} {p : ℤ} (hlen : w'.length = w.length)
    (h : ∀ i, i ≤ w.length → crd A' (vtx w' i) = crd A (vtx w i)) :
    crossCount w' A' p = crossCount w A p := by
  unfold crossCount
  rw [hlen]
  congr 1
  apply List.filter_congr
  intro t ht
  rw [List.mem_range] at ht
  rw [h t (by omega), h (t + 1) (by omega)]

theorem shortestMap {P : List Pt} {w : List ℕ} (g : ℕ → ℕ) (hg : IsSym g) (hw : Shortest P w) :
    Shortest P (w.map g) := by
  obtain ⟨hK, hmin⟩ := hw
  unfold Shortest
  refine ⟨(knotClass P).sym g w hg hK, fun v hv => ?_⟩
  rw [List.length_map]
  exact hmin v hv

/-- the two heights next to the arc of a run -/
theorem crdNextLow {w : List ℕ} (hw : IsPolygon w) {a m : ℕ} {p : ℤ} (hm : m + 2 ≤ w.length)
    (hB : crd 2 (cv w a m) = p + 1) (hlo : ∀ t, m < t → t < w.length → crd 2 (cv w a t) ≤ p) :
    crd 2 (cv w a (m + 1)) = p := by
  have hc := cv_step hw a m
  have hl := hlo (m + 1) (by omega) (by omega)
  have h3 := abs_le.1 ((dist1_z (cv w a (m + 1)) (cv w a m)).trans hc)
  rw [crd_two] at hB ⊢
  rw [crd_two] at hl
  omega

theorem crdPrevLow {w : List ℕ} (hw : IsPolygon w) {a m : ℕ} {p : ℤ} (ha : a < w.length)
    (hm : m + 2 ≤ w.length) (hA : crd 2 (cv w a 0) = p + 1)
    (hlo : ∀ t, m < t → t < w.length → crd 2 (cv w a t) ≤ p) :
    crd 2 (cv w a (w.length - 1)) = p := by
  have hc := cv_step hw a (w.length - 1)
  have e : cv w a (w.length - 1 + 1) = cv w a 0 := by
    rw [show w.length - 1 + 1 = 0 + w.length by omega, cvWrap]
  rw [e] at hc
  have hl := hlo (w.length - 1) (by omega) (by omega)
  have h3 := abs_le.1 ((dist1_z (cv w a 0) (cv w a (w.length - 1))).trans hc)
  rw [crd_two] at hA ⊢
  rw [crd_two] at hl
  omega

theorem hzXPval {w : List ℕ} {a : ℕ} {p : ℤ} (hA : crd 2 (cv w a 0) = p + 1)
    (hV : crd 2 (cv w a (w.length - 1)) = p) : hz (XP w a) = (p : ℚ) + 1 / 2 := by
  unfold XP
  rw [hz_mid, hz_cvP, hz_cvP, hA, hV]
  push_cast; ring

theorem hzYPval {w : List ℕ} {a m : ℕ} {p : ℤ} (hB : crd 2 (cv w a m) = p + 1)
    (hV : crd 2 (cv w a (m + 1)) = p) : hz (YP w a m) = (p : ℚ) + 1 / 2 := by
  unfold YP
  rw [hz_mid, hz_cvP, hz_cvP, hB, hV]
  push_cast; ring

theorem hupZ {w : List ℕ} {a m : ℕ} {p : ℤ} (hup : ∀ t, t ≤ m → p + 1 ≤ crd 2 (cv w a t)) :
    ∀ x ∈ upP w a m, (p : ℚ) + 1 / 2 < hz x := by
  intro x hx
  unfold upP at hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_range] at ht
  rw [hz_cvP]
  have h' : ((p : ℚ) + 1) ≤ ((crd 2 (cv w a t) : ℤ) : ℚ) := by exact_mod_cast hup t (by omega)
  linarith

/-- the lower case: the lower run, mirrored by `zflip`, is an upper run -/
theorem core_low (hS : SweepStmt) (hG : GeodesicStmt) {P : List Pt} {w : List ℕ} (hw : Shortest P w)
    {a m : ℕ} {p : ℤ} (ha : a < w.length) (hm : m + 2 ≤ w.length)
    (hA : crd 2 (cv w a 0) = p + 1) (hB : crd 2 (cv w a m) = p + 1)
    (hup : ∀ t, t ≤ m → p + 1 ≤ crd 2 (cv w a t))
    (hlo : ∀ t, m < t → t < w.length → crd 2 (cv w a t) ≤ p)
    (hV1 : crd 2 (cv w a (m + 1)) = p) (hV2 : crd 2 (cv w a (w.length - 1)) = p)
    (h1 : ∃ s, s < w.length ∧ crd 2 (vtx w s) < p)
    (hL : Equiv (YP w a m :: (loP w a m ++ XP w a :: upP w a m)) (YP w a m :: XP w a :: upP w a m)) :
    False := by
  have hpoly : IsPolygon w := hw.1.1
  have hwm : Shortest P (w.map zflip) := shortestMap zflip isSym_zflip hw
  obtain ⟨a', ha'def⟩ : ∃ a', a' = (a + (m + 1)) % w.length := ⟨_, rfl⟩
  have ha' : a' < w.length := by rw [ha'def]; exact Nat.mod_lt _ (by omega)
  have hlen : (w.map zflip).length = w.length := by simp
  have ha'' : a' < (w.map zflip).length := by rw [hlen]; exact ha'
  have hcv1 : ∀ t, cv (w.map zflip) a' t = cv (w.map zflip) (a + (m + 1)) t := by
    intro t
    rw [ha'def]
    have := cvMod (w.map zflip) (a + (m + 1)) t
    rw [hlen] at this
    exact this
  have hcP : ∀ t, cvP (w.map zflip) a' t = symMat zflip (cvP w a (m + 1 + t)) := by
    intro t
    unfold cvP
    rw [hcv1 t, symCv isSym_zflip hpoly, cvAdd w a (m + 1) t]
  have hkey : ∀ t, crd 2 (cv (w.map zflip) a' t) = - crd 2 (cv w a (m + 1 + t)) := by
    intro t
    rw [crd2CvZflip hpoly, ha'def, cvMod w, cvAdd]
  have hA' : crd 2 (cv (w.map zflip) a' 0) = -p - 1 + 1 := by
    rw [hkey 0, Nat.add_zero, hV1]; ring
  have hB' : crd 2 (cv (w.map zflip) a' (w.length - m - 2)) = -p - 1 + 1 := by
    rw [hkey, show m + 1 + (w.length - m - 2) = w.length - 1 by omega, hV2]; ring
  have hup' : ∀ t, t ≤ w.length - m - 2 → -p - 1 + 1 ≤ crd 2 (cv (w.map zflip) a' t) := by
    intro t ht
    rw [hkey t]
    have := hlo (m + 1 + t) (by omega) (by omega)
    omega
  have hlo' : ∀ t, w.length - m - 2 < t → t < (w.map zflip).length →
      crd 2 (cv (w.map zflip) a' t) ≤ -p - 1 := by
    intro t ht1 ht2
    rw [hlen] at ht2
    rw [hkey t]
    have hwrap : cv w a (m + 1 + t) = cv w a (m + 1 + t - w.length) := by
      rw [← cvWrap w a (m + 1 + t - w.length)]
      congr 1
      omega
    rw [hwrap]
    have := hup (m + 1 + t - w.length) (by omega)
    omega
  have hhigh' : ∃ t, t ≤ w.length - m - 2 ∧ -p - 1 + 2 ≤ crd 2 (cv (w.map zflip) a' t) := by
    obtain ⟨s, hs, hsv⟩ := h1
    obtain ⟨r, hr, hcv⟩ := cvSurj ha hs
    have hrm : m < r := by
      by_contra hc'
      push_neg at hc'
      have := hup r hc'
      rw [hcv] at this
      omega
    refine ⟨r - (m + 1), by omega, ?_⟩
    rw [hkey, show m + 1 + (r - (m + 1)) = r by omega, hcv]
    omega
  have eX : XP (w.map zflip) a' = symMat zflip (YP w a m) := by
    simp only [XP, YP, List.length_map]
    rw [hcP, hcP, show m + 1 + (w.length - 1) = m + w.length by omega, cvPWrap, Nat.add_zero,
      symMatMid]
  have eY : YP (w.map zflip) a' (w.length - m - 2) = symMat zflip (XP w a) := by
    simp only [XP, YP, List.length_map]
    rw [hcP, hcP, show m + 1 + (w.length - m - 2) = w.length - 1 by omega,
      show m + 1 + (w.length - m - 2 + 1) = 0 + w.length by omega, cvPWrap, symMatMid]
  have eU : upP (w.map zflip) a' (w.length - m - 2) = (loP w a m).map (symMat zflip) := by
    simp only [upP, loP, List.length_map]
    rw [show w.length - m - 2 + 1 = w.length - m - 1 by omega, List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply]
    exact hcP t
  have eL : loP (w.map zflip) a' (w.length - m - 2) = (upP w a m).map (symMat zflip) := by
    simp only [upP, loP, List.length_map]
    rw [show w.length - (w.length - m - 2) - 1 = m + 1 by omega, List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply]
    rw [hcP, show m + 1 + (w.length - m - 2 + 1 + t) = t + w.length by omega, cvPWrap]
  have hT' : Equiv (XP (w.map zflip) a' :: (upP (w.map zflip) a' (w.length - m - 2) ++
      YP (w.map zflip) a' (w.length - m - 2) :: loP (w.map zflip) a' (w.length - m - 2)))
      (XP (w.map zflip) a' :: YP (w.map zflip) a' (w.length - m - 2) ::
        loP (w.map zflip) a' (w.length - m - 2)) := by
    rw [eX, eY, eU, eL]
    have h2 := Equiv.map (isAffInj_symMat isSym_zflip) hL
    simpa only [List.map_cons, List.map_append] using h2
  have hm' : (w.length - m - 2) + 2 ≤ (w.map zflip).length := by rw [hlen]; omega
  exact core_up hS hG hwm (a := a') (m := w.length - m - 2) (p := -p - 1) ha'' hm' hA' hB' hup'
    hlo' hhigh' hT'

/-- Lemma 3 for the axis z: the upper run, its arc is trivial by `PlanePrime` and the lower
case is the mirror image -/
theorem z_case (hS : SweepStmt) (hG : GeodesicStmt) (hR : RunsStmt) {P : List Pt} (hP : PlanePrime P)
    {w : List ℕ} (hw : Shortest P w) {p : ℤ}
    (h1 : ∃ t, t < w.length ∧ crd 2 (vtx w t) < p) (h2 : ∃ t, t < w.length ∧ p + 1 < crd 2 (vtx w t))
    (hc : crossCount w 2 p < 4) : False := by
  have hpoly : IsPolygon w := hw.1.1
  obtain ⟨f, hf, hequiv⟩ : ∃ f, IsSym f ∧ Equiv (wpoly w) (P.map (symMat f)) := hw.1.2
  have hex1 : ∃ t, t < w.length ∧ crd 2 (vtx w t) ≤ p := by
    obtain ⟨t, ht, h⟩ := h1
    exact ⟨t, ht, by omega⟩
  have hex2 : ∃ t, t < w.length ∧ p + 1 ≤ crd 2 (vtx w t) := by
    obtain ⟨t, ht, h⟩ := h2
    exact ⟨t, ht, by omega⟩
  obtain ⟨-, ⟨a, m, ha, hm, hA, hB, hiff⟩, -⟩ := hR w hpoly 2 p (by norm_num) hex1 hex2 hc
  have hup : ∀ t, t ≤ m → p + 1 ≤ crd 2 (cv w a t) := fun t ht => (hiff t (by omega)).2 ht
  have hlo : ∀ t, m < t → t < w.length → crd 2 (cv w a t) ≤ p := by
    intro t ht1 ht2
    have h3 : ¬ (p + 1 ≤ crd 2 (cv w a t)) := fun h => by
      have := (hiff t ht2).1 h
      omega
    omega
  have hhigh : ∃ t, t ≤ m ∧ p + 2 ≤ crd 2 (cv w a t) := by
    obtain ⟨s, hs, hsv⟩ := h2
    obtain ⟨r, hr, hcv⟩ := cvSurj ha hs
    refine ⟨r, ?_, ?_⟩
    · by_contra hc'
      push_neg at hc'
      have := hlo r hc' hr
      rw [hcv] at this
      omega
    · rw [hcv]; omega
  have hV1 := crdNextLow hpoly hm hB hlo
  have hV2 := crdPrevLow hpoly ha hm hA hlo
  have hX := hzXPval hA hV2
  have hY := hzYPval hB hV1
  have hup_z := hupZ hup
  have hlo_z : ∀ x ∈ loP w a m, hz x < (p : ℚ) + 1 / 2 := fun x hx => lo_hz_half hlo hx
  have hne1 : upP w a m ≠ [] := by simp [upP]
  have hne2 : loP w a m ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp [loP] at this
    omega
  have hsimple := (data_equiv hpoly ha hm).1
  have hEq : Equiv (XP w a :: (upP w a m ++ YP w a m :: loP w a m)) (P.map (symMat f)) :=
    (data_equiv hpoly ha hm).2.trans hequiv
  rcases hP f hf (XP w a) (YP w a m) (upP w a m) (loP w a m) ((p : ℚ) + 1 / 2) hsimple hEq hne1
    hne2 hX hY hup_z hlo_z with hT1 | hT2
  · have hTq := arc_equiv (σ := 1) (t := (p : ℚ) + 1 / 2) (Or.inl rfl) (X := XP w a)
      (Y := YP w a m) (l := upP w a m) (r := loP w a m) (by rw [one_mul]; exact hX)
      (by rw [one_mul]; exact hY) (fun x hx => by rw [one_mul]; exact (hup_z x hx).le)
      (fun x hx => by rw [one_mul]; exact hlo_z x hx) hne1 hne2 hsimple hT1
    exact core_up hS hG hw ha hm hA hB hup hlo hhigh hTq
  · have hSL : Simple (YP w a m :: (loP w a m ++ XP w a :: upP w a m)) := by
      have hrot := simple_rotate_iter hsimple (XP w a :: upP w a m).length
      have e : (XP w a :: (upP w a m ++ YP w a m :: loP w a m)).rotate
          (XP w a :: upP w a m).length = YP w a m :: (loP w a m ++ XP w a :: upP w a m) := by
        have e0 : XP w a :: (upP w a m ++ YP w a m :: loP w a m)
            = (XP w a :: upP w a m) ++ (YP w a m :: loP w a m) := by simp
        rw [e0, List.rotate_append_length_eq]
        simp
      rw [e] at hrot
      exact hrot
    have hL := arc_equiv (σ := -1) (t := -((p : ℚ) + 1 / 2)) (Or.inr rfl) (X := YP w a m)
      (Y := XP w a) (l := loP w a m) (r := upP w a m) (by rw [hY]; ring) (by rw [hX]; ring)
      (fun x hx => by have := hlo_z x hx; linarith) (fun x hx => by have := hup_z x hx; linarith)
      hne2 hne1 hSL hT2
    exact core_low hS hG hw ha hm hA hB hup hlo hV1 hV2 h1 hL

/-- Lemma 3 for every axis, reduced to the axis z by a letter symmetry -/
theorem plane_axis (hS : SweepStmt) (hG : GeodesicStmt) (hR : RunsStmt) {P : List Pt} (hP : PlanePrime P)
    {w : List ℕ} (hw : Shortest P w) (A : ℕ) (hA : A < 3) (p : ℤ)
    (h1 : ∃ t, t < w.length ∧ crd A (vtx w t) < p) (h2 : ∃ t, t < w.length ∧ p + 1 < crd A (vtx w t)) :
    4 ≤ crossCount w A p := by
  by_contra hlt
  push_neg at hlt
  have hpoly : IsPolygon w := hw.1.1
  interval_cases A
  · have hcc := crossCountCongr (w := w) (w' := w.map symX) (A := 0) (A' := 2) (p := p)
      (by simp) (fun i hi => crd2SymX hpoly hi)
    obtain ⟨t, ht, ht'⟩ := h1
    obtain ⟨s, hs, hs'⟩ := h2
    exact z_case hS hG hR hP (shortestMap symX isSymSymX hw)
      ⟨t, by rw [List.length_map]; exact ht, by rw [crd2SymX hpoly (le_of_lt ht)]; exact ht'⟩
      ⟨s, by rw [List.length_map]; exact hs, by rw [crd2SymX hpoly (le_of_lt hs)]; exact hs'⟩
      (by rw [hcc]; exact hlt)
  · have hcc := crossCountCongr (w := w) (w' := w.map symY) (A := 1) (A' := 2) (p := p)
      (by simp) (fun i hi => crd2SymY hpoly hi)
    obtain ⟨t, ht, ht'⟩ := h1
    obtain ⟨s, hs, hs'⟩ := h2
    exact z_case hS hG hR hP (shortestMap symY isSymSymY hw)
      ⟨t, by rw [List.length_map]; exact ht, by rw [crd2SymY hpoly (le_of_lt ht)]; exact ht'⟩
      ⟨s, by rw [List.length_map]; exact hs, by rw [crd2SymY hpoly (le_of_lt hs)]; exact hs'⟩
      (by rw [hcc]; exact hlt)
  · exact z_case hS hG hR hP hw h1 h2 hlt

/-- Prime.lean: Lemma 3 of the paper.  The target statement. -/
theorem plane (hS : SweepStmt) (hG : GeodesicStmt) (hR : RunsStmt) : PlaneStmt := by
  intro P hP w hw hmin A hA p h1 h2
  exact plane_axis hS hG hR hP ⟨hw, hmin⟩ A hA p h1 h2

end Lean42.MathPath
