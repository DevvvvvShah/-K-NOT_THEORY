/-
  Joint.lean: `joint : JointStmt`, from the crank move on words `CrankMoveStmt` (proved in Crank-geometry files).
  (1) the turn lowers psi_Z by k+1; (2) the axis counts stay sorted, up to the x-y swap; (3) a copy of
  `exists_survivor3` for the knot class of P keeps a least-psi_Z sorted shortest word; rotating that word
  to start at the hat gives `CrankOK`.
-/
import L42.MathPath.CrankDefs

namespace Lean42.MathPath.Joint
open Lean42 Lean42.Spec

/-! ## Vertices of a walk, one letter at a time -/

/-- auxiliary recursion for `jt_vtx_cons` -/
def jt_gCons (d : ℕ) (L : List ℕ) : ℕ → V3
  | 0 => 0
  | i + 1 => unit d + vtx L i

theorem jt_vtx_cons (d : ℕ) (L : List ℕ) (j : ℕ) (hj : j ≤ L.length) :
    vtx (d :: L) (j + 1) = unit d + vtx L j := by
  have hs : ∀ i, i < (d :: L).length →
      jt_gCons d L (i + 1) = jt_gCons d L i + unit (dir (d :: L) i) := by
    intro i hi
    cases i with
    | zero =>
      show jt_gCons d L 1 = jt_gCons d L 0 + unit d
      simp only [jt_gCons, vtx_zero]
      apply V3.ext' <;> simp
    | succ i =>
      have hi' : i < L.length := by simp only [List.length_cons] at hi; omega
      rw [show dir (d :: L) (i + 1) = dir L i by simp [dir]]
      simp only [jt_gCons]
      rw [vtx_succ L i hi']
      apply V3.ext' <;> simp <;> omega
  exact vtx_eq_of_rec (d :: L) (jt_gCons d L) rfl hs (j + 1) (by simp only [List.length_cons]; omega)

theorem jt_vtx_app (L1 L2 : List ℕ) : ∀ s, s ≤ L2.length →
    vtx (L1 ++ L2) (L1.length + s) = vtx L1 L1.length + vtx L2 s := by
  induction L1 with
  | nil =>
    intro s _
    simp only [List.nil_append, List.length_nil, Nat.zero_add, vtx_zero]
    apply V3.ext' <;> simp
  | cons d L1 ih =>
    intro s hs
    have h1 := jt_vtx_cons d (L1 ++ L2) (L1.length + s)
      (by simp only [List.length_append]; omega)
    have h2 := jt_vtx_cons d L1 L1.length le_rfl
    have h3 := ih s hs
    rw [List.cons_append, show (d :: L1).length + s = L1.length + s + 1 by
      simp only [List.length_cons]; omega, h1]
    simp only [List.length_cons]
    rw [h2, h3]
    apply V3.ext' <;> simp <;> omega

theorem jt_z_unit_lt4 (d : ℕ) (hd : d < 4) : (unit d).z = 0 := by
  interval_cases d <;> rfl

theorem jt_rev_lt4 (c : ℕ) (hc : c < 4) : rev c < 4 := by
  unfold rev; split_ifs <;> omega

theorem jt_rep_z_zero (b : ℕ) (hb : b < 4) (Y : List ℕ) (k : ℕ) :
    ∀ j, j ≤ k → (vtx (List.replicate k b ++ Y) j).z = 0 := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp [vtx_zero]
  | succ k ih =>
    intro j hj
    cases j with
    | zero => simp [vtx_zero]
    | succ j =>
      rw [List.replicate_succ, List.cons_append,
        jt_vtx_cons b (List.replicate k b ++ Y) j (by simp only [List.length_append, List.length_replicate]; omega)]
      simp only [V3.add_z]
      rw [jt_z_unit_lt4 b hb, ih j (by omega)]
      simp

theorem jt_rep_z_succ (b : ℕ) (hb : b < 4) (y : ℕ) (Z : List ℕ) (k : ℕ) :
    (vtx (List.replicate k b ++ y :: Z) (k + 1)).z = (unit y).z := by
  induction k with
  | zero =>
    rw [List.replicate_zero, List.nil_append, jt_vtx_cons y Z 0 (Nat.zero_le _), vtx_zero]
    simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append,
      jt_vtx_cons b (List.replicate k b ++ y :: Z) (k + 1)
        (by simp only [List.length_append, List.length_replicate, List.length_cons]; omega)]
    simp only [V3.add_z]
    rw [jt_z_unit_lt4 b hb, ih]
    simp

theorem jt_split_mid (k b : ℕ) (post : List ℕ) (y : ℕ) :
    List.replicate k b ++ y :: post = (List.replicate k b ++ [y]) ++ post := by simp

theorem jt_tail_z (k b y : ℕ) (hb : b < 4) (post : List ℕ) (s : ℕ) (hs : s ≤ post.length) :
    (vtx (List.replicate k b ++ y :: post) (k + 1 + s)).z = (unit y).z + (vtx post s).z := by
  have hlen : (List.replicate k b ++ [y]).length = k + 1 := by simp
  have h1 := jt_vtx_app (List.replicate k b ++ [y]) post s hs
  rw [hlen] at h1
  rw [jt_split_mid, h1]
  simp only [V3.add_z]
  rw [jt_rep_z_succ b hb y [] k]

/-- the z-coordinates of the hat `4 b^k 5 post` and of the turn `c b^k (rev c) post`:
    they differ by one exactly at the vertices 1, ..., k+1 (the k+1 moved points) -/
theorem jt_dz (k b c : ℕ) (post : List ℕ) (hb : b < 4) (hc : c < 4) (j : ℕ)
    (hj : j < k + 2 + post.length) :
    (vtx (hatW [] k b post) j).z =
      (vtx (turnW [] k b c post) j).z + (if 1 ≤ j ∧ j ≤ k + 1 then 1 else 0) := by
  rcases j with _ | j
  · simp [vtx_zero]
  · have eA : hatW [] k b post = 4 :: (List.replicate k b ++ 5 :: post) := rfl
    have eB : turnW [] k b c post = c :: (List.replicate k b ++ rev c :: post) := rfl
    rw [eA, eB,
      jt_vtx_cons 4 (List.replicate k b ++ 5 :: post) j
        (by simp only [List.length_append, List.length_replicate, List.length_cons]; omega),
      jt_vtx_cons c (List.replicate k b ++ rev c :: post) j
        (by simp only [List.length_append, List.length_replicate, List.length_cons]; omega)]
    simp only [V3.add_z]
    have h4 : (unit 4).z = 1 := rfl
    rw [h4, jt_z_unit_lt4 c hc]
    by_cases h1 : j ≤ k
    · rw [jt_rep_z_zero b hb (5 :: post) k j h1, jt_rep_z_zero b hb (rev c :: post) k j h1,
        if_pos (show 1 ≤ j + 1 ∧ j + 1 ≤ k + 1 from ⟨by omega, by omega⟩)]
      norm_num
    · by_cases h2 : j = k + 1
      · subst h2
        rw [jt_rep_z_succ b hb 5 post k, jt_rep_z_succ b hb (rev c) post k,
          jt_z_unit_lt4 (rev c) (jt_rev_lt4 c hc),
          if_neg (show ¬ (1 ≤ k + 1 + 1 ∧ k + 1 + 1 ≤ k + 1) from by omega)]
        have h5 : (unit 5).z = -1 := rfl
        rw [h5]; norm_num
      · obtain ⟨s, rfl⟩ : ∃ s, j = k + 1 + s := ⟨j - (k + 1), by omega⟩
        have hs : s ≤ post.length := by omega
        rw [jt_tail_z k b 5 hb post s hs, jt_tail_z k b (rev c) hb post s hs,
          jt_z_unit_lt4 (rev c) (jt_rev_lt4 c hc),
          if_neg (show ¬ (1 ≤ k + 1 + s + 1 ∧ k + 1 + s + 1 ≤ k + 1) from by omega)]
        have h5 : (unit 5).z = -1 := rfl
        rw [h5]; ring

/-! ## The potential psi_Z: the turn is lower by k+1 -/

/-- the z-coordinates of a word -/
def jt_zb (w : List ℕ) (j : ℕ) : ℤ := (vtx w j).z

/-- the function `g` with the vertices 1, ..., t lowered by one (as a raise of the others) -/
def jt_gtop (g : ℕ → ℤ) (t : ℕ) : ℕ → ℤ := fun j => g j + (if 1 ≤ j ∧ j < 1 + t then 1 else 0)

theorem jt_psi_crank (k b c : ℕ) (post : List ℕ) (hb : b < 4) (hc : c < 4) :
    psiW (fun v => v.z) (turnW [] k b c post) + (k + 1) = psiW (fun v => v.z) (hatW [] k b post) := by
  have hlA : (hatW [] k b post).length = k + 2 + post.length := by simp [hatW] <;> omega
  have hlB : (turnW [] k b c post).length = k + 2 + post.length := by simp [turnW] <;> omega
  show psiOf (turnW [] k b c post).length (jt_zb (turnW [] k b c post)) + (k + 1)
      = psiOf (hatW [] k b post).length (jt_zb (hatW [] k b post))
  rw [hlA, hlB]
  have hB0 : ∀ j, 1 ≤ j → j ≤ k + 1 → jt_zb (turnW [] k b c post) j = 0 := by
    intro j h1 h2
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have eB : turnW [] k b c post = c :: (List.replicate k b ++ rev c :: post) := rfl
    unfold jt_zb
    rw [eB, jt_vtx_cons c (List.replicate k b ++ rev c :: post) j'
      (by simp only [List.length_append, List.length_replicate, List.length_cons]; omega)]
    simp only [V3.add_z]
    rw [jt_z_unit_lt4 c hc, jt_rep_z_zero b hb (rev c :: post) k j' (by omega)]
    simp
  have hB00 : jt_zb (turnW [] k b c post) 0 = 0 := by simp [jt_zb, vtx_zero]
  have key : ∀ t, t ≤ k + 1 →
      psiOf (k + 2 + post.length) (jt_gtop (jt_zb (turnW [] k b c post)) t)
        = psiOf (k + 2 + post.length) (jt_zb (turnW [] k b c post)) + t := by
    intro t
    induction t with
    | zero =>
      intro _
      have e : jt_gtop (jt_zb (turnW [] k b c post)) 0 = jt_zb (turnW [] k b c post) := by
        funext j
        simp only [jt_gtop]
        split_ifs <;> omega
      simp only [e, Nat.add_zero]
    | succ t ih =>
      intro ht
      have hd := psiOf_drop (k + 2 + post.length) (jt_gtop (jt_zb (turnW [] k b c post)) (t + 1))
        (jt_gtop (jt_zb (turnW [] k b c post)) t) (t + 1) 0 (by omega) (by omega) (by omega)
        (fun j _ _ => by simp only [jt_gtop]; split_ifs <;> omega)
        (by simp only [jt_gtop]; split_ifs <;> omega)
        (by
          simp only [jt_gtop]
          rw [hB0 (t + 1) (by omega) (by omega), hB00]
          split_ifs <;> omega)
      have := ih (by omega)
      omega
  have hfin := key (k + 1) le_rfl
  have hcong : psiOf (k + 2 + post.length) (jt_gtop (jt_zb (turnW [] k b c post)) (k + 1))
      = psiOf (k + 2 + post.length) (jt_zb (hatW [] k b post)) := by
    apply psiOf_congr
    intro j hj
    simp only [jt_gtop, jt_zb]
    rw [jt_dz k b c post hb hc j hj]
    split_ifs <;> omega
  rw [← hfin, hcong]

/-! ## Axis counts -/

theorem jt_cnt_cons (A d : ℕ) (L : List ℕ) :
    countAxis A (d :: L) = (if axis d = A then 1 else 0) + countAxis A L := by
  unfold countAxis
  by_cases h : axis d = A <;> simp [List.filter_cons, h] <;> omega

theorem jt_cnt_app (A : ℕ) (L1 L2 : List ℕ) :
    countAxis A (L1 ++ L2) = countAxis A L1 + countAxis A L2 := by
  unfold countAxis; simp [List.filter_append]

theorem jt_cnt_hat (A k b : ℕ) (post : List ℕ) :
    countAxis A (hatW [] k b post) = (if axis 4 = A then 1 else 0)
      + countAxis A (List.replicate k b) + ((if axis 5 = A then 1 else 0) + countAxis A post) := by
  show countAxis A (4 :: (List.replicate k b ++ 5 :: post)) = _
  rw [jt_cnt_cons, jt_cnt_app, jt_cnt_cons]
  omega

theorem jt_cnt_turn (A k b c : ℕ) (post : List ℕ) :
    countAxis A (turnW [] k b c post) = (if axis c = A then 1 else 0)
      + countAxis A (List.replicate k b) + ((if axis (rev c) = A then 1 else 0) + countAxis A post) := by
  show countAxis A (c :: (List.replicate k b ++ rev c :: post)) = _
  rw [jt_cnt_cons, jt_cnt_app, jt_cnt_cons]
  omega

theorem jt_cntZ (k b c : ℕ) (post : List ℕ) (hc : c < 4) :
    countAxis 2 (turnW [] k b c post) + 2 = countAxis 2 (hatW [] k b post) := by
  rw [jt_cnt_hat, jt_cnt_turn, axis_rev]
  have h4 : axis 4 = 2 := rfl
  have h5 : axis 5 = 2 := rfl
  have hc2 : ¬ axis c = 2 := by unfold axis; omega
  rw [h4, h5]
  simp [hc2] <;> omega

theorem jt_cntX (k b c : ℕ) (post : List ℕ) (hc : c < 4) :
    countAxis 0 (turnW [] k b c post)
      = countAxis 0 (hatW [] k b post) + (if axis c = 0 then 2 else 0) := by
  rw [jt_cnt_hat, jt_cnt_turn, axis_rev]
  have h4 : axis 4 = 2 := rfl
  have h5 : axis 5 = 2 := rfl
  rw [h4, h5]
  by_cases hac : axis c = 0 <;> simp [hac] <;> omega

theorem jt_cntY (k b c : ℕ) (post : List ℕ) (hc : c < 4) :
    countAxis 1 (turnW [] k b c post)
      = countAxis 1 (hatW [] k b post) + (if axis c = 1 then 2 else 0) := by
  rw [jt_cnt_hat, jt_cnt_turn, axis_rev]
  have h4 : axis 4 = 2 := rfl
  have h5 : axis 5 = 2 := rfl
  rw [h4, h5]
  by_cases hac : axis c = 1 <;> simp [hac] <;> omega

/-! ## Rotations, and the x-y swap -/

theorem jt_kt_rotN (P : List Pt) (w : List ℕ) (h : KnotType P w) (t : ℕ) :
    KnotType P (rotN t w) := by
  induction t with
  | zero => exact h
  | succ t ih => exact (knotClass P).rot _ ih

/-- the reflection in the plane x = y: swaps the directions of the x and y axes, fixes z -/
def jt_swXY (d : ℕ) : ℕ := if d < 4 then (d + 2) % 4 else d

/-- the reflection in the plane x = y, on points -/
def jt_swV (v : V3) : V3 := ⟨v.y, v.x, v.z⟩

theorem jt_isSym_swXY : IsSym jt_swXY := by
  refine ⟨fun d hd => ?_, fun a b ha hb h => ?_, fun d hd => ?_⟩
  · interval_cases d <;> simp [jt_swXY]
  · interval_cases a <;> interval_cases b <;> simp_all [jt_swXY]
  · interval_cases d <;> simp [jt_swXY, rev]

theorem jt_unit_swXY (d : ℕ) (hd : d < 6) : unit (jt_swXY d) = jt_swV (unit d) := by
  interval_cases d <;> rfl

theorem jt_swV_add (a b : V3) : jt_swV (a + b) = jt_swV a + jt_swV b := by
  apply V3.ext' <;> simp [jt_swV]

theorem jt_swV_zero : jt_swV 0 = 0 := by
  apply V3.ext' <;> simp [jt_swV]

theorem jt_vtx_swXY (L : List ℕ) (h6 : ∀ d ∈ L, d < 6) : ∀ j, j ≤ L.length →
    vtx (L.map jt_swXY) j = jt_swV (vtx L j) := by
  intro j0 hj0
  refine vtx_eq_of_rec (L.map jt_swXY) (fun j => jt_swV (vtx L j)) ?_ ?_ j0
    (by rw [List.length_map]; exact hj0)
  · show jt_swV (vtx L 0) = 0
    rw [vtx_zero, jt_swV_zero]
  · intro j hj
    have hj' : j < L.length := by rw [List.length_map] at hj; exact hj
    show jt_swV (vtx L (j + 1)) = jt_swV (vtx L j) + unit (dir (L.map jt_swXY) j)
    rw [vtx_succ L j hj', jt_swV_add, dir_map jt_swXY L j hj', jt_unit_swXY _ (dir_lt L h6 j hj')]

theorem jt_psi_swXY (L : List ℕ) (h6 : ∀ d ∈ L, d < 6) :
    psiW (fun v => v.z) (L.map jt_swXY) = psiW (fun v => v.z) L := by
  unfold psiW
  rw [List.length_map]
  apply psiOf_congr
  intro j hj
  rw [jt_vtx_swXY L h6 j (by omega)]
  rfl

/-! ## The minimal survivor (a copy of `exists_survivor3`, keeping the least psi_Z of sorted words) -/

theorem jt_survivor (T : List ℕ → Prop) (hT : KnotClass T) (w0 : List ℕ) (h0 : T w0) :
    ∃ w, T w ∧ w.length ≤ w0.length ∧ (∀ u, T u → w.length ≤ u.length) ∧
      (w.length = 4 ∨ (Survive2 w ∧ Irred w ∧
        (∀ y, T y → y.length = w.length →
          (countAxis 2 y ≤ countAxis 1 y ∧ countAxis 1 y ≤ countAxis 0 y) →
          psiW (fun v => v.z) w ≤ psiW (fun v => v.z) y) ∧
        (countAxis 2 w ≤ countAxis 1 w ∧ countAxis 1 w ≤ countAxis 0 w))) := by
  -- a word of least length
  obtain ⟨w1, hT1, hmin1⟩ := exists_min T List.length w0 h0
  have hle1 : w1.length ≤ w0.length := hmin1 w0 h0
  have hp1 := hT.polygon w1 hT1
  by_cases h4 : w1.length = 4
  · exact ⟨w1, hT1, hle1, hmin1, Or.inl h4⟩
  have h6 : 6 ≤ w1.length := by
    have := isPolygon_length_even w1 hp1; have := hp1.1; omega
  -- sorted axis counts
  let Ord : List Nat → Prop := fun w =>
    countAxis 2 w ≤ countAxis 1 w ∧ countAxis 1 w ≤ countAxis 0 w
  obtain ⟨w2, hT2, hl2, ho2⟩ := sort_axes T hT w1 hT1
  -- minimise the potentials
  let A : List Nat → Prop := fun w => T w ∧ w.length = w1.length ∧ Ord w
  obtain ⟨w3, hA3, hmin3⟩ := exists_min A (psiW (fun v => v.z)) w2 ⟨hT2, hl2, ho2⟩
  let B : List Nat → Prop := fun w => A w ∧ psiW (fun v => v.z) w = psiW (fun v => v.z) w3
  obtain ⟨w4, hB4, hmin4⟩ := exists_min B (psiW (fun v => v.y)) w3 ⟨hA3, rfl⟩
  let G : List Nat → Prop := fun w => B w ∧ psiW (fun v => v.y) w = psiW (fun v => v.y) w4
  have hGpoly : ∀ w, G w → IsPolygon w := fun w hw => hT.polygon w hw.1.1.1
  have hGrot : ∀ w, G w → G (rotate1 w) := by
    intro w ⟨⟨⟨hTw, hlw, how⟩, hzw⟩, hyw⟩
    have hp := hT.polygon w hTw
    have hn : 1 ≤ w.length := by have := hp.1; omega
    have hc : Closed w := hp.2.2.1
    refine ⟨⟨⟨hT.rot w hTw, by rw [length_rotate1]; exact hlw, ?_⟩, ?_⟩, ?_⟩
    · show countAxis 2 (rotate1 w) ≤ countAxis 1 (rotate1 w) ∧
        countAxis 1 (rotate1 w) ≤ countAxis 0 (rotate1 w)
      rw [countAxis_rotate1, countAxis_rotate1, countAxis_rotate1]; exact how
    · rw [psiW_rotate1 _ isCoord_z w hn hc]; exact hzw
    · rw [psiW_rotate1 _ isCoord_y w hn hc]; exact hyw
  have hGrev : ∀ w, G w → G (revWord w) := by
    intro w ⟨⟨⟨hTw, hlw, how⟩, hzw⟩, hyw⟩
    have hp := hT.polygon w hTw
    have hc : Closed w := hp.2.2.1
    refine ⟨⟨⟨hT.reverse w hTw, by rw [length_revWord]; exact hlw, ?_⟩, ?_⟩, ?_⟩
    · show countAxis 2 (revWord w) ≤ countAxis 1 (revWord w) ∧
        countAxis 1 (revWord w) ≤ countAxis 0 (revWord w)
      rw [countAxis_revWord, countAxis_revWord, countAxis_revWord]; exact how
    · rw [psiW_revWord _ w hp.2.1 hc]; exact hzw
    · rw [psiW_revWord _ w hp.2.1 hc]; exact hyw
  have hGsgx : ∀ w, G w → G (w.map sgx) := by
    intro w ⟨⟨⟨hTw, hlw, how⟩, hzw⟩, hyw⟩
    have h6w := (hT.polygon w hTw).2.1
    refine ⟨⟨⟨hT.sym sgx w isSym_sgx hTw, by rw [List.length_map]; exact hlw, ?_⟩, ?_⟩, ?_⟩
    · show countAxis 2 (w.map sgx) ≤ countAxis 1 (w.map sgx) ∧
        countAxis 1 (w.map sgx) ≤ countAxis 0 (w.map sgx)
      rw [countAxis_sgx _ _ h6w, countAxis_sgx _ _ h6w, countAxis_sgx _ _ h6w]; exact how
    · rw [psiW_map_sgx _ (fun _ => rfl) w h6w]; exact hzw
    · rw [psiW_map_sgx _ (fun _ => rfl) w h6w]; exact hyw
  -- canonical words of G, and one with least key
  let Can : List Nat → Prop := fun w => G w ∧ (∀ i, 1 ≤ i → i < w.length → LexPos (vtx w i)) ∧
    dir w 0 < rev (dir w (w.length - 1))
  obtain ⟨wc, hGc, hlexc, horc⟩ := canonical G hGpoly hGrot hGrev w4 ⟨hB4, rfl⟩
  obtain ⟨w, ⟨hG, hlex, hor⟩, hminK⟩ := exists_min Can key wc ⟨hGc, hlexc, horc⟩
  have hτ : TauOK w := by
    intro hray
    have hp := hGpoly w hG
    refine hminK (tauWord w) ⟨tau_closed G hGrot hGrev hGsgx w hG, ?_, ?_⟩
    · rw [length_tauWord]; exact tau_lex w hp hlex hray
    · rw [length_tauWord]; exact tau_orient w hp hlex hor hray
  obtain ⟨⟨⟨hTw, hlw, how⟩, hzw⟩, hyw⟩ := hG
  have hPsi : ∀ y, T y → y.length = w.length →
      (countAxis 2 y ≤ countAxis 1 y ∧ countAxis 1 y ≤ countAxis 0 y) →
      psiW (fun v => v.z) w ≤ psiW (fun v => v.z) y :=
    fun y hy hly hoy => by rw [hzw]; exact hmin3 y ⟨hy, by omega, hoy⟩
  have hS2 : Survive2 w := ⟨⟨hT.polygon w hTw, hlex, hor, how, curtainOK_of_min T hT w hTw (by omega) (fun y hy => by rw [hlw]; exact hmin1 y hy),
    cornerOK_of_min T hT w hTw how
      (fun y hy hly hoy => by rw [hzw]; exact hmin3 y ⟨hy, by omega, hoy⟩)
      (fun y hy hly hoy hzy => by rw [hyw]; exact hmin4 y ⟨⟨hy, by omega, hoy⟩, by omega⟩)⟩, hτ⟩
  refine ⟨w, hTw, by omega, fun u hu => by rw [hlw]; exact hmin1 u hu, Or.inr ⟨hS2, ?_, hPsi, how⟩⟩
  intro w' hr
  have hT' : T w' := reach_class hT hr hTw
  refine ⟨by rw [hlw]; exact hmin1 w' hT', fun hl => ⟨?_, fun ho => ⟨?_, fun hz => ?_⟩⟩⟩
  · exact curtainOK_of_min T hT w' hT' (by omega) (fun y hy => by have := hmin1 y hy; omega)
  · rw [hzw]; exact hmin3 w' ⟨hT', by omega, ho⟩
  · rw [hyw]; exact hmin4 w' ⟨⟨hT', by omega, ho⟩, by omega⟩

/-! ## The crank rule for a least word -/

theorem jt_split_run (b k : ℕ) : ∀ (ds : List ℕ), (∀ j, j < k → ds.getD j 0 = b) →
    ds.getD k 0 = 5 → k < ds.length → ds = List.replicate k b ++ 5 :: ds.drop (k + 1) := by
  induction k with
  | zero =>
    intro ds _ h5 hl
    cases ds with
    | nil => simp at hl
    | cons d t =>
      have hd : d = 5 := by simpa using h5
      subst hd
      simp
  | succ k ih =>
    intro ds h0 h5 hl
    cases ds with
    | nil => simp at hl
    | cons d t =>
      have hd : d = b := by simpa using h0 0 (by omega)
      have ht : ∀ j, j < k → t.getD j 0 = b := fun j hj => by simpa using h0 (j + 1) (by omega)
      have ht5 : t.getD k 0 = 5 := by simpa using h5
      have htl : k < t.length := by simp at hl; omega
      have := ih t ht ht5 htl
      subst hd
      simp only [List.replicate_succ, List.cons_append, List.drop_succ_cons]
      rw [← this]

theorem jt_crank_ok (hM : CrankMoveStmt) (P : List Pt) (w : List ℕ) (hT : KnotType P w)
    (hPsi : ∀ y, KnotType P y → y.length = w.length →
      (countAxis 2 y ≤ countAxis 1 y ∧ countAxis 1 y ≤ countAxis 0 y) →
      psiW (fun v => v.z) w ≤ psiW (fun v => v.z) y)
    (hO : countAxis 2 w ≤ countAxis 1 w ∧ countAxis 1 w ≤ countAxis 0 w) (h6 : 6 ≤ w.length) :
    CrankOK w := by
  unfold CrankOK
  intro i k b c hi hk hk2 hb hc hax hdi hdb hd5
  by_contra hno
  have hn : 2 ≤ w.length := by omega
  have hcl : Closed w := closed_of_poly w hT.1
  obtain ⟨r, hrdef⟩ : ∃ r, r = rotN i w := ⟨_, rfl⟩
  have hr_len : r.length = w.length := by rw [hrdef, length_rotN]
  have hr_T : KnotType P r := by rw [hrdef]; exact jt_kt_rotN P w hT i
  have hpsi_r : psiW (fun v => v.z) r = psiW (fun v => v.z) w := by
    rw [hrdef]; exact psiW_rotN _ isCoord_z i w (by omega) hcl
  have hO_r : countAxis 2 r ≤ countAxis 1 r ∧ countAxis 1 r ≤ countAxis 0 r := by
    rw [hrdef, countAxis_rotN, countAxis_rotN, countAxis_rotN]; exact hO
  have hd0 : dir r 0 = 4 := by
    rw [hrdef, dir_rotN i w 0 (by omega), Nat.zero_add, Nat.mod_eq_of_lt hi]; exact hdi
  have hdj : ∀ j, 1 ≤ j → j ≤ k → dir r j = b := by
    intro j h1 h2
    rw [hrdef, dir_rotN i w j (by omega), show j + i = i + j from Nat.add_comm j i]
    exact hdb j h1 h2
  have hdk : dir r (k + 1) = 5 := by
    rw [hrdef, dir_rotN i w (k + 1) (by omega), show k + 1 + i = i + k + 1 by omega]
    exact hd5
  obtain ⟨d0, ds, hrd⟩ : ∃ d0 ds, r = d0 :: ds := by
    rcases r with _ | ⟨d0, ds⟩
    · simp at hr_len; omega
    · exact ⟨d0, ds, rfl⟩
  have hd4 : d0 = 4 := by
    have h := hd0; rw [hrd] at h; simpa [dir] using h
  have hgd : ∀ j, ds.getD j 0 = dir r (j + 1) := by
    intro j; rw [hrd]; simp [dir]
  have hdl : ds.length + 1 = w.length := by rw [← hr_len, hrd]; simp
  obtain ⟨post, hpost⟩ : ∃ post, post = ds.drop (k + 1) := ⟨_, rfl⟩
  have hsplit : ds = List.replicate k b ++ 5 :: ds.drop (k + 1) := by
    apply jt_split_run b k ds
    · intro j hj; rw [hgd j]; exact hdj (j + 1) (by omega) (by omega)
    · rw [hgd k]; exact hdk
    · omega
  have hr_eq : hatW [] k b post = r := by
    rw [hpost, hrd, hd4]
    show 4 :: (List.replicate k b ++ 5 :: ds.drop (k + 1)) = 4 :: ds
    rw [← hsplit]
  have hA_T : KnotType P (hatW [] k b post) := by rw [hr_eq]; exact hr_T
  have hA_len : (hatW [] k b post).length = w.length := by rw [hr_eq, hr_len]
  have hvset : ∀ t, t ≤ k → vtx (hatW [] k b post) (([] : List ℕ).length + 1 + t) - unit 4 + unit c
      ∉ vset (hatW [] k b post) := by
    intro t ht hmem
    rw [hr_eq, hrdef, mem_vset_rotN i w hn hcl] at hmem
    have e : vtx (rotN i w) (([] : List ℕ).length + 1 + t) - unit 4 + unit c + vtx w (i % w.length)
        = vtx w ((i + 1 + t) % w.length) - unit 4 + unit c := by
      rw [vtx_rotN i w hn hcl (([] : List ℕ).length + 1 + t)
        (by simp only [List.length_nil]; omega)]
      rw [show ([] : List ℕ).length + 1 + t + i = i + 1 + t by simp only [List.length_nil]; omega]
      apply V3.ext' <;> simp <;> omega
    rw [e] at hmem
    exact hno ⟨t, ht, hmem⟩
  obtain ⟨hpolyB, hEq⟩ := hM [] post k b c hk hb hc hax (by rw [hA_len]; exact h6) hA_T.1 hvset
  have hB_T : KnotType P (turnW [] k b c post) := by
    obtain ⟨_, f, hf, hE⟩ := hA_T
    exact ⟨hpolyB, f, hf, hEq.symm.trans hE⟩
  have hB_len : (turnW [] k b c post).length = w.length := by
    rw [← hA_len]; simp [hatW, turnW]
  have hpsiU : psiW (fun v => v.z) (turnW [] k b c post) + (k + 1) = psiW (fun v => v.z) w := by
    rw [jt_psi_crank k b c post hb hc, hr_eq, hpsi_r]
  have hZ := jt_cntZ k b c post hc
  have hX := jt_cntX k b c post hc
  have hY := jt_cntY k b c post hc
  rw [hr_eq] at hZ hX hY
  have hac : axis c = 0 ∨ axis c = 1 := by unfold axis; omega
  by_cases hOu : countAxis 2 (turnW [] k b c post) ≤ countAxis 1 (turnW [] k b c post) ∧
      countAxis 1 (turnW [] k b c post) ≤ countAxis 0 (turnW [] k b c post)
  · have := hPsi (turnW [] k b c post) hB_T hB_len hOu
    omega
  · have hu6 : ∀ d ∈ turnW [] k b c post, d < 6 := hB_T.1.2.1
    have hsw_T : KnotType P ((turnW [] k b c post).map jt_swXY) :=
      (knotClass P).sym jt_swXY _ jt_isSym_swXY hB_T
    have hsw_len : ((turnW [] k b c post).map jt_swXY).length = w.length := by
      rw [List.length_map, hB_len]
    have c2 : countAxis 2 ((turnW [] k b c post).map jt_swXY) = countAxis 2 (turnW [] k b c post) :=
      countAxis_map jt_swXY 2 2 (by decide) _ hu6
    have c1 : countAxis 1 ((turnW [] k b c post).map jt_swXY) = countAxis 0 (turnW [] k b c post) :=
      countAxis_map jt_swXY 0 1 (by decide) _ hu6
    have c0 : countAxis 0 ((turnW [] k b c post).map jt_swXY) = countAxis 1 (turnW [] k b c post) :=
      countAxis_map jt_swXY 1 0 (by decide) _ hu6
    have hOsw : countAxis 2 ((turnW [] k b c post).map jt_swXY)
        ≤ countAxis 1 ((turnW [] k b c post).map jt_swXY) ∧
        countAxis 1 ((turnW [] k b c post).map jt_swXY)
        ≤ countAxis 0 ((turnW [] k b c post).map jt_swXY) := by
      rw [c2, c1, c0]
      rcases hac with h0 | h1
      · simp [h0] at hX hY; omega
      · simp [h1] at hX hY; omega
    have := hPsi _ hsw_T hsw_len hOsw
    rw [jt_psi_swXY _ hu6] at this
    omega

theorem joint (hM : CrankMoveStmt) : JointStmt := by
  unfold JointStmt
  intro P w0 h0
  obtain ⟨w, hT, hle, hmin, h⟩ := jt_survivor (KnotType P) (knotClass P) w0 h0
  refine ⟨w, hT, hle, hmin, ?_⟩
  by_cases h4 : w.length = 4
  · exact Or.inl h4
  right
  rcases h with h4' | ⟨hS2, hI, hPsi, hO⟩
  · exact absurd h4' h4
  have h6 : 6 ≤ w.length := by
    have := isPolygon_length_even w hT.1; have := hT.1.1; omega
  have hNo : L42.SP.NoFace w := by
    intro i j hf
    obtain ⟨u, hu, hlt⟩ := L42.Face.faceHyp_of (knotClass P) w i j hT hf
    exact absurd (hmin u hu) (by omega)
  exact ⟨hS2, hI, hNo, jt_crank_ok hM P w hT hPsi hO h6⟩

end Lean42.MathPath.Joint
