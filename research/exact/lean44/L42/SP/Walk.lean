/-
  L42.SP.Walk — facts about the walk of a word: steps, distances, total variation.
  Ported from research/exact/lean/Len52/SP/Walk.lean (frozen 5_2 proof); the vertex bound is for
  words of length at most `maxN` (|v|_1 <= maxN/2, |x|, |y|, z <= maxCoord) instead of 34.
-/
import L42.SP.Basic

namespace L42.SP
open Lean42.Spec L42

theorem vertsFrom_length (v : V3) (l : List Nat) : (vertsFrom v l).length = l.length + 1 := by
  induction l generalizing v with
  | nil => rfl
  | cons d ds ih => simp [vertsFrom, ih]

theorem vertsFrom_getD_zero (v : V3) (l : List Nat) : (vertsFrom v l).getD 0 0 = v := by
  cases l <;> rfl

theorem vertsFrom_getD_succ : ∀ (l : List Nat) (v : V3) (j : Nat), j < l.length →
    (vertsFrom v l).getD (j + 1) 0 = (vertsFrom v l).getD j 0 + unit (l.getD j 0)
  | [], _, _, h => absurd h (by simp)
  | d :: ds, v, 0, _ => by
    simp only [vertsFrom, List.getD_cons_succ, List.getD_cons_zero, vertsFrom_getD_zero]
  | d :: ds, v, j + 1, h => by
    simp only [vertsFrom, List.getD_cons_succ]
    exact vertsFrom_getD_succ ds _ j (by simp at h; omega)

theorem vtx_zero (w : List Nat) : vtx w 0 = 0 := vertsFrom_getD_zero _ _

theorem vtx_succ {w : List Nat} {j : Nat} (h : j < w.length) :
    vtx w (j + 1) = vtx w j + unit (dir w j) :=
  vertsFrom_getD_succ w 0 j h

theorem verts_length (w : List Nat) : (verts w).length = w.length + 1 := vertsFrom_length _ _

theorem dir_lt {w : List Nat} (h6 : ∀ d ∈ w, d < 6) (j : Nat) : dir w j < 6 := by
  unfold dir
  rw [List.getD_eq_getElem?_getD]
  cases h : w[j]? with
  | none => simp
  | some a => simp only [Option.getD_some]; exact h6 a (List.mem_of_getElem? h)

theorem vset_length (w : List Nat) : (vset w).length = w.length := by
  unfold vset; simp [verts_length]

theorem vset_getElem (w : List Nat) (a : Nat) (h : a < (vset w).length) :
    (vset w)[a] = vtx w a := by
  have h' : a < (verts w).length := by
    rw [vset_length] at h; rw [verts_length]; omega
  unfold vtx
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h', Option.getD_some]
  simp only [vset, List.getElem_take]

theorem mem_vset {w : List Nat} {v : V3} : v ∈ vset w ↔ ∃ m, m < w.length ∧ vtx w m = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by rw [vset_length] at hi; exact hi, (vset_getElem w i hi).symm⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, by rw [vset_length]; exact hm, vset_getElem w m _⟩

theorem vtx_mem_vset {w : List Nat} {m : Nat} (h : m < w.length) : vtx w m ∈ vset w :=
  mem_vset.2 ⟨m, h, rfl⟩

theorem vtx_inj {w : List Nat} (hnd : (vset w).Nodup) {a b : Nat} (ha : a < w.length)
    (hb : b < w.length) (h : vtx w a = vtx w b) : a = b := by
  have hp := List.pairwise_iff_getElem.1 (List.nodup_iff_pairwise_ne.1 hnd)
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact absurd (by rw [vset_getElem, vset_getElem]; exact h) (hp a b (by rw [vset_length]; exact ha)
      (by rw [vset_length]; exact hb) hab)
  · exact hab
  · exact absurd (by rw [vset_getElem, vset_getElem]; exact h.symm) (hp b a (by rw [vset_length]; exact hb)
      (by rw [vset_length]; exact ha) hab)

/-- the l1 distance between vertices is at most the number of steps between them -/
theorem vtx_dist {w : List Nat} (a : Nat) : ∀ k, a + k ≤ w.length →
    ((vtx w (a + k)).x - (vtx w a).x).natAbs + ((vtx w (a + k)).y - (vtx w a).y).natAbs +
      ((vtx w (a + k)).z - (vtx w a).z).natAbs ≤ k
  | 0, _ => by simp
  | k + 1, h => by
    have ih := vtx_dist (w := w) a k (by omega)
    rw [← Nat.add_assoc, vtx_succ (w := w) (by omega)]
    have hu := n1_unit (dir w (a + k))
    simp only [V3.add_x, V3.add_y, V3.add_z]
    omega

theorem vtx_dist' {w : List Nat} {a b : Nat} (hab : a ≤ b) (hb : b ≤ w.length) :
    ((vtx w b).x - (vtx w a).x).natAbs + ((vtx w b).y - (vtx w a).y).natAbs +
      ((vtx w b).z - (vtx w a).z).natAbs ≤ b - a := by
  have := vtx_dist (w := w) a (b - a) (by omega)
  rwa [show a + (b - a) = b by omega] at this

/-! ## Total variation of a coordinate -/

def tv (g : Nat → Int) (a : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => tv g a n + ((g (a + n + 1) - g (a + n)).natAbs : Int)

theorem tv_add (g : Nat → Int) (a m : Nat) : ∀ n, tv g a (m + n) = tv g a m + tv g (a + m) n
  | 0 => by simp [tv]
  | n + 1 => by
    rw [← Nat.add_assoc, tv, tv, tv_add g a m n, show a + (m + n) = a + m + n by omega]
    omega

theorem tv_bound (g : Nat → Int) (a : Nat) : ∀ n,
    g (a + n) - g a ≤ tv g a n ∧ g a - g (a + n) ≤ tv g a n
  | 0 => by simp [tv]
  | n + 1 => by
    have ih := tv_bound g a n
    rw [tv, show a + (n + 1) = a + n + 1 by omega]
    omega

/-- going through t1 and then t2 costs at least the three distances -/
theorem tv_path (g : Nat → Int) {a t1 t2 n : Nat} (h1 : a ≤ t1) (h2 : t1 ≤ t2) (h3 : t2 ≤ a + n) :
    ((g t1 - g a).natAbs : Int) + ((g t2 - g t1).natAbs : Int) + ((g (a + n) - g t2).natAbs : Int)
      ≤ tv g a n := by
  obtain ⟨p, rfl⟩ : ∃ p, t1 = a + p := ⟨t1 - a, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, t2 = a + p + q := ⟨t2 - (a + p), by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = p + q + r := ⟨n - (p + q), by omega⟩
  rw [tv_add g a (p + q) r, tv_add g a p q]
  have b1 := tv_bound g a p
  have b2 := tv_bound g (a + p) q
  have b3 := tv_bound g (a + (p + q)) r
  rw [show a + (p + q) = a + p + q by omega] at b3
  rw [show a + (p + q + r) = a + p + q + r by omega, show a + (p + q) = a + p + q by omega]
  omega

/-- the three coordinates together change by exactly one per step -/
theorem tv_sum {w : List Nat} (a : Nat) : ∀ n, a + n ≤ w.length →
    tv (fun t => (vtx w t).x) a n + tv (fun t => (vtx w t).y) a n + tv (fun t => (vtx w t).z) a n = n
  | 0, _ => by simp [tv]
  | n + 1, h => by
    have ih := tv_sum (w := w) a n (by omega)
    simp only [tv]
    rw [vtx_succ (w := w) (j := a + n) (by omega)]
    have hu := n1_unit (dir w (a + n))
    simp only [V3.add_x, V3.add_y, V3.add_z]
    omega

/-! ## Vertices of a word with Survive lie in a small box -/

/-- the box containing every vertex -/
def VB (v : V3) : Prop :=
  (v.x.natAbs + v.y.natAbs + v.z.natAbs ≤ maxN% / 2 ∧
    v.x.natAbs ≤ maxCoord% ∧ v.y.natAbs ≤ maxCoord% ∧ v.z ≤ maxCoord%) ∧ 0 ≤ v.z

theorem VB.inB {v : V3} (h : VB v) : InB v := by unfold VB at h; unfold InB; omega

theorem VB.inB_add {v : V3} (h : VB v) (d : Nat) : InB (v + unit d) := by
  unfold VB at h; unfold InB
  have := n1_unit d
  simp only [V3.add_x, V3.add_y, V3.add_z]; omega

theorem VB.inB_sub {v : V3} (h : VB v) (d : Nat) : InB (v - unit d) := by
  unfold VB at h; unfold InB
  have := n1_unit d
  simp only [V3.sub_x, V3.sub_y, V3.sub_z]; omega

private theorem le_of_add3 {a b c n : Nat} (h : a + b + c ≤ n) : a ≤ n ∧ b ≤ n ∧ c ≤ n :=
  ⟨by omega, by omega, by omega⟩

private theorem natAbs_sub_symm (a b : Int) : (a - b).natAbs = (b - a).natAbs := by
  rw [← Int.natAbs_neg (a - b)]
  apply congrArg Int.natAbs
  omega

/-- a vertex next to an extreme one (`|x| = k`) with l1 norm below `k` lies on the axis, at `k - 1` -/
private theorem eq_of_extreme {a b c x : Int} {k : Nat} (hk : 0 < k) (hx : x = k ∨ x = -(k : Int))
    (h1 : a.natAbs + b.natAbs + c.natAbs ≤ k - 1) (d : (x - a).natAbs ≤ 1) :
    (x = k → a = (k : Int) - 1) ∧ (x = -(k : Int) → a = -((k : Int) - 1)) ∧ b = 0 ∧ c = 0 := by
  have ha0 : a.natAbs ≤ k - 1 := (le_of_add3 h1).1
  rcases hx with rfl | rfl
  · have ha : a = (k : Int) - 1 := by clear h1; omega
    have h25 : a.natAbs = k - 1 := by clear h1 d ha0; omega
    rw [h25] at h1
    exact ⟨fun _ => ha, fun h => by clear h1 d ha0 ha h25; omega,
      by clear d ha0 ha h25; omega, by clear d ha0 ha h25; omega⟩
  · have ha : a = -((k : Int) - 1) := by clear h1; omega
    have h25 : a.natAbs = k - 1 := by clear h1 d ha0; omega
    rw [h25] at h1
    exact ⟨fun h => by clear h1 d ha0 ha h25; omega, fun _ => ha,
      by clear d ha0 ha h25; omega, by clear d ha0 ha h25; omega⟩

theorem vtx_VB {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%) {m : Nat} (hm : m ≤ w.length) :
    VB (vtx w m) := by
  obtain ⟨⟨h4, _, hclose, hnd⟩, hlex, _⟩ := hS
  have d1 := vtx_dist' (w := w) (Nat.zero_le m) hm
  have d2 := vtx_dist' (w := w) hm (Nat.le_refl _)
  rw [vtx_zero] at d1
  rw [hclose] at d2
  simp only [V3.zero_x, V3.zero_y, V3.zero_z, Int.sub_zero, Int.zero_sub, Int.natAbs_neg] at d1 d2
  have hz0 : 0 ≤ (vtx w m).z := by
    by_cases h0 : m = 0
    · subst h0; rw [vtx_zero]; simp
    by_cases hN' : m = w.length
    · subst hN'; rw [hclose]; simp
    have := hlex m (by omega) (by omega)
    unfold LexPos at this; omega
  have hcoord : ¬(maxN% / 2 ≤ (vtx w m).x.natAbs ∨ maxN% / 2 ≤ (vtx w m).y.natAbs ∨ ((maxN% / 2 : Nat) : Int) ≤ (vtx w m).z) := by
    intro h26
    have hsum : maxN% / 2 ≤ (vtx w m).x.natAbs + (vtx w m).y.natAbs + (vtx w m).z.natAbs := by
      rcases h26 with h | h | h <;> (clear d1 d2; omega)
    have hm25 : m = maxN% / 2 := by omega
    have hlen52 : w.length = maxN% := by omega
    subst hm25
    have d25 := vtx_dist' (w := w) (Nat.zero_le maxCoord%) (by rw [hlen52]; decide)
    have d27 := vtx_dist' (w := w) (show maxN% / 2 + 1 ≤ w.length by rw [hlen52]; decide) (Nat.le_refl _)
    have e25 := vtx_dist' (w := w) (show maxCoord% ≤ maxN% / 2 by decide) (by rw [hlen52]; decide)
    have e26 := vtx_dist' (w := w) (show maxN% / 2 ≤ maxN% / 2 + 1 by decide) (by rw [hlen52]; decide)
    rw [vtx_zero] at d25
    rw [hclose] at d27
    simp only [V3.zero_x, V3.zero_y, V3.zero_z, Int.sub_zero, Int.zero_sub, Int.natAbs_neg] at d25 d27
    rw [hlen52] at d27
    have hxyz : (vtx w maxCoord%).x = (vtx w (maxN% / 2 + 1)).x ∧ (vtx w maxCoord%).y = (vtx w (maxN% / 2 + 1)).y ∧ (vtx w maxCoord%).z = (vtx w (maxN% / 2 + 1)).z := by
      rcases h26 with hx | hy | hz
      · have hx1 : (vtx w (maxN% / 2)).x.natAbs ≤ maxN% / 2 := (le_of_add3 d1).1
        have hxx : (vtx w (maxN% / 2)).x = ((maxN% / 2 : Nat) : Int) ∨ (vtx w (maxN% / 2)).x = -((maxN% / 2 : Nat) : Int) := by
          by_cases h0 : 0 ≤ (vtx w (maxN% / 2)).x
          · left; clear d1 d2 d25 d27 e25 e26 hsum; omega
          · right; clear d1 d2 d25 d27 e25 e26 hsum; omega
        have r1 := eq_of_extreme (by decide) hxx d25 (le_of_add3 e25).1
        have r2 := eq_of_extreme (by decide) hxx d27 (by rw [natAbs_sub_symm]; exact (le_of_add3 e26).1)
        rcases hxx with h | h
        · exact ⟨by rw [r1.1 h, r2.1 h], by rw [r1.2.2.1, r2.2.2.1], by rw [r1.2.2.2, r2.2.2.2]⟩
        · exact ⟨by rw [r1.2.1 h, r2.2.1 h], by rw [r1.2.2.1, r2.2.2.1], by rw [r1.2.2.2, r2.2.2.2]⟩
      · have hy1 : (vtx w (maxN% / 2)).y.natAbs ≤ maxN% / 2 := (le_of_add3 d1).2.1
        have hyy : (vtx w (maxN% / 2)).y = ((maxN% / 2 : Nat) : Int) ∨ (vtx w (maxN% / 2)).y = -((maxN% / 2 : Nat) : Int) := by
          by_cases h0 : 0 ≤ (vtx w (maxN% / 2)).y
          · left; clear d1 d2 d25 d27 e25 e26 hsum; omega
          · right; clear d1 d2 d25 d27 e25 e26 hsum; omega
        have d25' : (vtx w maxCoord%).y.natAbs + (vtx w maxCoord%).x.natAbs + (vtx w maxCoord%).z.natAbs ≤ maxCoord% := by
          rw [Nat.add_comm (vtx w maxCoord%).y.natAbs]; exact d25
        have d27' : (vtx w (maxN% / 2 + 1)).y.natAbs + (vtx w (maxN% / 2 + 1)).x.natAbs + (vtx w (maxN% / 2 + 1)).z.natAbs ≤ maxCoord% := by
          rw [Nat.add_comm (vtx w (maxN% / 2 + 1)).y.natAbs]; exact d27
        have r1 := eq_of_extreme (by decide) hyy d25' (le_of_add3 e25).2.1
        have r2 := eq_of_extreme (by decide) hyy d27' (by rw [natAbs_sub_symm]; exact (le_of_add3 e26).2.1)
        rcases hyy with h | h
        · exact ⟨by rw [r1.2.2.1, r2.2.2.1], by rw [r1.1 h, r2.1 h], by rw [r1.2.2.2, r2.2.2.2]⟩
        · exact ⟨by rw [r1.2.2.1, r2.2.2.1], by rw [r1.2.1 h, r2.2.1 h], by rw [r1.2.2.2, r2.2.2.2]⟩
      · have hz1 : (vtx w (maxN% / 2)).z.natAbs ≤ maxN% / 2 := (le_of_add3 d1).2.2
        have hzz : (vtx w (maxN% / 2)).z = ((maxN% / 2 : Nat) : Int) := by clear d1 d2 d25 d27 e25 e26 hsum; omega
        have d25' : (vtx w maxCoord%).z.natAbs + (vtx w maxCoord%).x.natAbs + (vtx w maxCoord%).y.natAbs ≤ maxCoord% := by
          rw [Nat.add_assoc, Nat.add_comm (vtx w maxCoord%).z.natAbs]; exact d25
        have d27' : (vtx w (maxN% / 2 + 1)).z.natAbs + (vtx w (maxN% / 2 + 1)).x.natAbs + (vtx w (maxN% / 2 + 1)).y.natAbs ≤ maxCoord% := by
          rw [Nat.add_assoc, Nat.add_comm (vtx w (maxN% / 2 + 1)).z.natAbs]; exact d27
        have r1 := eq_of_extreme (by decide) (Or.inl hzz) d25' (le_of_add3 e25).2.2
        have r2 := eq_of_extreme (by decide) (Or.inl hzz) d27' (by rw [natAbs_sub_symm]; exact (le_of_add3 e26).2.2)
        exact ⟨by rw [r1.2.2.1, r2.2.2.1], by rw [r1.2.2.2, r2.2.2.2], by rw [r1.1 hzz, r2.1 hzz]⟩
    obtain ⟨hx, hy, hz⟩ := hxyz
    have heq : vtx w maxCoord% = vtx w (maxN% / 2 + 1) := by
      generalize vtx w maxCoord% = a at hx hy hz ⊢
      generalize vtx w (maxN% / 2 + 1) = b at hx hy hz ⊢
      cases a; cases b
      simp only at hx hy hz
      rw [hx, hy, hz]
    exact absurd (vtx_inj hnd (a := maxCoord%) (b := maxN% / 2 + 1) (by rw [hlen52]; decide) (by rw [hlen52]; decide) heq) (by decide)
  have hx25 : (vtx w m).x.natAbs ≤ maxCoord% := by
    by_cases h : (vtx w m).x.natAbs ≤ maxCoord%
    · exact h
    · exact False.elim (hcoord (Or.inl (by clear d1 d2; omega)))
  have hy25 : (vtx w m).y.natAbs ≤ maxCoord% := by
    by_cases h : (vtx w m).y.natAbs ≤ maxCoord%
    · exact h
    · exact False.elim (hcoord (Or.inr (Or.inl (by clear d1 d2; omega))))
  have hz25 : (vtx w m).z ≤ maxCoord% := by
    by_cases h : (vtx w m).z ≤ maxCoord%
    · exact h
    · exact False.elim (hcoord (Or.inr (Or.inr (by clear d1 d2; omega))))
  exact ⟨⟨by omega, hx25, hy25, hz25⟩, hz0⟩

/-! ## Axis counts, and the height of a representative word -/

theorem countAxis_append (A : Nat) (l1 l2 : List Nat) :
    countAxis A (l1 ++ l2) = countAxis A l1 + countAxis A l2 := by
  unfold countAxis; rw [List.filter_append, List.length_append]

theorem countAxis_single (A d : Nat) : countAxis A [d] = if axis d = A then 1 else 0 := by
  unfold countAxis; by_cases h : axis d = A <;> simp [h]

theorem countAxis_le (A : Nat) (l : List Nat) : countAxis A l ≤ l.length := List.length_filter_le _ _

theorem countAxis_sum : ∀ (l : List Nat), (∀ d ∈ l, d < 6) →
    countAxis 0 l + countAxis 1 l + countAxis 2 l = l.length
  | [], _ => rfl
  | d :: ds, h => by
    have ih := countAxis_sum ds (fun e he => h e (List.mem_cons_of_mem _ he))
    have hd : axis d < 3 := axis_lt (h d (List.mem_cons_self))
    rw [show d :: ds = [d] ++ ds from rfl, countAxis_append, countAxis_append, countAxis_append,
      countAxis_single, countAxis_single, countAxis_single, List.length_append]
    simp only [List.length_singleton]
    split <;> split <;> split <;> omega

theorem tvz_count {w : List Nat} (h6 : ∀ d ∈ w, d < 6) : ∀ n, n ≤ w.length →
    tv (fun t => (vtx w t).z) 0 n = (countAxis 2 (w.take n) : Int)
  | 0, _ => by simp [tv, countAxis]
  | n + 1, h => by
    have ih := tvz_count h6 n (by omega)
    have hd := dir_lt h6 n
    have et : w.take (n + 1) = w.take n ++ [dir w n] := by
      rw [List.take_succ, List.getElem?_eq_getElem (by omega)]
      unfold dir
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [tv, ih, et, countAxis_append, countAxis_single, Nat.zero_add, vtx_succ (by omega)]
    simp only [V3.add_z]
    rcases six_cases hd with h | h | h | h | h | h <;> rw [h] <;> simp [unit, axis] <;> try omega

/-- a representative word of at most `maxN` letters is at most 8 high -/
theorem vtx_z8 {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%) {m : Nat} (hm : m ≤ w.length) :
    (vtx w m).z ≤ maxZ% := by
  have h6 := hS.1.2.1
  have hc := hS.2.2.2.1
  have hsum := countAxis_sum w h6
  have h := tv_path (fun t => (vtx w t).z) (a := 0) (t1 := m) (t2 := m) (n := w.length) (by omega) (by omega) (by omega)
  rw [tvz_count h6 _ (by omega), List.take_length] at h
  simp only [Nat.zero_add, vtx_zero, hS.1.2.2.1, V3.zero_z] at h
  omega

theorem allowed_vtx {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%) {m : Nat} (h1 : 1 ≤ m)
    (h2 : m < w.length) : allowed (pk (vtx w m)) = true := by
  have hv := vtx_VB hS hN (Nat.le_of_lt h2)
  have hz := vtx_z8 hS hN (Nat.le_of_lt h2)
  apply allowed_pk hv.inB (hS.2.1 m h1 h2) <;> (unfold VB at hv; omega)

end L42.SP
