/-
  The maths of the leaf reducer (`-reduce`): a polygon given by its points, a neutral corner flip at any
  corner (also corner 0), and a window chord of length 1, against `Reach` / `Irred` of `L42/Reduce.lean`.
-/
import L42.Reduce
import L42.NF.Words

namespace U2rs.Red
open Lean42.Spec

/-- `u` is a closed word of length `n` reached from `w` by the moves of `Reach` -/
def Good (w u : List Nat) (n : Nat) : Prop := Reach w u ∧ u.length = n ∧ Closed u ∧ (∀ d ∈ u, d < 6)

/-- the points `c 0, .., c (n-1)` are pairwise distinct and are the vertices, translated, of a word reached from `w` -/
def Poly (w : List Nat) (n : Nat) (c : Nat → V3) : Prop :=
  (∀ i < n, ∀ j < n, c i = c j → i = j) ∧ ∃ u t, Good w u n ∧ ∀ i < n, c i = t + vtx u i

/-- lattice distance 1 -/
def Adj (p q : V3) : Prop := (p.x - q.x).natAbs + (p.y - q.y).natAbs + (p.z - q.z).natAbs = 1

theorem Poly.congr {w n c c'} (h : Poly w n c) (e : ∀ i < n, c' i = c i) : Poly w n c' := by
  obtain ⟨hd, u, t, hg, hs⟩ := h
  refine ⟨fun i hi j hj hij => hd i hi j hj (by rw [← e i hi, ← e j hj]; exact hij), u, t, hg,
    fun i hi => (e i hi).trans (hs i hi)⟩

theorem good_rot {w u n} (h : Good w u n) (hn : 1 ≤ n) : Good w (rotate1 u) n := by
  obtain ⟨hr, hl, hc, h6⟩ := h
  refine ⟨Reach.rot hr, by simpa using hl, ?_, fun d hd => h6 d ?_⟩
  · have := vtx_rotate1_end u (by omega)
    unfold Closed at *; rw [this]; exact hc
  · cases u with
    | nil => simp [rotate1] at hd
    | cons a as =>
      simp only [rotate1, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | hd
      · exact List.mem_cons_of_mem _ hd
      · rw [hd]; exact List.mem_cons_self

theorem succ_mod_inj {n i j : Nat} (hi : i < n) (hj : j < n) (h : (i + 1) % n = (j + 1) % n) : i = j := by
  have e : ∀ k < n, (k + 1) % n = if k + 1 = n then 0 else k + 1 := by
    intro k hk
    split
    · next h => rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [e i hi, e j hj] at h
  split at h <;> split at h <;> omega

theorem poly_rot1 {w n c} (h : Poly w n c) (hn : 1 ≤ n) : Poly w n (fun i => c ((i + 1) % n)) := by
  obtain ⟨hd, u, t, hg, hs⟩ := h
  have hm : ∀ i, (i + 1) % n < n := fun i => Nat.mod_lt _ (by omega)
  refine ⟨fun i hi j hj hij => succ_mod_inj hi hj (hd _ (hm i) _ (hm j) hij),
    rotate1 u, t + vtx u 1, good_rot hg hn, fun i hi => ?_⟩
  have hl := hg.2.1
  have hc := hg.2.2.1
  show c ((i + 1) % n) = _
  rw [hs _ (hm i), vtx_rotate1 u (by omega) i (by omega)]
  have : vtx u ((i + 1) % n) = vtx u (i + 1) := by
    by_cases h : i + 1 < n
    · rw [Nat.mod_eq_of_lt h]
    · have h' : i + 1 = n := by omega
      rw [h', Nat.mod_self, vtx_zero, ← hl]; exact hc.symm
  rw [this]
  apply V3.ext' <;> simp <;> omega

theorem poly_rot {w n c} (hn : 1 ≤ n) (h : Poly w n c) : ∀ s, Poly w n (fun i => c ((i + s) % n)) := by
  intro s
  induction s with
  | zero => exact h.congr (fun i hi => by simp [Nat.mod_eq_of_lt hi])
  | succ s ih =>
    refine (poly_rot1 ih hn).congr (fun i _ => ?_)
    show c ((i + (s + 1)) % n) = c (((i + 1) % n + s) % n)
    congr 1
    rw [Nat.mod_add_mod]; congr 1; omega

/-- consecutive points differ by the letter -/
theorem edge {u : List Nat} {n : Nat} {c : Nat → V3} {t : V3} (hl : u.length = n) (hc : Closed u)
    (hs : ∀ i < n, c i = t + vtx u i) (i : Nat) (hi : i < n) :
    c ((i + 1) % n) = c i + unit (dir u i) := by
  have hv : vtx u ((i + 1) % n) = vtx u i + unit (dir u i) := by
    rw [← vtx_succ u i (by omega)]
    by_cases h : i + 1 < n
    · rw [Nat.mod_eq_of_lt h]
    · have h' : i + 1 = n := by omega
      rw [h', Nat.mod_self, vtx_zero, ← hl]; exact hc.symm
  rw [hs _ (Nat.mod_lt _ (by omega)), hs i hi, hv]
  apply V3.ext' <;> simp <;> omega

/-- two letters on one axis are equal or opposite -/
theorem same_axis {a b : Nat} (ha : a < 6) (hb : b < 6) (h : axis a = axis b) :
    unit b = unit a ∨ unit a + unit b = 0 := by
  have key : ∀ a b : Fin 6, axis a.val = axis b.val → unit b.val = unit a.val ∨ unit a.val + unit b.val = 0 := by
    decide
  exact key ⟨a, ha⟩ ⟨b, hb⟩ h

theorem unit_adj {p : V3} {d : Nat} (hd : d < 6) : Adj p (p + unit d) := by
  have key : ∀ d : Fin 6, (unit d.val).x.natAbs + (unit d.val).y.natAbs + (unit d.val).z.natAbs = 1 := by decide
  have := key ⟨d, hd⟩
  unfold Adj
  simp only [V3.add_x, V3.add_y, V3.add_z] at this ⊢
  omega

/-- in a polygon consecutive points are at distance 1 -/
theorem poly_adj {w n c} (h : Poly w n c) (i : Nat) (hi : i < n) : Adj (c i) (c ((i + 1) % n)) := by
  obtain ⟨_, u, t, ⟨_, hl, hc, h6⟩, hs⟩ := h
  rw [edge hl hc hs i hi]
  exact unit_adj (dir_lt u h6 i (by omega))

/-- a corner flip at a corner `1 <= i < n` -/
theorem poly_flip_pos {w n c} (h : Poly w n c) (hn : 3 ≤ n) (i : Nat) (hi1 : 1 ≤ i) (hi : i < n)
    (hcorner : c ((i + 1) % n) - c i ≠ c i - c (i - 1)) (q : V3) (hq : q = c (i - 1) + c ((i + 1) % n) - c i)
    (hfree : ∀ j < n, c j ≠ q) : Poly w n (fun j => if j = i then q else c j) := by
  obtain ⟨hd, u, t, ⟨hr, hl, hc, h6⟩, hs⟩ := h
  have ha : dir u (i - 1) < 6 := dir_lt u h6 _ (by omega)
  have hb : dir u i < 6 := dir_lt u h6 _ (by omega)
  have e1 : c i = c (i - 1) + unit (dir u (i - 1)) := by
    have := edge hl hc hs (i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi] at this
  have e2 := edge hl hc hs i hi
  have hq' : q = c (i - 1) + unit (dir u i) := by
    rw [hq, e2]; apply V3.ext' <;> simp <;> omega
  have haxis : axis (dir u (i - 1)) ≠ axis (dir u i) := by
    intro hax
    rcases same_axis ha hb hax with h | h
    · apply hcorner
      rw [e2, e1, h]
      apply V3.ext' <;> simp <;> omega
    · have hback : c ((i + 1) % n) = c (i - 1) := by
        have hx := congrArg V3.x h; have hy := congrArg V3.y h; have hz := congrArg V3.z h
        simp at hx hy hz
        rw [e2, e1]; apply V3.ext' <;> simp <;> omega
      have := hd _ (Nat.mod_lt _ (by omega)) (i - 1) (by omega) hback
      by_cases h : i + 1 < n
      · rw [Nat.mod_eq_of_lt h] at this; omega
      · rw [show i + 1 = n by omega, Nat.mod_self] at this; omega
  have hout : vtx u (i - 1) + unit (dir u i) ∉ vset u := by
    rw [mem_vset]
    rintro ⟨j, hj, he⟩
    apply hfree j (by omega)
    rw [hs j (by omega), he, hq', hs (i - 1) (by omega)]
    apply V3.ext' <;> simp <;> omega
  refine ⟨?_, swapAt u i, t, ⟨Reach.flip i hr hi1 (by omega) haxis hout, by simpa using hl,
    closed_swapAt u i hi1 (by omega) hc, ?_⟩, ?_⟩
  · intro a ha' b hb' hab
    by_cases h1 : a = i <;> by_cases h2 : b = i
    · omega
    · simp only [if_pos h1, if_neg h2] at hab; exact absurd hab.symm (hfree b hb')
    · simp only [if_neg h1, if_pos h2] at hab; exact absurd hab (hfree a ha')
    · simp only [if_neg h1, if_neg h2] at hab; exact hd a ha' b hb' hab
  · intro d hd'
    unfold swapAt at hd'
    rcases List.mem_or_eq_of_mem_set hd' with h | h
    · rcases List.mem_or_eq_of_mem_set h with h | h
      · exact h6 d h
      · omega
    · omega
  · intro j hj
    rw [vtx_swapAt u i hi1 (by omega) j (by omega)]
    by_cases h : j = i
    · simp only [if_pos h]
      rw [hq', hs (i - 1) (by omega)]
      apply V3.ext' <;> simp <;> omega
    · simp only [if_neg h]; exact hs j hj

/-- a corner flip at any corner, `0` included -/
theorem poly_flip {w n c} (h : Poly w n c) (hn : 3 ≤ n) (i : Nat) (hi : i < n)
    (hcorner : c ((i + 1) % n) - c i ≠ c i - c ((i + n - 1) % n)) (q : V3)
    (hq : q = c ((i + n - 1) % n) + c ((i + 1) % n) - c i)
    (hfree : ∀ j < n, c j ≠ q) : Poly w n (fun j => if j = i then q else c j) := by
  by_cases hi0 : i = 0
  · subst hi0
    have h1 := poly_rot1 h (by omega)
    have p1 : (0 + n - 1) % n = n - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have p2 : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [p1, p2] at hcorner hq
    have q1 : (n - 1 + 1) % n = 0 := by rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    have q2 : (n - 1 - 1 + 1) % n = n - 1 := by
      rw [show n - 1 - 1 + 1 = n - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    have h2 := poly_flip_pos h1 hn (n - 1) (by omega) (by omega)
      (by simp only [q1, q2, p2]; exact hcorner) q
      (by simp only [q1, q2, p2]; exact hq)
      (fun j _ => hfree _ (Nat.mod_lt _ (by omega)))
    have h3 := poly_rot (by omega) h2 (n - 1)
    refine h3.congr (fun j hj => ?_)
    have hm : (j + (n - 1)) % n = if j = 0 then n - 1 else j - 1 := by
      split
      · next h => rw [h, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · rw [show j + (n - 1) = (j - 1) + n by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    by_cases hj0 : j = 0
    · simp only [hm, if_pos hj0, if_true]
    · have : j - 1 ≠ n - 1 := by omega
      simp only [hm, if_neg hj0, if_neg this]
      rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
  · have hp : (i + n - 1) % n = i - 1 := by
      rw [show i + n - 1 = (i - 1) + n by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    rw [hp] at hcorner hq
    exact poly_flip_pos h hn i (by omega) hi hcorner q hq hfree

/-- the only three-step walks without a repeated point whose ends are at distance 1 are the U-turns -/
theorem three_steps {a b c : Nat} (ha : a < 6) (hb : b < 6) (hc : c < 6)
    (h1 : unit a + unit b ≠ 0) (h2 : unit b + unit c ≠ 0)
    (h3 : Adj 0 (unit a + unit b + unit c)) : c = rev a ∧ axis b ≠ axis a := by
  have key : ∀ a b c : Fin 6, unit a.val + unit b.val ≠ 0 → unit b.val + unit c.val ≠ 0 →
      (0 - (unit a.val + unit b.val + unit c.val).x).natAbs + (0 - (unit a.val + unit b.val + unit c.val).y).natAbs +
        (0 - (unit a.val + unit b.val + unit c.val).z).natAbs = 1 →
      c.val = rev a.val ∧ axis b.val ≠ axis a.val := by
    decide
  exact key ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ h1 h2 h3

/-- **a chord of length 1 across three steps of a polygon reached from an irreducible `w` is impossible** -/
theorem no_shortcut {w n c} (h : Poly w n c) (hw : w.length = n) (hirr : Irred w) (hn : 6 ≤ n)
    (s : Nat) (hadj : Adj (c (s % n)) (c ((s + 3) % n))) : False := by
  have h1 := poly_rot (by omega) h s
  obtain ⟨hd, u, t, ⟨hr, hl, hc, h6⟩, hs⟩ := h1
  have m : ∀ k < n, k % n = k := fun k hk => Nat.mod_eq_of_lt hk
  have e : ∀ k, k < 3 → c ((k + 1 + s) % n) = c ((k + s) % n) + unit (dir u k) := by
    intro k hk
    have := edge (c := fun i => c ((i + s) % n)) hl hc hs k (by omega)
    simpa only [m (k + 1) (by omega)] using this
  have e0 := e 0 (by omega)
  have e1 := e 1 (by omega)
  have e2 := e 2 (by omega)
  simp only [show 0 + 1 + s = 1 + s by omega, Nat.zero_add] at e0
  simp only [show 1 + 1 + s = 2 + s by omega] at e1
  simp only [show 2 + 1 + s = 3 + s by omega] at e2
  have ne02 : c ((2 + s) % n) ≠ c ((0 + s) % n) := fun hh => by
    have := hd 2 (by omega) 0 (by omega) hh; omega
  have ne13 : c ((3 + s) % n) ≠ c ((1 + s) % n) := fun hh => by
    have := hd 3 (by omega) 1 (by omega) hh; omega
  rw [Nat.zero_add] at ne02
  have ha : dir u 0 < 6 := dir_lt u h6 0 (by omega)
  have hb : dir u 1 < 6 := dir_lt u h6 1 (by omega)
  have hcc : dir u 2 < 6 := dir_lt u h6 2 (by omega)
  have hz1 : unit (dir u 0) + unit (dir u 1) ≠ 0 := by
    intro hz
    apply ne02
    have hx := congrArg V3.x hz; have hy := congrArg V3.y hz; have hzz := congrArg V3.z hz
    simp at hx hy hzz
    rw [e1, e0]; apply V3.ext' <;> simp <;> omega
  have hz2 : unit (dir u 1) + unit (dir u 2) ≠ 0 := by
    intro hz
    apply ne13
    have hx := congrArg V3.x hz; have hy := congrArg V3.y hz; have hzz := congrArg V3.z hz
    simp at hx hy hzz
    rw [e2, e1]; apply V3.ext' <;> simp <;> omega
  have hsum : Adj 0 (unit (dir u 0) + unit (dir u 1) + unit (dir u 2)) := by
    rw [show s + 3 = 3 + s by omega, e2, e1, e0] at hadj
    unfold Adj at hadj ⊢
    simp only [V3.add_x, V3.add_y, V3.add_z, V3.zero_x, V3.zero_y, V3.zero_z] at hadj ⊢
    omega
  obtain ⟨hrev, hax⟩ := three_steps ha hb hcc hz1 hz2 hsum
  have hmove := Reach.uturn 0 hr (by omega) (by omega) hax hrev
  have hlen := length_removeUturn u 0 (by omega)
  have := (hirr _ hmove).1
  omega

end U2rs.Red
