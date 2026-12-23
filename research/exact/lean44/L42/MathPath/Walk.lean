/-
  The GW3 walk tests of the kernel (rcFull / rcFast).  A walk state after d steps is a longer head, and the
  completion of a node is itself one of the walks, so a test is sound when every completion passes it.

  * `wc_sorted`         the axis-count test (`wc_pass`): per-axis lower bounds fit under sorted counts.
  * `walk_parity`       a walk of unit steps has the parity of the distance it covers.
  * `detour`            the site-to-site cost of the heuristic: distance, plus 2 unless a shortest path can leave
                        the one and enter the other through free cells.
  * `path_cost_le`      any walk that visits the sites is at least as long as the path through them in visiting order,
                        for every cost that bounds the walk between two visits.  No triangle inequality is used, so
                        any set of obligations and any choice of one cell per obligation may be taken (-gwk, -gwsel).
  * `memo_mono`         dominance memo: a failed state also fails with larger axis counts.
-/
import L42.MathPath.Pruned

set_option autoImplicit false

namespace Lean42.MathPath
open Lean42 Lean42.Spec Lean42.LemmaM

/-! ## The axis-count test -/

/-- The counts of a representative are sorted (z ≤ y ≤ x); if each is at least the bound f, the sorted
    bound of `wc_pass` holds. -/
theorem wc_sorted {cx cy cz fx fy fz N : ℕ} (hzy : cz ≤ cy) (hyx : cy ≤ cx) (hN : cx + cy + cz = N)
    (hx : fx ≤ cx) (hy : fy ≤ cy) (hz : fz ≤ cz) : max fx (max fy fz) + max fy fz + fz ≤ N := by
  omega

/-! ## Parity and the detour cost -/

/-- every step of f below n has length exactly 1 -/
def ExactWalk (f : ℕ → V3) (n : ℕ) : Prop := ∀ t, t < n → dist1 (f (t + 1)) (f t) = 1

theorem ExactWalk.uwalk {f : ℕ → V3} {n : ℕ} (h : ExactWalk f n) : UWalk f n :=
  fun t ht => le_of_eq (h t ht)

def csum (v : V3) : ℤ := v.x + v.y + v.z

theorem dist1_parity (u v : V3) : (dist1 u v) % 2 = (csum u - csum v) % 2 := by
  unfold dist1 csum
  rcases abs_cases (u.x - v.x) with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
  rcases abs_cases (u.y - v.y) with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
  rcases abs_cases (u.z - v.z) with ⟨hz, _⟩ | ⟨hz, _⟩ <;>
  rw [hx, hy, hz] <;> omega

theorem walk_parity {f : ℕ → V3} {n : ℕ} (hf : ExactWalk f n) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    ((b : ℤ) - a) % 2 = (dist1 (f a) (f b)) % 2 := by
  have key : ∀ b, a ≤ b → b ≤ n → ((b : ℤ) - a) % 2 = (csum (f b) - csum (f a)) % 2 := by
    intro b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; simp
    | succ b _ ih =>
      intro hb
      have h1 := ih (by omega)
      have h2 := dist1_parity (f (b + 1)) (f b)
      rw [hf b (by omega)] at h2
      push_cast
      omega
  rw [dist1_parity, key b hab hb]
  omega

/-- a shortest path from j to k can leave j into a free cell -/
def Exit (free : V3 → Prop) (j k : V3) : Prop := ∃ u, dist1 u j = 1 ∧ dist1 u k = dist1 j k - 1 ∧ free u
/-- a shortest path from j to k can enter k from a free cell -/
def Enter (free : V3 → Prop) (j k : V3) : Prop := ∃ u, dist1 u k = 1 ∧ dist1 j u = dist1 j k - 1 ∧ free u

open Classical in
/-- the cost `d_chunk` puts between two sites -/
noncomputable def detourCost (free : V3 → Prop) (j k : V3) : ℤ :=
  if j = k then 0 else dist1 j k + (if Exit free j k ∧ Enter free j k then 0 else 2)

theorem dist1_eq_zero {u v : V3} (h : dist1 u v = 0) : u = v := by
  unfold dist1 at h
  have h1 := abs_nonneg (u.x - v.x)
  have h2 := abs_nonneg (u.y - v.y)
  have h3 := abs_nonneg (u.z - v.z)
  have hx : u.x = v.x := by
    have : |u.x - v.x| = 0 := by omega
    have := abs_eq_zero.mp this; omega
  have hy : u.y = v.y := by
    have : |u.y - v.y| = 0 := by omega
    have := abs_eq_zero.mp this; omega
  have hz : u.z = v.z := by
    have : |u.z - v.z| = 0 := by omega
    have := abs_eq_zero.mp this; omega
  cases u; cases v
  simp only at hx hy hz
  rw [hx, hy, hz]

/-- **The detour bound.**  If the walk's cells between two visits (ends included) are free, the time between the
    visits is at least `detourCost`. -/
theorem detour {f : ℕ → V3} {n : ℕ} (hf : ExactWalk f n) (free : V3 → Prop) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n)
    (hfree : ∀ t, a ≤ t → t ≤ b → free (f t)) : detourCost free (f a) (f b) ≤ (b : ℤ) - a := by
  have hd := tr_walk_bound f n hf.uwalk a b hab hb
  unfold detourCost
  split
  · omega
  rename_i hne
  split
  · omega
  rename_i hno
  have hpar := walk_parity hf a b hab hb
  have h0 : 0 < dist1 (f a) (f b) :=
    lt_of_le_of_ne (tr_dist_nonneg _ _) fun h => hne (dist1_eq_zero h.symm)
  have hlt : a < b := by
    rcases eq_or_lt_of_le hab with h | h
    · exact absurd (by rw [h]) hne
    · exact h
  by_contra hc
  -- otherwise the walk between the visits is a shortest path, so it leaves and enters as `Exit` and `Enter` say
  have heq : (b : ℤ) - a = dist1 (f a) (f b) := by omega
  apply hno
  constructor
  · refine ⟨f (a + 1), hf a (by omega), ?_, hfree _ (by omega) (by omega)⟩
    have h1 := tr_walk_bound f n hf.uwalk (a + 1) b (by omega) hb
    have h2 := tr_dist_tri (f a) (f (a + 1)) (f b)
    have h3 : dist1 (f a) (f (a + 1)) = 1 := by rw [tr_dist_comm]; exact hf a (by omega)
    push_cast at h1
    omega
  · have hb1 : b - 1 + 1 = b := by omega
    have hstep : dist1 (f (b - 1)) (f b) = 1 := by
      have := hf (b - 1) (by omega)
      rw [hb1, tr_dist_comm] at this; exact this
    refine ⟨f (b - 1), hstep, ?_, hfree _ (by omega) (by omega)⟩
    have h1 := tr_walk_bound f n hf.uwalk a (b - 1) (by omega) (by omega)
    have h2 := tr_dist_tri (f a) (f (b - 1)) (f b)
    omega

/-! ## A walk is as long as the path through its visits -/

/-- cost of the path through the cells f t, t running over the visit times -/
def timeCost (c : V3 → V3 → ℤ) (f : ℕ → V3) : List ℕ → ℤ
  | a :: b :: l => c (f a) (f b) + timeCost c f (b :: l)
  | _ => 0

/-- **Any choice of sites.**  Visit times in increasing order, ending at or before n: the path through the visited
    cells costs no more than the walk, for every cost that bounds the walk between two visits. -/
theorem path_cost_le (c : V3 → V3 → ℤ) (f : ℕ → V3) (n : ℕ)
    (hc : ∀ a b, a ≤ b → b ≤ n → c (f a) (f b) ≤ (b : ℤ) - a) :
    ∀ (l : List ℕ) (a : ℕ), (a :: l).Pairwise (· ≤ ·) → (∀ t ∈ a :: l, t ≤ n) →
      timeCost c f (a :: l) ≤ (n : ℤ) - a := by
  intro l
  induction l with
  | nil =>
    intro a _ hn
    have := hn a List.mem_cons_self
    simp only [timeCost]; omega
  | cons b l ih =>
    intro a hs hn
    have hs' := List.pairwise_cons.mp hs
    have hab : a ≤ b := hs'.1 b List.mem_cons_self
    have h1 := hc a b hab (hn b (by simp))
    have h2 := ih b hs'.2 (fun t ht => hn t (List.mem_cons_of_mem _ ht))
    simp only [timeCost]; omega

/-! ## The dominance memo -/

/-- `Ok s a`: some continuation from walk state s with axis counts a passes every later test.  If later tests only
    get stricter with larger counts, a state that failed with a also fails with any a' ≥ a, so it may be skipped. -/
theorem memo_mono {S A : Type} [Preorder A] (Ok : S → A → Prop) (mono : ∀ s a a', a ≤ a' → Ok s a' → Ok s a)
    (s : S) (a a' : A) (hle : a ≤ a') (failed : ¬Ok s a) : ¬Ok s a' :=
  fun h => failed (mono s a a' hle h)

/-! ## The gap of a node as a walk -/

open L42 L42.SP

theorem exact_vtx {w : List ℕ} (hw : IsPolygon w) : ExactWalk (vtx w) w.length := by
  intro t ht
  rw [LemmaM.vtx_succ w t ht]
  exact Tauz.unit_step _ (dir_lt6 hw _) _

/-- a shortest word never doubles back: no `x x̄` -/
theorem no_back {w : List ℕ} (hw : IsPolygon w) {i : ℕ} (hi : i + 2 ≤ w.length) : dir w (i + 1) ≠ rev (dir w i) := by
  intro h
  have e : vtx w (i + 2) = vtx w i := by
    rw [LemmaM.vtx_succ w (i + 1) (by omega), h, LemmaM.vtx_succ w i (by omega),
      L42.SP.unit_rev _ (dir_lt6 hw _)]
    have : ∀ a b : V3, a + b - b = a := fun a b => by
      have hx : (a + b - b).x = a.x := by simp only [V3.sub_x, V3.add_x]; omega
      have hy : (a + b - b).y = a.y := by simp only [V3.sub_y, V3.add_y]; omega
      have hz : (a + b - b).z = a.z := by simp only [V3.sub_z, V3.add_z]; omega
      generalize a + b - b = c at hx hy hz ⊢
      cases a; cases c
      simp only at hx hy hz
      rw [hx, hy, hz]
    exact this _ _
  have h4 := hw.1
  rcases Nat.lt_or_eq_of_le hi with h2 | h2
  · have := L42.SP.vtx_inj hw.2.2.2 (a := i + 2) (b := i) h2 (by omega) e
    omega
  · rw [h2, hw.2.2.1, ← LemmaM.vtx_zero w] at e
    have := L42.SP.vtx_inj hw.2.2.2 (a := 0) (b := i) (by omega) (by omega) e
    omega

/-- a shortest word of an irreducible class has no U-shape `x y x̄` (nor `x x x̄`) -/
theorem no_hook {w : List ℕ} (hw : IsPolygon w) (hirr : Irred w) (h6 : 6 ≤ w.length) {i : ℕ}
    (hi : i + 3 ≤ w.length) : dir w (i + 2) ≠ rev (dir w i) := by
  intro h
  by_cases hax : axis (dir w (i + 1)) = axis (dir w i)
  · have d0 := dir_lt6 hw i
    have d1 := dir_lt6 hw (i + 1)
    have : dir w (i + 1) = dir w i ∨ dir w (i + 1) = rev (dir w i) := by
      revert hax d0 d1
      generalize dir w (i + 1) = b
      generalize dir w i = a
      intro hax d0 d1
      interval_cases a <;> interval_cases b <;> revert hax <;> decide
    rcases this with h1 | h1
    · exact no_back hw (i := i + 1) (by omega) (by rw [show i + 1 + 1 = i + 2 by omega, h, h1])
    · exact no_back hw (i := i) (by omega) h1
  · have hr := (hirr _ (Reach.uturn i Reach.refl h6 hi hax h)).1
    unfold removeUturn at hr
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, List.length_drop] at hr
    omega

/-- the cells no head or tail vertex occupies -/
def FreeAt (w : List ℕ) (H T : ℕ) (x : V3) : Prop := ∀ i, i < w.length → (i ≤ H ∨ w.length - T ≤ i) → vtx w i ≠ x

theorem free_interior {w : List ℕ} (hw : IsPolygon w) {H T t : ℕ} (h1 : H < t) (h2 : t < w.length - T) :
    FreeAt w H T (vtx w t) := by
  intro i hi hp he
  have := L42.SP.vtx_inj hw.2.2.2 (a := i) (b := t) hi (by omega) he
  omega

/-- **The walk heuristic.**  For any set `obs` of open obligations (so for any cap and any selection, `-gwk`,
    `-gwsel`), the completion visits, at increasing times inside the gap, a new obligation each time, and the path
    head → those cells, with the detour cost, is no longer than the walk up to the last of them. -/
theorem gap_heuristic {w : List ℕ} (hw : IsPolygon w) {H T : ℕ} (hHT : H + T < w.length) (obs : List (List V3))
    (hob : ∀ ob ∈ obs, ∃ x ∈ ob, x ∈ vset w) (hfree : ∀ ob ∈ obs, ∀ x ∈ ob, FreeAt w H T x) :
    ∃ l : List ℕ, l.Pairwise (· < ·) ∧ (∀ t ∈ l, H < t ∧ t < w.length - T) ∧
      (∀ ob ∈ obs, ∃ t ∈ l, vtx w t ∈ ob) ∧
      (∀ t ∈ l, ∃ ob ∈ obs, vtx w t ∈ ob ∧ ∀ s, H < s → s < t → vtx w s ∉ ob) ∧
      ∀ t1 rest, l = t1 :: rest →
        dist1 (vtx w H) (vtx w t1) + timeCost (detourCost (FreeAt w H T)) (vtx w) l ≤ ((l.getLastD H : ℕ) : ℤ) - H := by
  classical
  let First : ℕ → Prop := fun t => H < t ∧ t < w.length - T ∧
    ∃ ob ∈ obs, vtx w t ∈ ob ∧ ∀ s, H < s → s < t → vtx w s ∉ ob
  refine ⟨(List.range w.length).filter (fun t => decide (First t)), ?_, ?_, ?_, ?_, ?_⟩
  · exact List.Pairwise.filter _ List.pairwise_lt_range
  · intro t ht
    have := of_decide_eq_true (List.mem_filter.mp ht).2
    exact ⟨this.1, this.2.1⟩
  · intro ob ho
    have hex : ∃ t, H < t ∧ t < w.length - T ∧ vtx w t ∈ ob := by
      obtain ⟨x, hx, hv⟩ := hob ob ho
      obtain ⟨i, hi, he⟩ := (Lean42.Spec.mem_vset _ _).1 hv
      have hf := hfree ob ho x hx i hi
      refine ⟨i, ?_, ?_, he ▸ hx⟩
      · by_contra hc; exact hf (Or.inl (by omega)) he
      · by_contra hc; exact hf (Or.inr (by omega)) he
    have h1 := Nat.find_spec hex
    refine ⟨Nat.find hex, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ?_⟩, h1.2.2⟩
    refine ⟨h1.1, h1.2.1, ob, ho, h1.2.2, fun s hs hlt hmem => ?_⟩
    exact Nat.find_min hex hlt ⟨hs, by omega, hmem⟩
  · intro t ht
    exact (of_decide_eq_true (List.mem_filter.mp ht).2).2.2
  · intro t1 rest hl
    have hs : ((List.range w.length).filter (fun t => decide (First t))).Pairwise (· < ·) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    have hmem : ∀ t ∈ t1 :: rest, H < t ∧ t < w.length - T := by
      intro t ht
      rw [← hl] at ht
      have := of_decide_eq_true (List.mem_filter.mp ht).2
      exact ⟨this.1, this.2.1⟩
    rw [hl] at hs ⊢
    have hle : (t1 :: rest).Pairwise (· ≤ ·) := hs.imp (fun h => le_of_lt h)
    have hlast : (t1 :: rest).getLastD H ∈ t1 :: rest := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
      exact List.getLast_mem _
    set L := (t1 :: rest).getLastD H with hL
    have hL2 := hmem L hlast
    have hbound : ∀ t ∈ t1 :: rest, t ≤ L := by
      intro t ht
      have e : L = (t1 :: rest).getLast (List.cons_ne_nil _ _) := by
        rw [hL, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]; rfl
      rw [e]
      exact List.Pairwise.rel_getLast hle ht
    have h1 := hmem t1 List.mem_cons_self
    have hfirst := tr_walk_bound (vtx w) w.length (exact_vtx hw).uwalk H t1 (by omega) (by omega)
    have hpath : timeCost (detourCost (FreeAt w H T)) (vtx w) (t1 :: rest) ≤ (L : ℤ) - t1 := by
      -- the walk restricted to the interior of the gap
      have hc : ∀ a b, a ≤ b → b ≤ L → t1 ≤ a →
          detourCost (FreeAt w H T) (vtx w a) (vtx w b) ≤ (b : ℤ) - a := by
        intro a b hab hb ha
        exact detour (exact_vtx hw) _ a b hab (by omega)
          (fun t h3 h4 => free_interior hw (by omega) (by omega))
      have : ∀ (l : List ℕ) (a : ℕ), (a :: l).Pairwise (· ≤ ·) → t1 ≤ a → (∀ t ∈ a :: l, t ≤ L) →
          timeCost (detourCost (FreeAt w H T)) (vtx w) (a :: l) ≤ (L : ℤ) - a := by
        intro l
        induction l with
        | nil => intro a _ _ hn; have := hn a List.mem_cons_self; simp only [timeCost]; omega
        | cons b l ih =>
          intro a hp ha hn
          have hp' := List.pairwise_cons.mp hp
          have hab : a ≤ b := hp'.1 b List.mem_cons_self
          have e1 := hc a b hab (hn b (by simp)) ha
          have e2 := ih b hp'.2 (by omega) (fun t ht => hn t (List.mem_cons_of_mem _ ht))
          simp only [timeCost]; omega
      exact this rest t1 hle le_rfl hbound
    omega

/-- **The tail leg.**  From a cell visited at time a in the gap, either the tail is one step away, or the walk
    passes the cell two steps before the tail (`ent_dist`). -/
theorem tail_leg {w : List ℕ} (hw : IsPolygon w) {T a : ℕ} (ha : a < w.length - T) :
    a + 1 = w.length - T ∨
      dist1 (vtx w a) (vtx w (w.length - T - 2)) + 2 ≤ ((w.length - T : ℕ) : ℤ) - a := by
  rcases Nat.lt_or_ge (a + 1) (w.length - T) with h | h
  · right
    have := tr_walk_bound (vtx w) w.length (exact_vtx hw).uwalk a (w.length - T - 2) (by omega) (by omega)
    omega
  · left; omega

end Lean42.MathPath
