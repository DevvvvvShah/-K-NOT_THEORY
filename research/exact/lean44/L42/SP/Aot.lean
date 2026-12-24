/-
  L42.SP.Aot — soundness of the axis-ordered travel test `aotOk` (search tag: DMON5 with travel).

  Setting: w has `Survive`, N = w.length <= maxN, and the node has H head and T tail letters (H + T < N).
  The gap walk of w is v_H, v_{H+1}, ..., v_{N-T}: it starts at Hd = v_H and ends at Tl = v_{N-T}.
  Every pending obligation has a site v_p with H < p < N - T.

  Fix an axis q and write g t for the q-coordinate of v_t.
  1. `tv_count`: the number of letters on axis q among w_a, ..., w_{a+n-1} equals the total variation
     tv g a n = |g(a+1) - g a| + ... + |g(a+n) - g(a+n-1)|, because a letter on axis q changes g by
     one and any other letter leaves g unchanged.
  2. `trav_le`: if the walk takes the values lo and hi (lo <= g a, g b <= hi), then it makes at least
     `trav (g a) (g b) lo hi` steps on axis q: it visits lo and hi in some order, and
     tv >= |lo - g a| + |hi - lo| + |g b - hi| (or the same with lo and hi exchanged), by `tv_path`.
  3. `axNeed_le`: the range computed by `sglRange` is attained by the walk (every single site is a
     vertex of the gap), and for each other obligation one of its sites is a vertex of the gap, so the
     minimum of `minTrav` over its sites is at most the travel with that site; hence `axNeed` <= tv.
  4. `count_even`: the count of letters on axis q in w is even.  The total variation is congruent to
     the total change g N - g 0 mod 2 (|d| and d have the same parity), and g N = g 0 since w closes.
  5. `aotOk_gap`: the final count F_q = (placed count) + (gap count) is even and at least
     placed count + axNeed, so at least L_q = evenUp (placed count + axNeed).  DMON5 gives
     F_z <= F_y <= F_x, and F_x + F_y + F_z = N.  So F_z >= L_z, F_y >= max L_y F_z >= max L_y L_z = y,
     F_x >= max L_x y = x, and x + y + L_z <= N: the test passes.
-/
import L42.SP.State

namespace L42.SP
open Lean42.Spec L42

/-! ## 1. Letter counts on an axis are total variations of the coordinate -/

/-- a coordinate functional: f is additive on unit steps, and |f (unit d)| is 1 on axis A, else 0 -/
structure IsCoord' (f : V3 → Int) (A : Nat) : Prop where
  add : ∀ v d, f (v + unit d) = f v + f (unit d)
  unit : ∀ d, d < 6 → ((f (unit d)).natAbs : Int) = if axis d = A then 1 else 0

theorem isCoord_x : IsCoord' (fun v => v.x) 0 :=
  ⟨fun _ _ => rfl, fun d hd => by
    rcases six_cases hd with h | h | h | h | h | h <;> subst h <;> decide⟩
theorem isCoord_y' : IsCoord' (fun v => v.y) 1 :=
  ⟨fun _ _ => rfl, fun d hd => by
    rcases six_cases hd with h | h | h | h | h | h <;> subst h <;> decide⟩
theorem isCoord_z' : IsCoord' (fun v => v.z) 2 :=
  ⟨fun _ _ => rfl, fun d hd => by
    rcases six_cases hd with h | h | h | h | h | h <;> subst h <;> decide⟩

theorem take_drop_succ (w : List Nat) {a n : Nat} (h : a + n < w.length) :
    (w.drop a).take (n + 1) = (w.drop a).take n ++ [dir w (a + n)] := by
  rw [List.take_succ, List.getElem?_drop, List.getElem?_eq_getElem h]
  unfold dir
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem tv_count {w : List Nat} (h6 : ∀ d ∈ w, d < 6) {f : V3 → Int} {A : Nat} (hf : IsCoord' f A)
    (a : Nat) : ∀ n, a + n ≤ w.length →
    tv (fun t => f (vtx w t)) a n = (countAxis A ((w.drop a).take n) : Int)
  | 0, _ => by simp [tv, countAxis]
  | n + 1, h => by
    rw [tv, tv_count h6 hf a n (by omega), take_drop_succ w (by omega), countAxis_append,
      countAxis_single, show a + n + 1 = (a + n) + 1 by omega, vtx_succ (by omega), hf.add,
      show f (vtx w (a + n)) + f (unit (dir w (a + n))) - f (vtx w (a + n)) = f (unit (dir w (a + n)))
        by omega, hf.unit _ (dir_lt h6 _)]
    split <;> simp

/-! ## 4. Parity -/

theorem tv_parity (g : Nat → Int) (a : Nat) : ∀ n, (tv g a n - (g (a + n) - g a)) % 2 = 0
  | 0 => by simp [tv]
  | n + 1 => by
    have ih := tv_parity g a n
    rw [tv, show a + (n + 1) = a + n + 1 by omega]
    omega

theorem count_even {w : List Nat} (hp : IsPolygon w) {f : V3 → Int} {A : Nat} (hf : IsCoord' f A) :
    countAxis A w % 2 = 0 := by
  have h := tv_count hp.2.1 hf 0 w.length (by omega)
  rw [List.drop_zero, List.take_length] at h
  have hq := tv_parity (fun t => f (vtx w t)) 0 w.length
  simp only [Nat.zero_add] at hq
  rw [hp.2.2.1, vtx_zero, h] at hq
  omega

/-! ## 2. One-dimensional travel -/

theorem trav_le (g : Nat → Int) (a n : Nat) {lo hi : Int}
    (hl : Att g a (a + n) lo) (hh : Att g a (a + n) hi)
    (h1 : lo ≤ g a) (h2 : lo ≤ g (a + n)) (h3 : g a ≤ hi) (h4 : g (a + n) ≤ hi) :
    trav (g a) (g (a + n)) lo hi ≤ tv g a n := by
  obtain ⟨tl, htl1, htl2, htl⟩ := hl
  obtain ⟨th, hth1, hth2, hth⟩ := hh
  unfold trav
  by_cases ho : tl ≤ th
  · have := tv_path g htl1 ho hth2
    rw [htl, hth] at this
    omega
  · have := tv_path g hth1 (Nat.le_of_lt (Nat.lt_of_not_le ho)) htl2
    rw [htl, hth] at this
    omega

/-! ## 3. The travel bound of one axis -/

section
variable (co : Nat → Int) (P : Nat → Nat) (g : Nat → Int) (a b : Nat)

/-- the hypotheses on an obligation list: every obligation has a site P m with a <= m <= b, and the
    coordinate of P m is g m -/
def SitesIn (pl : List Ob) : Prop := ∀ ob ∈ pl, ∃ s ∈ ob, ∃ m, a ≤ m ∧ m ≤ b ∧ s = P m

/-- the range invariant: lo and hi are attained by g on [a, b] and contain g a and g b -/
def RangeOK (lo hi : Int) : Prop :=
  Att g a b lo ∧ Att g a b hi ∧ lo ≤ g a ∧ lo ≤ g b ∧ g a ≤ hi ∧ g b ≤ hi

variable {co P g a b}

theorem sglRange_ok (hco : ∀ m, a ≤ m → m ≤ b → co (P m) = g m) :
    ∀ (pl : List Ob) (lo hi : Int), SitesIn P a b pl → RangeOK g a b lo hi →
      RangeOK g a b (sglRange co pl lo hi).1 (sglRange co pl lo hi).2
  | [], lo, hi, _, hr => by unfold sglRange; exact hr
  | ob :: rest, lo, hi, hs, hr => by
    have hs' : SitesIn P a b rest := fun o h => hs o (List.mem_cons_of_mem _ h)
    unfold sglRange
    split
    · rename_i s
      obtain ⟨x, hx, m, hm1, hm2, hxm⟩ := hs [s] List.mem_cons_self
      rw [List.mem_singleton] at hx
      subst hx
      have hat : Att g a b (co x) := ⟨m, hm1, hm2, by rw [hxm, hco m hm1 hm2]⟩
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
      refine sglRange_ok hco rest _ _ hs' ⟨r1.min hat, r2.max hat, ?_, ?_, ?_, ?_⟩ <;> omega
    · exact sglRange_ok hco rest lo hi hs' hr

theorem minTrav_le {ca cb lo hi : Int} : ∀ (ob : List Nat) (s : Nat), s ∈ ob →
    minTrav co ca cb lo hi ob ≤ trav ca cb (min lo (co s)) (max hi (co s))
  | [], _, h => absurd h (List.not_mem_nil)
  | x :: rest, s, h => by
    unfold minTrav
    rcases List.mem_cons.1 h with h | h
    · subst h; omega
    · have := minTrav_le (ca := ca) (cb := cb) (lo := lo) (hi := hi) rest s h; omega

theorem multiNeed_le (hab : a ≤ b) (hco : ∀ m, a ≤ m → m ≤ b → co (P m) = g m) {lo hi : Int}
    (hr : RangeOK g a b lo hi) :
    ∀ (pl : List Ob), SitesIn P a b pl → multiNeed co (g a) (g b) lo hi pl ≤ tv g a (b - a)
  | [], _ => by
    unfold multiNeed
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
    have e : a + (b - a) = b := by omega
    have := trav_le g a (b - a) (lo := lo) (hi := hi) (by rw [e]; exact r1) (by rw [e]; exact r2)
      r3 (by rw [e]; exact r4) r5 (by rw [e]; exact r6)
    rw [e] at this; exact this
  | ob :: rest, hs => by
    have hs' : SitesIn P a b rest := fun o h => hs o (List.mem_cons_of_mem _ h)
    have ih := multiNeed_le hab hco hr rest hs'
    unfold multiNeed
    split
    · exact ih
    · obtain ⟨x, hx, m, hm1, hm2, hxm⟩ := hs ob List.mem_cons_self
      have hm := minTrav_le (co := co) (ca := g a) (cb := g b) (lo := lo) (hi := hi) ob x hx
      have hat : Att g a b (co x) := ⟨m, hm1, hm2, by rw [hxm, hco m hm1 hm2]⟩
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
      have e : a + (b - a) = b := by omega
      have ht := trav_le g a (b - a) (lo := min lo (co x)) (hi := max hi (co x))
        (by rw [e]; exact r1.min hat) (by rw [e]; exact r2.max hat) (by omega) (by rw [e]; omega)
        (by omega) (by rw [e]; omega)
      rw [e] at ht
      omega

theorem axNeed_le (hab : a ≤ b) (hco : ∀ m, a ≤ m → m ≤ b → co (P m) = g m) (pl : List Ob)
    (hs : SitesIn P a b pl) : axNeed co (P a) (P b) pl ≤ tv g a (b - a) := by
  unfold axNeed
  rw [hco a (Nat.le_refl _) hab, hco b hab (Nat.le_refl _)]
  have ha : Att g a b (g a) := ⟨a, Nat.le_refl _, hab, rfl⟩
  have hb : Att g a b (g b) := ⟨b, hab, Nat.le_refl _, rfl⟩
  have h0 : RangeOK g a b (min (g a) (g b)) (max (g a) (g b)) :=
    ⟨ha.min hb, ha.max hb, by omega, by omega, by omega, by omega⟩
  exact multiNeed_le hab hco (sglRange_ok hco pl _ _ hs h0) pl hs

end

/-! ## 5. The test passes at w's node -/

theorem evenUp_le {n F : Int} (h : n ≤ F) (hF : F % 2 = 0) : evenUp n ≤ F := by
  unfold evenUp; omega

section
variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
include hS hN

/-- the gap's count of letters on an axis bounds that axis' travel need -/
theorem axNeed_gap {f : V3 → Int} {A : Nat} (hf : IsCoord' f A) {co : Nat → Int}
    (hco : ∀ v, InB v → co (pk v) = f v) {H T : Nat} (hH : H + T < w.length) (pl : List Ob)
    (hpl : ∀ ob ∈ pl, ∃ x ∈ ob, Gap w H T x) :
    axNeed co (Pv w H) (Pv w (w.length - T)) pl ≤ (countAxis A (gapL w H T) : Int) := by
  have hs : SitesIn (Pv w) H (w.length - T) pl := by
    intro ob hob
    obtain ⟨x, hx, p, hp1, hp2, he⟩ := hpl ob hob
    exact ⟨x, hx, p, by omega, by omega, he⟩
  have h := axNeed_le (co := co) (P := Pv w) (g := fun t => f (vtx w t)) (by omega)
    (fun m _ hm2 => hco _ (vtx_inB hS hN (by omega))) pl hs
  rw [tv_count hS.1.2.1 hf H (w.length - T - H) (by omega)] at h
  unfold gapL
  exact h

/-- `aotOk` holds at w's node, with the counts of the placed letters -/
theorem aotOk_gap {H T : Nat} (hH : H + T < w.length) (pl : List Ob)
    (hpl : ∀ ob ∈ pl, ∃ x ∈ ob, Gap w H T x) :
    aotOk w.length (cntOf (placed w H T)) (Pv w H) (Pv w (w.length - T)) pl = true := by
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
  have L0 := evenUp_le (n := (countAxis 0 (placed w H T) : Int) + axNeed cx (Pv w H) (Pv w (w.length - T)) pl)
    (F := (countAxis 0 w : Int)) (by omega) (by omega)
  have L1 := evenUp_le (n := (countAxis 1 (placed w H T) : Int) + axNeed cy (Pv w H) (Pv w (w.length - T)) pl)
    (F := (countAxis 1 w : Int)) (by omega) (by omega)
  have L2 := evenUp_le (n := (countAxis 2 (placed w H T) : Int) + axNeed cz (Pv w H) (Pv w (w.length - T)) pl)
    (F := (countAxis 2 w : Int)) (by omega) (by omega)
  unfold aotOk cntOf
  simp only [decide_eq_true_eq]
  omega

end

end L42.SP
