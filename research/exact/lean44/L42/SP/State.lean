/-
  L42.SP.State — the node of the search that belongs to a word w, and the invariant `Good`.

  For a word w of length N, a node with H head letters and T tail letters (H + T < N) is w's node when
  * the head lists are `hpW w H` = v_H, ..., v_0 and `hdW w H` = w_{H-1}, ..., w_0;
  * the tail lists are `tpW w T` = v_{N-T}, ..., v_N and `tdW w T` = w_{N-T}, ..., w_{N-1};
  * the counts are those of the placed letters w_0 ... w_{H-1} and w_{N-T} ... w_{N-1};
  * every pending obligation has a site v_p of the gap, H < p < N - T;
  * the occupancy array holds exactly the placed vertices v_i, i <= H or i >= N - T.
  The search only reads the lists through `headD`, `getD` and the cyclic views `backL`, `backV`, `fwdL`,
  `fwdV`; the lemmas below express those reads as letters and vertices of w with indices mod N.
-/
import L42.SP.Obl

namespace L42.SP
open Lean42.Spec L42

def hpW (w : List Nat) (H : Nat) : List Nat := (List.range (H + 1)).reverse.map (Pv w)
def hdW (w : List Nat) (H : Nat) : List Nat := (List.range H).reverse.map (dir w)
def tpW (w : List Nat) (T : Nat) : List Nat := (List.range (T + 1)).map fun k => Pv w (w.length - T + k)
def tdW (w : List Nat) (T : Nat) : List Nat := (List.range T).map fun k => dir w (w.length - T + k)

/-- the counts of a list of letters -/
def cntOf (L : List Nat) : Cnt := ⟨countAxis 0 L, countAxis 1 L, countAxis 2 L⟩

/-- the letters placed at a node: w_0 ... w_{H-1} and w_{N-T} ... w_{N-1} -/
def placed (w : List Nat) (H T : Nat) : List Nat := w.take H ++ w.drop (w.length - T)

/-- x is a vertex v_p of the gap, H < p < N - T: a vertex that the rest of the search still has to place -/
def Gap (w : List Nat) (H T : Nat) (x : Nat) : Prop := ∃ p, H < p ∧ p < w.length - T ∧ x = Pv w p

/-- the occupancy test f holds exactly at the placed vertices v_i, i <= H or i >= N - T -/
def OccIs (w : List Nat) (H T : Nat) (f : Nat → Bool) : Prop :=
  ∀ q, f q = true ↔ ∃ i, (i ≤ H ∨ w.length - T ≤ i) ∧ i ≤ w.length ∧ q = Pv w i

structure Good (w : List Nat) (occ : Array Bool) (s : St) : Prop where
  gap : s.H + s.T < w.length
  hp : s.hp = hpW w s.H
  hd : s.hd = hdW w s.H
  tp : s.tp = tpW w s.T
  td : s.td = tdW w s.T
  c : s.c = cntOf (placed w s.H s.T)
  pend : ∀ ob ∈ s.pend, ∃ x ∈ ob, Gap w s.H s.T x
  size : occ.size = NS
  occ : OccIs w s.H s.T (occAt occ)

/-! ## Reading lists -/

theorem gm (f : Nat → Nat) (n m : Nat) :
    ((List.range n).map f)[m]? = if m < n then some (f m) else none := by
  by_cases h : m < n
  · rw [if_pos h, List.getElem?_map, List.getElem?_range h]; rfl
  · rw [if_neg h, List.getElem?_eq_none (by simp; omega)]

theorem gmr (f : Nat → Nat) (n m : Nat) :
    ((List.range n).reverse.map f)[m]? = if m < n then some (f (n - 1 - m)) else none := by
  by_cases h : m < n
  · rw [if_pos h, List.getElem?_map, List.getElem?_reverse (by simp; omega),
      List.getElem?_range (by simp; omega)]
    simp
  · rw [if_neg h, List.getElem?_eq_none (by simp; omega)]

theorem grev (l : List Nat) (m : Nat) :
    l.reverse[m]? = if m < l.length then l[l.length - 1 - m]? else none := by
  by_cases h : m < l.length
  · rw [if_pos h, List.getElem?_reverse h]
  · rw [if_neg h, List.getElem?_eq_none (by simp; omega)]

theorem gapp (l1 l2 : List Nat) (m : Nat) :
    (l1 ++ l2)[m]? = if m < l1.length then l1[m]? else l2[m - l1.length]? := by
  by_cases h : m < l1.length
  · rw [if_pos h, List.getElem?_append_left h]
  · rw [if_neg h, List.getElem?_append_right (by omega)]

theorem headD_eq (l : List Nat) (d : Nat) : l.headD d = (l[0]?).getD d := by
  cases l <;> rfl

theorem getD_eq (l : List Nat) (m d : Nat) : l.getD m d = (l[m]?).getD d :=
  List.getD_eq_getElem?_getD

theorem length_hpW (w : List Nat) (H : Nat) : (hpW w H).length = H + 1 := by simp [hpW]
theorem length_hdW (w : List Nat) (H : Nat) : (hdW w H).length = H := by simp [hdW]
theorem length_tpW (w : List Nat) (T : Nat) : (tpW w T).length = T + 1 := by simp [tpW]
theorem length_tdW (w : List Nat) (T : Nat) : (tdW w T).length = T := by simp [tdW]

theorem g_hpW (w : List Nat) (H m : Nat) :
    (hpW w H)[m]? = if m ≤ H then some (Pv w (H - m)) else none := by
  unfold hpW; rw [gmr]
  by_cases h : m ≤ H
  · rw [if_pos (by omega), if_pos h, show H + 1 - 1 - m = H - m by omega]
  · rw [if_neg (by omega), if_neg h]

theorem g_hdW (w : List Nat) (H m : Nat) :
    (hdW w H)[m]? = if m < H then some (dir w (H - 1 - m)) else none := by
  unfold hdW; rw [gmr]

theorem g_tpW (w : List Nat) (T m : Nat) :
    (tpW w T)[m]? = if m ≤ T then some (Pv w (w.length - T + m)) else none := by
  unfold tpW; rw [gm]
  by_cases h : m ≤ T
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

theorem g_tdW (w : List Nat) (T m : Nat) :
    (tdW w T)[m]? = if m < T then some (dir w (w.length - T + m)) else none := by
  unfold tdW; rw [gm]

theorem mod_lt' {x N : Nat} (h : x < N) : x % N = x := Nat.mod_eq_of_lt h
theorem mod_add' {x N : Nat} (h : x < N) : (x + N) % N = x := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt h]

/-! ## The vertices read forwards, from the head and tail lists alone -/

/-- the vertices read forwards from the tail end: entry m is v_{(N - T + m) mod N} (v_N = v_0 since
    w is closed) -/
theorem fwdV_eqW {w : List Nat} {s : St} (hgap : s.H + s.T < w.length) (hhp : s.hp = hpW w s.H)
    (htp : s.tp = tpW w s.T) (hcl : vtx w w.length = 0) : s.fwdV =
    (List.range (s.H + s.T + 1)).map fun m => Pv w ((w.length - s.T + m) % w.length) := by
  have h0 : Pv w w.length = Pv w 0 := by unfold Pv; rw [hcl, vtx_zero]
  unfold St.fwdV
  rw [hhp, htp]
  apply List.ext_getElem?; intro m
  rw [gapp, length_tpW, gm, g_tpW, List.getElem?_drop, grev, length_hpW, g_hpW]
  by_cases h1 : m < s.T
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), mod_lt' (by omega)]
  · by_cases h3 : m = s.T
    · subst h3
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
        show w.length - s.T + s.T = w.length by omega, Nat.mod_self, h0]
    rw [if_neg (by omega)]
    by_cases h2 : m < s.H + s.T + 1
    · rw [if_pos (by omega), if_pos (by omega), if_pos h2,
        show w.length - s.T + m = (m - s.T) + w.length by omega, mod_add' (by omega)]
      congr 2; omega
    · rw [if_neg (by omega), if_neg h2]

/-! ## The cyclic views at w's node -/

section
variable {w : List Nat} {occ : Array Bool} {s : St} (hG : Good w occ s)
include hG

theorem hdE_eq : s.hdE = Pv w s.H := by
  unfold St.hdE; rw [hG.hp, headD_eq, g_hpW, if_pos (Nat.zero_le _)]; rfl

theorem tlE_eq : s.tlE = Pv w (w.length - s.T) := by
  unfold St.tlE; rw [hG.tp, headD_eq, g_tpW, if_pos (Nat.zero_le _)]; rfl

/-- the letters read back from the head end: entry m is w_{(H - 1 - m) mod N} -/
theorem backL_eq : s.backL =
    (List.range (s.H + s.T)).map fun m => dir w ((s.H + w.length - 1 - m) % w.length) := by
  have hgap := hG.gap
  unfold St.backL
  rw [hG.hd, hG.td]
  apply List.ext_getElem?; intro m
  rw [gapp, length_hdW, gm, g_hdW, grev, length_tdW, g_tdW]
  by_cases h1 : m < s.H
  · rw [if_pos h1, if_pos h1, if_pos (by omega),
      show s.H + w.length - 1 - m = (s.H - 1 - m) + w.length by omega, mod_add' (by omega)]
  · rw [if_neg h1]
    by_cases h2 : m < s.H + s.T
    · rw [if_pos (by omega), if_pos (by omega), if_pos h2, mod_lt' (by omega)]
      congr 2; omega
    · rw [if_neg (by omega), if_neg h2]

/-- the vertices read back from the head end: entry m is v_{(H - m) mod N} -/
theorem backV_eq : s.backV =
    (List.range (s.H + s.T + 1)).map fun m => Pv w ((s.H + w.length - m) % w.length) := by
  have hgap := hG.gap
  unfold St.backV
  rw [hG.hp, hG.tp]
  apply List.ext_getElem?; intro m
  rw [gapp, length_hpW, gm, g_hpW, List.getElem?_drop, grev, length_tpW, g_tpW]
  by_cases h1 : m < s.H + 1
  · rw [if_pos h1, if_pos (by omega), if_pos (by omega),
      show s.H + w.length - m = (s.H - m) + w.length by omega, mod_add' (by omega)]
  · rw [if_neg h1]
    by_cases h2 : m < s.H + s.T + 1
    · rw [if_pos (by omega), if_pos (by omega), if_pos h2, mod_lt' (by omega)]
      congr 2; omega
    · rw [if_neg (by omega), if_neg h2]

/-- the letters read forwards from the tail end: entry m is w_{(N - T + m) mod N} -/
theorem fwdL_eq : s.fwdL =
    (List.range (s.H + s.T)).map fun m => dir w ((w.length - s.T + m) % w.length) := by
  have hgap := hG.gap
  unfold St.fwdL
  rw [hG.hd, hG.td]
  apply List.ext_getElem?; intro m
  rw [gapp, length_tdW, gm, g_tdW, grev, length_hdW, g_hdW]
  by_cases h1 : m < s.T
  · rw [if_pos h1, if_pos h1, if_pos (by omega), mod_lt' (by omega)]
  · rw [if_neg h1]
    by_cases h2 : m < s.H + s.T
    · rw [if_pos (by omega), if_pos (by omega), if_pos h2,
        show w.length - s.T + m = (m - s.T) + w.length by omega, mod_add' (by omega)]
      congr 2; omega
    · rw [if_neg (by omega), if_neg h2]

/-- the vertices read forwards from the tail end: entry m is v_{(N - T + m) mod N} (v_N = v_0 since
    w is closed) -/
theorem fwdV_eq (hcl : vtx w w.length = 0) : s.fwdV =
    (List.range (s.H + s.T + 1)).map fun m => Pv w ((w.length - s.T + m) % w.length) :=
  fwdV_eqW hG.gap hG.hp hG.tp hcl

end

/-! ## The lists of the next node -/

theorem hpW_succ (w : List Nat) (H : Nat) : hpW w (H + 1) = Pv w (H + 1) :: hpW w H := by
  unfold hpW; rw [List.range_succ]; simp

theorem hdW_succ (w : List Nat) (H : Nat) : hdW w (H + 1) = dir w H :: hdW w H := by
  unfold hdW; rw [List.range_succ]; simp

theorem tpW_succ (w : List Nat) (T : Nat) (hT : T < w.length) :
    tpW w (T + 1) = Pv w (w.length - T - 1) :: tpW w T := by
  unfold tpW
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero,
    show w.length - (T + 1) = w.length - T - 1 by omega]
  congr 1
  apply List.map_congr_left; intro k _; simp only [Function.comp]; congr 1; omega

theorem tdW_succ (w : List Nat) (T : Nat) (hT : T < w.length) :
    tdW w (T + 1) = dir w (w.length - T - 1) :: tdW w T := by
  unfold tdW
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero,
    show w.length - (T + 1) = w.length - T - 1 by omega]
  congr 1
  apply List.map_congr_left; intro k _; simp only [Function.comp]; congr 1; omega

/-! ## Axis counts -/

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

theorem cntOf_eq {L1 L2 : List Nat} (h : ∀ A, countAxis A L1 = countAxis A L2) : cntOf L1 = cntOf L2 := by
  unfold cntOf; rw [h 0, h 1, h 2]

theorem inc_cntOf (L : List Nat) {d : Nat} (hd : d < 6) : (cntOf L).inc (axis d) = cntOf (L ++ [d]) := by
  have ha := axis_lt hd
  unfold cntOf
  simp only [countAxis_append, countAxis_single]
  rcases (by omega : axis d = 0 ∨ axis d = 1 ∨ axis d = 2) with h | h | h <;>
    rw [h] <;> simp [Cnt.inc]

theorem placed_head (w : List Nat) {H T : Nat} (hH : H + T < w.length) (A : Nat) :
    countAxis A (placed w (H + 1) T) = countAxis A (placed w H T ++ [dir w H]) := by
  unfold placed
  rw [List.take_succ, List.getElem?_eq_getElem (by omega)]
  simp only [Option.toList_some, countAxis_append]
  rw [show dir w H = w[H] from by unfold dir; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl]
  omega

theorem placed_tail (w : List Nat) {H T : Nat} (hH : H + T < w.length) (A : Nat) :
    countAxis A (placed w H (T + 1)) = countAxis A (placed w H T ++ [dir w (w.length - T - 1)]) := by
  unfold placed
  rw [show w.length - (T + 1) = w.length - T - 1 by omega,
    List.drop_eq_getElem_cons (by omega : w.length - T - 1 < w.length),
    show w.length - T - 1 + 1 = w.length - T by omega]
  rw [show dir w (w.length - T - 1) = w[w.length - T - 1] from by
    unfold dir; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl]
  rw [show w[w.length - T - 1] :: w.drop (w.length - T) = [w[w.length - T - 1]] ++ w.drop (w.length - T) from rfl]
  simp only [countAxis_append]
  omega

/-- the gap letters w_H ... w_{N-T-1} -/
def gapL (w : List Nat) (H T : Nat) : List Nat := (w.drop H).take (w.length - T - H)

theorem countAxis_split (w : List Nat) {H T : Nat} (hH : H + T ≤ w.length) (A : Nat) :
    countAxis A w = countAxis A (placed w H T) + countAxis A (gapL w H T) := by
  have e : w = w.take H ++ (gapL w H T ++ w.drop (w.length - T)) := by
    unfold gapL
    conv => lhs; rw [← List.take_append_drop H w]
    congr 1
    conv => lhs; rw [← List.take_append_drop (w.length - T - H) (w.drop H)]
    rw [List.drop_drop, show H + (w.length - T - H) = w.length - T by omega]
  conv => lhs; rw [e]
  unfold placed
  simp only [countAxis_append]; omega

theorem length_gapL (w : List Nat) {H T : Nat} (hH : H + T ≤ w.length) :
    (gapL w H T).length = w.length - H - T := by
  unfold gapL; simp; omega

/-! ## Vertices of a Survive word -/

section
variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ 50)
include hS hN

theorem len4 : 4 ≤ w.length := hS.1.1

theorem vtx_eq_idx {i j : Nat} (hi : i ≤ w.length) (hj : j ≤ w.length) (h : vtx w i = vtx w j) :
    i = j ∨ (i = 0 ∧ j = w.length) ∨ (i = w.length ∧ j = 0) := by
  have hcl : vtx w w.length = 0 := hS.1.2.2.1
  have hnd := hS.1.2.2.2
  have h4 := len4 hS hN
  by_cases hi' : i = w.length
  · by_cases hj' : j = w.length
    · left; omega
    · rw [hi', hcl, ← vtx_zero w] at h
      have := vtx_inj hnd (by omega) (by omega) h
      right; right; omega
  · by_cases hj' : j = w.length
    · rw [hj', hcl, ← vtx_zero w] at h
      have := vtx_inj hnd (by omega) (by omega) h
      right; left; omega
    · left; exact vtx_inj hnd (by omega) (by omega) h

theorem Pv_inj {i j : Nat} (hi : i ≤ w.length) (hj : j ≤ w.length) (h : Pv w i = Pv w j) :
    i = j ∨ (i = 0 ∧ j = w.length) ∨ (i = w.length ∧ j = 0) :=
  vtx_eq_idx hS hN hi hj (pk_inj (vtx_inB hS hN hi) (vtx_inB hS hN hj) h)

theorem mdist_Pv {i j : Nat} (hij : i ≤ j) (hj : j ≤ w.length) :
    mdist (Pv w i) (Pv w j) ≤ j - i ∧ mdist (Pv w j) (Pv w i) ≤ j - i := by
  unfold Pv
  rw [mdist_pk (vtx_inB hS hN (by omega)) (vtx_inB hS hN hj),
    mdist_pk (vtx_inB hS hN hj) (vtx_inB hS hN (by omega))]
  have := vtx_dist' (w := w) hij hj
  omega

theorem mv_Pv {p : Nat} (hp : p < w.length) : mv (Pv w p) (dir w p) = Pv w (p + 1) := by
  unfold Pv; rw [mv_pk (vtx_inB hS hN (by omega)) (dir_lt hS.1.2.1 p), vtx_succ hp]

theorem back_Pv {p : Nat} (h1 : 1 ≤ p) (hp : p ≤ w.length) : back (Pv w p) (dir w (p - 1)) = Pv w (p - 1) := by
  unfold Pv
  rw [back_pk (vtx_inB hS hN hp) (dir_lt hS.1.2.1 _), show p = (p - 1) + 1 by omega,
    vtx_succ (by omega), Nat.add_sub_cancel, add_sub_unit]

theorem mvrev_Pv {p : Nat} (h1 : 1 ≤ p) (hp : p ≤ w.length) :
    mv (Pv w p) (rev (dir w (p - 1))) = Pv w (p - 1) := back_Pv hS hN h1 hp

theorem occ_free {H T : Nat} {f : Nat → Bool} (hO : OccIs w H T f) {q : Nat} (h1 : H < q)
    (h2 : q < w.length - T) : f (Pv w q) = false := by
  cases hf : f (Pv w q)
  · rfl
  · obtain ⟨i, hi, hiN, he⟩ := (hO _).1 hf
    rcases Pv_inj hS hN (by omega) hiN he with h | h | h <;> omega

theorem occ_vset {H T : Nat} {f : Nat → Bool} (hO : OccIs w H T f) {v : V3} (hv : v ∈ vset w) :
    f (pk v) = true ∨ Gap w H T (pk v) := by
  obtain ⟨m, hm, rfl⟩ := mem_vset.1 hv
  by_cases h : m ≤ H ∨ w.length - T ≤ m
  · left; exact (hO _).2 ⟨m, h, by omega, rfl⟩
  · right; exact ⟨m, by omega, by omega, rfl⟩

theorem siteOk_vset {occ : Array Bool} {nx H T : Nat} (hO : OccIs w H T (occ' occ nx)) {v : V3}
    (hv : v ∈ vset w) : SiteOk occ nx (Gap w H T) (pk v) := by
  rcases occ_vset hS hN hO hv with h | h
  · left; exact h
  · right
    refine ⟨?_, h⟩
    obtain ⟨p, hp1, hp2, he⟩ := h
    rw [he]; exact allowed_vtx hS hN (by omega) (by omega)

theorem occIs_head {occ : Array Bool} {H T : Nat} (hO : OccIs w H T (occAt occ)) (hH : H + T < w.length) :
    OccIs w (H + 1) T (occ' occ (Pv w (H + 1))) := by
  intro q
  unfold occ'
  rw [Bool.or_eq_true, beq_iff_eq, hO q]
  constructor
  · rintro (h | ⟨i, hi, hiN, he⟩)
    · exact ⟨H + 1, by omega, by omega, h⟩
    · exact ⟨i, by omega, hiN, he⟩
  · rintro ⟨i, hi, hiN, he⟩
    by_cases h : i = H + 1
    · left; rw [he, h]
    · right; exact ⟨i, by omega, hiN, he⟩

theorem occIs_tail {occ : Array Bool} {H T : Nat} (hO : OccIs w H T (occAt occ)) (hH : H + T < w.length) :
    OccIs w H (T + 1) (occ' occ (Pv w (w.length - T - 1))) := by
  intro q
  unfold occ'
  rw [Bool.or_eq_true, beq_iff_eq, hO q]
  constructor
  · rintro (h | ⟨i, hi, hiN, he⟩)
    · exact ⟨w.length - T - 1, by omega, by omega, h⟩
    · exact ⟨i, by omega, hiN, he⟩
  · rintro ⟨i, hi, hiN, he⟩
    by_cases h : i = w.length - T - 1
    · left; rw [he, h]
    · right; exact ⟨i, by omega, hiN, he⟩

theorem occAt_set_Pv {occ : Array Bool} (hsz : occ.size = NS) {p : Nat} (hp : p ≤ w.length) (q : Nat) :
    occAt (occ.set! (Pv w p) true) q = occ' occ (Pv w p) q := by
  rw [occAt_set (by rw [hsz]; exact pk_lt (vtx_inB hS hN hp))]
  unfold occ'
  by_cases h : q = Pv w p
  · rw [if_pos h, h]; simp
  · rw [if_neg h]; simp [h]

/-- no U-turn, read cyclically: letter j + 1 is not the reverse of letter j -/
theorem noU1 {j : Nat} (hj : j < w.length) : dir w ((j + 1) % w.length) ≠ rev (dir w j) := by
  have h4 := len4 hS hN
  by_cases he : j + 1 = w.length
  · rw [he, Nat.mod_self]
    intro h
    have hd4 := hS.2.2.1
    rw [h, show w.length - 1 = j by omega] at hd4
    exact Nat.lt_irrefl _ hd4
  · rw [mod_lt' (by omega)]
    intro h
    have h6 := hS.1.2.1
    have e : vtx w (j + 2) = vtx w j := by
      rw [show j + 2 = (j + 1) + 1 by omega, vtx_succ (by omega), h, unit_rev _ (dir_lt h6 j),
        vtx_succ hj, add_sub_unit]
    rcases vtx_eq_idx hS hN (by omega) (by omega) e with h | h | h <;> omega

/-- the count test passes at w's node: the counts of the placed letters can still end sorted -/
theorem cntOk_placed {H T : Nat} (hH : H + T ≤ w.length) :
    cntOk w.length (w.length - H - T) (cntOf (placed w H T)) = true := by
  have hsum := countAxis_sum w hS.1.2.1
  have hs := hS.2.2.2.1
  have s0 := countAxis_split w hH 0
  have s1 := countAxis_split w hH 1
  have s2 := countAxis_split w hH 2
  have g0 := countAxis_le 0 (gapL w H T)
  have g1 := countAxis_le 1 (gapL w H T)
  rw [length_gapL w hH] at g0 g1
  unfold cntOk cntOf
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

/-- no U of width one, read cyclically: letter i + 2 is not the reverse of letter i (a curtain with
    k = 1 would need a site v_{i+j} with 2 <= j <= 1) -/
theorem noU2 {i : Nat} (hi : i < w.length) : dir w ((i + 2) % w.length) ≠ rev (dir w i) := by
  have h4 := len4 hS hN
  have hnpos : 0 < w.length := by omega
  have e1 : ((i + 1) % w.length + 1) % w.length = (i + 2) % w.length := by
    rw [Nat.mod_add_mod]
  intro h
  by_cases hax : axis (dir w ((i + 1) % w.length)) = axis (dir w i)
  · rcases axis_eq hax with he | he
    · have := noU1 hS hN (Nat.mod_lt (i + 1) hnpos)
      rw [e1, he] at this
      exact this h
    · exact noU1 hS hN hi he
  · obtain ⟨j, hj2, hj1, _⟩ := hS.2.2.2.2.1 i 1 hi (Nat.le_refl _) (by omega)
      (fun t ht1 ht2 => by rw [show t = 1 by omega]; exact hax)
      (by rw [show i + 1 + 1 = i + 2 by omega]; exact h)
    omega

end

end L42.SP
