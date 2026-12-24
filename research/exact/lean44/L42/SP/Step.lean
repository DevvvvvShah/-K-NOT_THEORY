/-
  L42.SP.Step — at w's node the search takes w's next letter, at either end, and reaches w's next node.

  Setting: w has `Survive` and N <= maxN letters; the node s is w's node (`Good w occ s`) with at least two
  letters missing (H + T + 2 <= N), so R = N - H - T >= 2.
  * The head step with letter d = w_H puts the new vertex nx = v_{H+1}. `headCheap_ok`: it is not a U-turn
    (`noU1`, `noU2` read through the origin), v_{H+1} is free and allowed, the tail end v_{N-T} is within
    R - 1 steps, and the counts can still end sorted (`cntOk_placed`). `headStep_ok`: DMON4 holds when
    w_0 is placed and w_{N-1} is already there; the curtain obligation of the window that ends in w_H has a
    site that is a vertex of w (CurtainOK), so it is met or it lies in the new gap; the same for the corner
    site at v_H (CornerOK); every pending obligation then has a site in the new gap, and `oblOk` holds
    because w's own gap walk meets them (`fine_gap`, `oblOk_gap`).
  * The tail step with letter e = w_{N-T-1} puts nx = v_{N-T-1}; the proof is the same with the forward
    views `fwdL`, `fwdV` and the corner at v_{N-T}.
-/
import L42.SP.Aotp
import L42.SP.Tau
import L42.SP.FaceTest

namespace L42.SP
open Lean42.Spec L42

/-! ## The first letter on an axis -/

theorem firstOnAxis_spec (A : Nat) : ∀ (l : List Nat) (k m a : Nat), firstOnAxis A l k = some (m, a) →
    k ≤ m ∧ l[m - k]? = some a ∧ axis a = A ∧
      ∀ t, k ≤ t → t < m → ∀ b, l[t - k]? = some b → axis b ≠ A
  | [], k, m, a, h => by simp [firstOnAxis] at h
  | d :: ds, k, m, a, h => by
    unfold firstOnAxis at h
    split at h
    · rename_i hd
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Nat.le_refl _, by simp, by simpa using hd, fun t h1 h2 => by omega⟩
    · rename_i hd
      obtain ⟨h1, h2, h3, h4⟩ := firstOnAxis_spec A ds (k + 1) m a h
      refine ⟨by omega, ?_, h3, ?_⟩
      · rw [show m - k = (m - (k + 1)) + 1 by omega]; simpa using h2
      · intro t ht1 ht2 b hb
        by_cases ht : t = k
        · subst ht
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hb
          subst hb; simpa using hd
        · rw [show t - k = (t - (k + 1)) + 1 by omega] at hb
          simp only [List.getElem?_cons_succ] at hb
          exact h4 t (by omega) ht2 b hb

theorem firstOnAxis_map (A : Nat) (f : Nat → Nat) (n m a : Nat)
    (h : firstOnAxis A ((List.range n).map f) 0 = some (m, a)) :
    m < n ∧ f m = a ∧ axis a = A ∧ ∀ t, t < m → axis (f t) ≠ A := by
  obtain ⟨_, h2, h3, h4⟩ := firstOnAxis_spec A _ 0 m a h
  rw [Nat.sub_zero, gm] at h2
  by_cases hm : m < n
  · rw [if_pos hm, Option.some.injEq] at h2
    refine ⟨hm, h2, h3, fun t ht => h4 t (Nat.zero_le _) ht (f t) ?_⟩
    rw [Nat.sub_zero, gm, if_pos (by omega)]
  · rw [if_neg hm] at h2; exact absurd h2 (by simp)

theorem mem_take_drop {l : List Nat} {i k : Nat} {q : Nat} (hi : i < k) (h : l[1 + i]? = some q) :
    q ∈ (l.drop 1).take k := by
  apply List.mem_of_getElem? (i := i)
  rw [List.getElem?_take, if_pos hi, List.getElem?_drop]; exact h

section
variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
include hS hN

/-! ## The obligation tests at a node of w -/

/-- an obligation with a site in w's gap passes `fine`: the site v_p lies on w's gap walk, so it is within
    reach, and its neighbours v_{p-1}, v_{p+1} are ends of the gap or free allowed vertices -/
theorem fine_gap {occ : Array Bool} {nx H' T' : Nat} (hO : OccIs w H' T' (occ' occ nx))
    (hgap : H' + T' < w.length) {ob : Ob} (hx : ∃ x ∈ ob, Gap w H' T' x) :
    fine occ nx (Pv w H') (Pv w (w.length - T')) (w.length - T' - H') ob = true := by
  obtain ⟨x, hxo, p, hp1, hp2, rfl⟩ := hx
  have h6 := hS.1.2.1
  apply fine_of hxo
  · have := (mdist_Pv hS hN (i := H') (j := p) (by omega) (by omega)).1
    have := (mdist_Pv hS hN (i := p) (j := w.length - T') (by omega) (by omega)).1
    omega
  · have hne : rev (dir w (p - 1)) ≠ dir w p := by
      intro h
      have := noU1 hS hN (j := p - 1) (by omega)
      rw [show p - 1 + 1 = p by omega, mod_lt' (by omega)] at this
      exact this h.symm
    apply avail_two (rev_lt (dir_lt h6 _)) (dir_lt h6 _) hne
    · rw [mvrev_Pv hS hN (by omega) (by omega)]
      apply usable_one
      by_cases h : p - 1 = H'
      · left; rw [h]
      · right; right
        exact ⟨occ_free hS hN hO (by omega) (by omega), allowed_vtx hS hN (by omega) (by omega)⟩
    · rw [mv_Pv hS hN (by omega)]
      apply usable_one
      by_cases h : p + 1 = w.length - T'
      · right; left; rw [h]
      · right; right
        exact ⟨occ_free hS hN hO (by omega) (by omega), allowed_vtx hS hN (by omega) (by omega)⟩

/-- `oblOk` holds when every obligation has a site in w's gap: each passes `fine`, and the gap walk of
    w visits the single-site obligations, so it is at least as long as `spanNeed` -/
theorem oblOk_gap {occ : Array Bool} {nx H' T' : Nat} (hO : OccIs w H' T' (occ' occ nx))
    (hgap : H' + T' < w.length) {pl : List Ob} (hpl : ∀ ob ∈ pl, ∃ x ∈ ob, Gap w H' T' x) :
    oblOk occ nx (Pv w H') (Pv w (w.length - T')) (w.length - T' - H') pl = true := by
  have hsp := spanNeed_le2 hS hN H' (w.length - T') (by omega) (by omega) pl (by
    intro ob hob x hx
    obtain ⟨y, hy, p, hp1, hp2, he⟩ := hpl ob hob
    rw [hx, List.mem_singleton] at hy
    exact ⟨p, by omega, by omega, by rw [← hy, he]⟩)
  have hall : pl.all (fine occ nx (Pv w H') (Pv w (w.length - T')) (w.length - T' - H')) = true :=
    List.all_eq_true.2 fun ob hob => fine_gap hS hN hO hgap (hpl ob hob)
  have hd : decide (w.length - T' - H' < spanNeed (Pv w H') (Pv w (w.length - T')) pl) = false :=
    decide_eq_false (by omega)
  unfold oblOk
  rw [hall, hd]
  simp

/-- the corner site at v_i (1 <= i < N), when there is one, is a vertex of w (CornerOK) -/
theorem corner_site {i : Nat} (h1 : 1 ≤ i) (h2 : i < w.length) {x : Nat}
    (h : cornerSite (dir w (i - 1)) (dir w i) (Pv w (i - 1)) (Pv w (i + 1)) = some x) :
    ∃ v ∈ vset w, x = pk v := by
  have h6 := hS.1.2.1
  obtain ⟨c1, c2, c3, c4⟩ := hS.2.2.2.2.2 i h1 h2
  have hm : mv (Pv w (i - 1)) (dir w i) = pk (vtx w (i - 1) + unit (dir w i)) :=
    mv_pk (vtx_inB hS hN (by omega)) (dir_lt h6 _)
  have hb : back (Pv w (i + 1)) (dir w (i - 1)) = pk (vtx w (i + 1) - unit (dir w (i - 1))) :=
    back_pk (vtx_inB hS hN (by omega)) (dir_lt h6 _)
  unfold cornerSite at h
  by_cases q1 : (dir w (i - 1) == 4 && decide (dir w i < 4)) = true
  · rw [if_pos q1, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at q1
    exact ⟨_, c1 q1.1 q1.2, hm⟩
  rw [if_neg q1] at h
  by_cases q2 : (dir w i == 5 && decide (dir w (i - 1) < 4)) = true
  · rw [if_pos q2, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at q2
    exact ⟨_, c2 q2.1 q2.2, hb⟩
  rw [if_neg q2] at h
  by_cases q3 : (dir w (i - 1) == 2 && decide (dir w i < 2)) = true
  · rw [if_pos q3, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at q3
    exact ⟨_, c3 q3.1 q3.2, hm⟩
  rw [if_neg q3] at h
  by_cases q4 : (dir w i == 3 && decide (dir w (i - 1) < 2)) = true
  · rw [if_pos q4, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at q4
    exact ⟨_, c4 q4.1 q4.2, hb⟩
  rw [if_neg q4] at h
  exact absurd h (by simp)

/-! ## The cheap filters -/

section
variable {occ : Array Bool} {s : St} (hG : Good w occ s) (hR : s.H + s.T + 2 ≤ w.length)
include hG hR

theorem headCheap_ok : headCheap occ w.length s (dir w s.H) (w.length - s.H - s.T) = true := by
  have h6 := hS.1.2.1
  have h4 := len4 hS hN
  have hgap := hG.gap
  have hnx : mv s.hdE (dir w s.H) = Pv w (s.H + 1) := by rw [hdE_eq hG, mv_Pv hS hN (by omega)]
  have hb0 : decide (dir w s.H = rv (s.backL.headD 7)) = false := by
    apply decide_eq_false
    rw [backL_eq hG, headD_eq, gm]
    by_cases h : 0 < s.H + s.T
    · rw [if_pos h, Option.getD_some, rv_eq]
      intro he
      have := noU1 hS hN (j := (s.H + w.length - 1 - 0) % w.length) (Nat.mod_lt _ (by omega))
      rw [Nat.mod_add_mod, show s.H + w.length - 1 - 0 + 1 = s.H + w.length by omega,
        mod_add' (by omega)] at this
      exact this he
    · rw [if_neg h]; have := dir_lt h6 s.H; have : rv 7 = 6 := rfl; simp only [Option.getD_none]; omega
  have hb1 : decide (dir w s.H = rv (s.backL.getD 1 7)) = false := by
    apply decide_eq_false
    rw [backL_eq hG, getD_eq, gm]
    by_cases h : 1 < s.H + s.T
    · rw [if_pos h, Option.getD_some, rv_eq]
      intro he
      have := noU2 hS hN (i := (s.H + w.length - 1 - 1) % w.length) (Nat.mod_lt _ (by omega))
      rw [Nat.mod_add_mod, show s.H + w.length - 1 - 1 + 2 = s.H + w.length by omega,
        mod_add' (by omega)] at this
      exact this he
    · rw [if_neg h]; have := dir_lt h6 s.H; have : rv 7 = 6 := rfl; simp only [Option.getD_none]; omega
  have hfree : occAt occ (Pv w (s.H + 1)) = false := occ_free hS hN hG.occ (by omega) (by omega)
  have hal : allowed (Pv w (s.H + 1)) = true := allowed_vtx hS hN (by omega) (by omega)
  have hmd : decide (mdist (Pv w (s.H + 1)) s.tlE ≤ w.length - s.H - s.T - 1) = true := by
    rw [tlE_eq hG]
    have := (mdist_Pv hS hN (i := s.H + 1) (j := w.length - s.T) (by omega) (by omega)).1
    exact decide_eq_true (by omega)
  have hcnt : cntOk w.length (w.length - s.H - s.T - 1) (s.c.inc (axis (dir w s.H))) = true := by
    rw [hG.c, inc_cntOf _ (dir_lt h6 _), ← cntOf_eq (placed_head w hgap),
      show w.length - s.H - s.T - 1 = w.length - (s.H + 1) - s.T by omega]
    exact cntOk_placed hS hN (by omega)
  unfold headCheap
  simp only [hnx, hb0, hb1, hfree, hal, hmd, hcnt]
  rfl

theorem tailCheap_ok :
    tailCheap occ w.length s (dir w (w.length - s.T - 1)) (w.length - s.H - s.T) = true := by
  have h6 := hS.1.2.1
  have h4 := len4 hS hN
  have hgap := hG.gap
  have hnx : back s.tlE (dir w (w.length - s.T - 1)) = Pv w (w.length - s.T - 1) := by
    rw [tlE_eq hG, show dir w (w.length - s.T - 1) = dir w (w.length - s.T - 1) from rfl]
    have := back_Pv hS hN (p := w.length - s.T) (by omega) (by omega)
    rw [show w.length - s.T - 1 = w.length - s.T - 1 from rfl] at this
    exact this
  have hj : w.length - s.T - 1 < w.length := by omega
  have hb0 : decide (dir w (w.length - s.T - 1) = rv (s.fwdL.headD 7)) = false := by
    apply decide_eq_false
    rw [fwdL_eq hG, headD_eq, gm]
    by_cases h : 0 < s.H + s.T
    · rw [if_pos h, Option.getD_some, rv_eq]
      intro he
      have := noU1 hS hN hj
      rw [show w.length - s.T - 1 + 1 = w.length - s.T + 0 by omega] at this
      rw [he, rev_rev] at this
      exact this rfl
    · rw [if_neg h]; have := dir_lt h6 (w.length - s.T - 1); have : rv 7 = 6 := rfl; simp only [Option.getD_none]; omega
  have hb1 : decide (dir w (w.length - s.T - 1) = rv (s.fwdL.getD 1 7)) = false := by
    apply decide_eq_false
    rw [fwdL_eq hG, getD_eq, gm]
    by_cases h : 1 < s.H + s.T
    · rw [if_pos h, Option.getD_some, rv_eq]
      intro he
      have := noU2 hS hN hj
      rw [show w.length - s.T - 1 + 2 = w.length - s.T + 1 by omega] at this
      rw [he, rev_rev] at this
      exact this rfl
    · rw [if_neg h]; have := dir_lt h6 (w.length - s.T - 1); have : rv 7 = 6 := rfl; simp only [Option.getD_none]; omega
  have hfree : occAt occ (Pv w (w.length - s.T - 1)) = false :=
    occ_free hS hN hG.occ (by omega) (by omega)
  have hal : allowed (Pv w (w.length - s.T - 1)) = true := allowed_vtx hS hN (by omega) (by omega)
  have hmd : decide (mdist s.hdE (Pv w (w.length - s.T - 1)) ≤ w.length - s.H - s.T - 1) = true := by
    rw [hdE_eq hG]
    have := (mdist_Pv hS hN (i := s.H) (j := w.length - s.T - 1) (by omega) (by omega)).1
    exact decide_eq_true (by omega)
  have hcnt : cntOk w.length (w.length - s.H - s.T - 1)
      (s.c.inc (axis (dir w (w.length - s.T - 1)))) = true := by
    rw [hG.c, inc_cntOf _ (dir_lt h6 _), ← cntOf_eq (placed_tail w hgap),
      show w.length - s.H - s.T - 1 = w.length - s.H - (s.T + 1) by omega]
    exact cntOk_placed hS hN (by omega)
  unfold tailCheap
  simp only [hnx, hb0, hb1, hfree, hal, hmd, hcnt]
  rfl

/-! ## The curtain obligations -/

/-- the head curtain: if the first letter on the axis of d = w_H before it is a = -d, at distance m + 1
    (so letters w_{H-m}, ..., w_{H-1} are perpendicular), then CurtainOK for the window starting at
    i = H - 1 - m (mod N) gives a site v_{i+j} - a, 2 <= j <= m, that is a vertex of w -/
theorem curtain_head {nx : Nat} (hO : OccIs w (s.H + 1) s.T (occ' occ nx)) (m a : Nat)
    (h1 : firstOnAxis (axis (dir w s.H)) s.backL 0 = some (m, a)) (h2 : a = rv (dir w s.H)) :
    ∃ q ∈ (s.backV.drop 1).take (m - 1),
      SiteOk occ nx (Gap w (s.H + 1) s.T) (back q (if false = true then dir w s.H else a)) := by
  have h6 := hS.1.2.1
  have h4 := len4 hS hN
  have hgap := hG.gap
  have hnpos : 0 < w.length := by omega
  rw [backL_eq hG] at h1
  obtain ⟨hm, hfm, hax, hlt⟩ := firstOnAxis_map _ _ _ m a h1
  rw [rv_eq] at h2
  rw [if_neg Bool.false_ne_true]
  have hm1 : 1 ≤ m := by
    by_cases h0 : m = 0
    · subst h0
      have := noU1 hS hN (j := (s.H + w.length - 1 - 0) % w.length) (Nat.mod_lt _ hnpos)
      rw [Nat.mod_add_mod, show s.H + w.length - 1 - 0 + 1 = s.H + w.length by omega,
        mod_add' (by omega), hfm, h2, rev_rev] at this
      exact absurd rfl this
    · omega
  obtain ⟨i, hi⟩ : ∃ i, i = (s.H + w.length - 1 - m) % w.length := ⟨_, rfl⟩
  have hil : i < w.length := by rw [hi]; exact Nat.mod_lt _ hnpos
  have hdi : dir w i = a := by rw [hi]; exact hfm
  have hmod : ∀ t, t ≤ m → (i + t) % w.length = (s.H + w.length - 1 - (m - t)) % w.length := by
    intro t ht; rw [hi, Nat.mod_add_mod]; congr 1; omega
  obtain ⟨j, hj2, hjm, hv⟩ := hS.2.2.2.2.1 i m hil hm1 (by omega)
    (fun t ht1 ht2 => by rw [hmod t ht2, hdi, hax]; exact hlt (m - t) (by omega))
    (by rw [Nat.add_assoc, hi, Nat.mod_add_mod, show s.H + w.length - 1 - m + (m + 1) = s.H + w.length by omega,
          mod_add' (by omega), hfm, h2, rev_rev])
  have ha6 : a < 6 := hdi ▸ dir_lt h6 i
  refine ⟨Pv w ((i + j) % w.length), mem_take_drop (i := m - j) (by omega) ?_, ?_⟩
  · rw [backV_eq hG, gm, if_pos (by omega), hmod j hjm,
      show s.H + w.length - (1 + (m - j)) = s.H + w.length - 1 - (m - j) by omega]
  · unfold Pv
    rw [back_pk (vtx_inB hS hN (by have := Nat.mod_lt (i + j) hnpos; omega)) ha6]
    rw [hdi] at hv
    exact siteOk_vset hS hN hO hv

/-- the tail curtain: the new letter e = w_{N-T-1} starts the window; if the first letter on its axis
    after it is a = -e, at distance m + 1, CurtainOK for i = N - T - 1 gives the site -/
theorem curtain_tail {nx : Nat} (hO : OccIs w s.H (s.T + 1) (occ' occ nx)) (m a : Nat)
    (h1 : firstOnAxis (axis (dir w (w.length - s.T - 1))) s.fwdL 0 = some (m, a))
    (h2 : a = rv (dir w (w.length - s.T - 1))) :
    ∃ q ∈ (s.fwdV.drop 1).take (m - 1), SiteOk occ nx (Gap w s.H (s.T + 1))
      (back q (if true = true then dir w (w.length - s.T - 1) else a)) := by
  have h6 := hS.1.2.1
  have h4 := len4 hS hN
  have hgap := hG.gap
  have hnpos : 0 < w.length := by omega
  rw [fwdL_eq hG] at h1
  obtain ⟨hm, hfm, hax, hlt⟩ := firstOnAxis_map _ _ _ m a h1
  rw [rv_eq] at h2
  rw [if_pos rfl]
  have hm1 : 1 ≤ m := by
    by_cases h0 : m = 0
    · subst h0
      have := noU1 hS hN (j := w.length - s.T - 1) (by omega)
      rw [show w.length - s.T - 1 + 1 = w.length - s.T + 0 by omega, hfm, h2] at this
      exact absurd rfl this
    · omega
  have hmod : ∀ t, 1 ≤ t → (w.length - s.T - 1 + t) % w.length = (w.length - s.T + (t - 1)) % w.length := by
    intro t ht; congr 1; omega
  obtain ⟨j, hj2, hjm, hv⟩ := hS.2.2.2.2.1 (w.length - s.T - 1) m (by omega) hm1 (by omega)
    (fun t ht1 ht2 => by rw [hmod t ht1]; exact hlt (t - 1) (by omega))
    (by rw [show w.length - s.T - 1 + m + 1 = w.length - s.T + m by omega, hfm, h2])
  refine ⟨Pv w ((w.length - s.T - 1 + j) % w.length), mem_take_drop (i := j - 2) (by omega) ?_, ?_⟩
  · rw [fwdV_eq hG hS.1.2.2.1, gm, if_pos (by omega),
      show w.length - s.T + (1 + (j - 2)) = w.length - s.T - 1 + j by omega]
  · unfold Pv
    rw [back_pk (vtx_inB hS hN (by have := Nat.mod_lt (w.length - s.T - 1 + j) hnpos; omega))
      (dir_lt h6 _)]
    exact siteOk_vset hS hN hO hv

/-! ## The steps -/

theorem headStep_okA (hτ : TauOK w) (pln ap fc : Bool) (hpo : pln = true → PlaneOK w) (hnf : fc = true → NoFace w) :
    ∃ s', headStep occ w.length s (dir w s.H) (w.length - s.H - s.T) pln ap fc = some s' ∧
    s'.H = s.H + 1 ∧ s'.T = s.T ∧ s'.hdE = Pv w (s.H + 1) ∧
    Good w (occ.set! (Pv w (s.H + 1)) true) s' := by
  have h6 := hS.1.2.1
  have h4 := len4 hS hN
  have hgap := hG.gap
  have hnx : mv s.hdE (dir w s.H) = Pv w (s.H + 1) := by rw [hdE_eq hG, mv_Pv hS hN (by omega)]
  have hO := occIs_head hS hN hG.occ hgap
  have hd4 : (s.H == 0 && decide (s.T ≥ 1) && !decide (dir w s.H < rv (s.td.getLast?.getD 0))) = false := by
    by_cases hH : s.H = 0
    · by_cases hT : s.T ≥ 1
      · have hl : s.td.getLast?.getD 0 = dir w (w.length - 1) := by
          rw [hG.td, List.getLast?_eq_getElem?, length_tdW, g_tdW, if_pos (by omega)]
          simp only [Option.getD_some]; congr 1; omega
        have := hS.2.2.1
        rw [hl, hH, rv_eq]
        simp [this]
      · simp [hT]
    · simp [hH]
  have hP0 : ∀ ob ∈ s.pend.filter (fun ob => !(ob.contains (Pv w (s.H + 1)))),
      ∃ x ∈ ob, Gap w (s.H + 1) s.T x := by
    intro ob hob
    rw [List.mem_filter] at hob
    obtain ⟨hob, hnc⟩ := hob
    obtain ⟨x, hx, p, hp1, hp2, rfl⟩ := hG.pend ob hob
    refine ⟨_, hx, p, ?_, hp2, rfl⟩
    by_cases hp : p = s.H + 1
    · subst hp
      have : ob.contains (Pv w (s.H + 1)) = true := List.elem_iff.2 hx
      rw [this] at hnc; exact absurd hnc (by simp)
    · omega
  obtain ⟨p1, hp1, hf1⟩ := addCurtain_ok (occ := occ) (nx := Pv w (s.H + 1)) (d := dir w s.H)
    (tail := false) (letters := s.backL) (vs := s.backV)
    (pend := s.pend.filter (fun ob => !(ob.contains (Pv w (s.H + 1))))) (Pg := Gap w (s.H + 1) s.T)
    (curtain_head hS hN hG hR hO)
  have hP1 : ∀ ob ∈ p1, ∃ x ∈ ob, Gap w (s.H + 1) s.T x := fun ob h => (hf1 ob h).elim (hP0 ob) id
  have hcs : ∀ x, (if s.H ≥ 1 then cornerSite (s.hd.headD 0) (dir w s.H) (s.hp.getD 1 0) (Pv w (s.H + 1))
      else none) = some x → SiteOk occ (Pv w (s.H + 1)) (Gap w (s.H + 1) s.T) x := by
    intro x hx
    by_cases hH : s.H ≥ 1
    · rw [if_pos hH] at hx
      have e1 : s.hd.headD 0 = dir w (s.H - 1) := by
        rw [hG.hd, headD_eq, g_hdW, if_pos (by omega)]; rfl
      have e2 : s.hp.getD 1 0 = Pv w (s.H - 1) := by
        rw [hG.hp, getD_eq, g_hpW, if_pos hH]; rfl
      rw [e1, e2] at hx
      obtain ⟨v, hv, rfl⟩ := corner_site hS hN (i := s.H) hH (by omega) hx
      exact siteOk_vset hS hN hO hv
    · rw [if_neg hH] at hx; exact absurd hx (by simp)
  obtain ⟨p2, hp2, hf2⟩ := addCorner_ok (pend := p1) hcs
  have hP2 : ∀ ob ∈ p2, ∃ x ∈ ob, Gap w (s.H + 1) s.T x := fun ob h => (hf2 ob h).elim (hP1 ob) id
  let s1 : St := { s with H := s.H + 1, hp := Pv w (s.H + 1) :: s.hp, hd := dir w s.H :: s.hd, c := s.c.inc (axis (dir w s.H)) }
  let tq := tauStep occ w.length s1 (Pv w (s.H + 1)) p2
  have hP3 : ∀ ob ∈ tq.2, ∃ x ∈ ob, Gap w (s.H + 1) s.T x := fun ob h =>
    (tauStep_ok hS hN hτ (H := s.H + 1) (T := s.T) (by omega) (s1 := s1)
      (by show dir w s.H :: s.hd = _; rw [hG.hd, hdW_succ]) hG.td hO p2 ob h).elim (hP2 ob) id
  have hobl : oblOk occ (Pv w (s.H + 1)) (Pv w (s.H + 1)) s.tlE (w.length - s.H - s.T - 1) tq.2 = true := by
    rw [tlE_eq hG, show w.length - s.H - s.T - 1 = w.length - s.T - (s.H + 1) by omega]
    exact oblOk_gap hS hN hO (by omega) hP3
  have hc' : s.c.inc (axis (dir w s.H)) = cntOf (placed w (s.H + 1) s.T) := by
    rw [hG.c, inc_cntOf _ (dir_lt h6 _)]; exact (cntOf_eq (placed_head w hgap)).symm
  have hfw : s1.fwdV = (List.range (s.H + 1 + s.T + 1)).map fun m => Pv w ((w.length - s.T + m) % w.length) :=
    fwdV_eqW (s := s1) (by show s.H + 1 + s.T < w.length; omega)
      (by show Pv w (s.H + 1) :: s.hp = _; rw [hG.hp, hpW_succ]) hG.tp hS.1.2.2.1
  have haot : aotStepP ap pln w.length (s.c.inc (axis (dir w s.H))) (Pv w (s.H + 1)) s.tlE tq.2 s1.fwdV = true := by
    rw [tlE_eq hG, hc', hfw]
    exact aotStepP_gap hS hN ap pln hpo (by omega) tq.2 hP3
  refine ⟨⟨s.H + 1, s.T, Pv w (s.H + 1) :: s.hp, dir w s.H :: s.hd, s.tp, s.td,
    s.c.inc (axis (dir w s.H)), tq.2, tq.1⟩, ?_, rfl, rfl, rfl, ?_⟩
  · have hfc : (fc && faceFail (Pv w (s.H + 1)) s.hp) = false := by
      cases fc
      · rfl
      · simp [face_head hS hN hG hR (hnf rfl)]
    unfold headStep
    simp only [headCheap_ok hS hN hG hR, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnx, hd4, hfc]
    rw [hp1]
    simp only [hp2]
    rw [if_pos (by rw [hobl, Bool.true_and]; exact haot)]
  · exact {
      gap := by show s.H + 1 + s.T < w.length; omega
      hp := by show Pv w (s.H + 1) :: s.hp = _; rw [hG.hp, hpW_succ]
      hd := by show dir w s.H :: s.hd = _; rw [hG.hd, hdW_succ]
      tp := hG.tp
      td := hG.td
      c := by
        show s.c.inc (axis (dir w s.H)) = _
        rw [hG.c, inc_cntOf _ (dir_lt h6 _)]; exact (cntOf_eq (placed_head w hgap)).symm
      pend := hP3
      size := by rw [size_set]; exact hG.size
      occ := fun q => by rw [occAt_set_Pv hS hN hG.size (by omega)]; exact hO q }


theorem tailStep_okA (hτ : TauOK w) (pln ap fc : Bool) (hpo : pln = true → PlaneOK w) (hnf : fc = true → NoFace w) :
    ∃ s', tailStep occ w.length s (dir w (w.length - s.T - 1)) (w.length - s.H - s.T) pln ap fc = some s' ∧
      s'.H = s.H ∧ s'.T = s.T + 1 ∧ s'.tlE = Pv w (w.length - s.T - 1) ∧
      Good w (occ.set! (Pv w (w.length - s.T - 1)) true) s' := by
  have h6 := hS.1.2.1
  have h4 := len4 hS hN
  have hgap := hG.gap
  have hnx : back s.tlE (dir w (w.length - s.T - 1)) = Pv w (w.length - s.T - 1) := by
    rw [tlE_eq hG]; exact back_Pv hS hN (p := w.length - s.T) (by omega) (by omega)
  have hO := occIs_tail hS hN hG.occ hgap
  have hd4 : (s.T == 0 && decide (s.H ≥ 1) &&
      !decide (s.hd.getLast?.getD 0 < rv (dir w (w.length - s.T - 1)))) = false := by
    by_cases hT : s.T = 0
    · by_cases hH : s.H ≥ 1
      · have hl : s.hd.getLast?.getD 0 = dir w 0 := by
          rw [hG.hd, List.getLast?_eq_getElem?, length_hdW, g_hdW, if_pos (by omega)]
          simp only [Option.getD_some]; congr 1; omega
        have := hS.2.2.1
        rw [hl, hT, rv_eq, Nat.sub_zero]
        simp [this]
      · simp [hH]
    · simp [hT]
  have hP0 : ∀ ob ∈ s.pend.filter (fun ob => !(ob.contains (Pv w (w.length - s.T - 1)))),
      ∃ x ∈ ob, Gap w s.H (s.T + 1) x := by
    intro ob hob
    rw [List.mem_filter] at hob
    obtain ⟨hob, hnc⟩ := hob
    obtain ⟨x, hx, p, hp1, hp2, rfl⟩ := hG.pend ob hob
    refine ⟨_, hx, p, hp1, ?_, rfl⟩
    by_cases hp : p = w.length - s.T - 1
    · subst hp
      have : ob.contains (Pv w (w.length - s.T - 1)) = true := List.elem_iff.2 hx
      rw [this] at hnc; exact absurd hnc (by simp)
    · omega
  obtain ⟨p1, hp1, hf1⟩ := addCurtain_ok (occ := occ) (nx := Pv w (w.length - s.T - 1))
    (d := dir w (w.length - s.T - 1)) (tail := true) (letters := s.fwdL) (vs := s.fwdV)
    (pend := s.pend.filter (fun ob => !(ob.contains (Pv w (w.length - s.T - 1)))))
    (Pg := Gap w s.H (s.T + 1)) (curtain_tail hS hN hG hR hO)
  have hP1 : ∀ ob ∈ p1, ∃ x ∈ ob, Gap w s.H (s.T + 1) x := fun ob h => (hf1 ob h).elim (hP0 ob) id
  have hcs : ∀ x, (if s.T ≥ 1 then cornerSite (dir w (w.length - s.T - 1)) (s.td.headD 0)
      (Pv w (w.length - s.T - 1)) (s.tp.getD 1 0) else none) = some x →
      SiteOk occ (Pv w (w.length - s.T - 1)) (Gap w s.H (s.T + 1)) x := by
    intro x hx
    by_cases hT : s.T ≥ 1
    · rw [if_pos hT] at hx
      have e1 : s.td.headD 0 = dir w (w.length - s.T) := by
        rw [hG.td, headD_eq, g_tdW, if_pos (by omega)]; rfl
      have e2 : s.tp.getD 1 0 = Pv w (w.length - s.T + 1) := by
        rw [hG.tp, getD_eq, g_tpW, if_pos hT]; rfl
      rw [e1, e2] at hx
      obtain ⟨v, hv, rfl⟩ := corner_site hS hN (i := w.length - s.T) (by omega) (by omega) hx
      exact siteOk_vset hS hN hO hv
    · rw [if_neg hT] at hx; exact absurd hx (by simp)
  obtain ⟨p2, hp2, hf2⟩ := addCorner_ok (pend := p1) hcs
  have hP2 : ∀ ob ∈ p2, ∃ x ∈ ob, Gap w s.H (s.T + 1) x := fun ob h => (hf2 ob h).elim (hP1 ob) id
  let s1 : St := { s with T := s.T + 1, tp := Pv w (w.length - s.T - 1) :: s.tp, td := dir w (w.length - s.T - 1) :: s.td, c := s.c.inc (axis (dir w (w.length - s.T - 1))) }
  let tq := tauStep occ w.length s1 (Pv w (w.length - s.T - 1)) p2
  have hP3 : ∀ ob ∈ tq.2, ∃ x ∈ ob, Gap w s.H (s.T + 1) x := fun ob h =>
    (tauStep_ok hS hN hτ (H := s.H) (T := s.T + 1) (by omega) (s1 := s1) hG.hd
      (by show dir w (w.length - s.T - 1) :: s.td = _; rw [hG.td, tdW_succ w s.T (by omega)])
      hO p2 ob h).elim (hP2 ob) id
  have hobl : oblOk occ (Pv w (w.length - s.T - 1)) s.hdE (Pv w (w.length - s.T - 1))
      (w.length - s.H - s.T - 1) tq.2 = true := by
    rw [hdE_eq hG, show w.length - s.H - s.T - 1 = w.length - (s.T + 1) - s.H by omega,
      show w.length - s.T - 1 = w.length - (s.T + 1) by omega]
    exact oblOk_gap hS hN hO (by omega) hP3
  have hc' : s.c.inc (axis (dir w (w.length - s.T - 1))) = cntOf (placed w s.H (s.T + 1)) := by
    rw [hG.c, inc_cntOf _ (dir_lt h6 _)]; exact (cntOf_eq (placed_tail w hgap)).symm
  have hfw : s1.fwdV = (List.range (s.H + (s.T + 1) + 1)).map fun m => Pv w ((w.length - (s.T + 1) + m) % w.length) :=
    fwdV_eqW (s := s1) (by show s.H + (s.T + 1) < w.length; omega) hG.hp
      (by show Pv w (w.length - s.T - 1) :: s.tp = _; rw [hG.tp, tpW_succ w s.T (by omega)]) hS.1.2.2.1
  have haot : aotStepP ap pln w.length (s.c.inc (axis (dir w (w.length - s.T - 1)))) s.hdE
      (Pv w (w.length - s.T - 1)) tq.2 s1.fwdV = true := by
    rw [hdE_eq hG, hc', hfw, show w.length - s.T - 1 = w.length - (s.T + 1) by omega]
    exact aotStepP_gap hS hN ap pln hpo (by omega) tq.2 hP3
  refine ⟨⟨s.H, s.T + 1, s.hp, s.hd, Pv w (w.length - s.T - 1) :: s.tp,
    dir w (w.length - s.T - 1) :: s.td, s.c.inc (axis (dir w (w.length - s.T - 1))), tq.2, tq.1⟩,
    ?_, rfl, rfl, rfl, ?_⟩
  · have hfc : (fc && faceFail (Pv w (w.length - s.T - 1)) s.tp) = false := by
      cases fc
      · rfl
      · simp [face_tail hS hN hG hR (hnf rfl)]
    unfold tailStep
    simp only [tailCheap_ok hS hN hG hR, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnx, hd4, hfc]
    rw [hp1]
    simp only [hp2]
    rw [if_pos (by rw [hobl, Bool.true_and]; exact haot)]
  · exact {
      gap := by show s.H + (s.T + 1) < w.length; omega
      hp := hG.hp
      hd := hG.hd
      tp := by show Pv w (w.length - s.T - 1) :: s.tp = _; rw [hG.tp, tpW_succ w s.T (by omega)]
      td := by show dir w (w.length - s.T - 1) :: s.td = _; rw [hG.td, tdW_succ w s.T (by omega)]
      c := by
        show s.c.inc (axis (dir w (w.length - s.T - 1))) = _
        rw [hG.c, inc_cntOf _ (dir_lt h6 _)]; exact (cntOf_eq (placed_tail w hgap)).symm
      pend := hP3
      size := by rw [size_set]; exact hG.size
      occ := fun q => by rw [occAt_set_Pv hS hN hG.size (by omega)]; exact hO q }

/-- `headStep_okA` without the per-plane test (the statement of the first version) -/
theorem headStep_ok (hτ : TauOK w) (pln : Bool) (hpo : pln = true → PlaneOK w) :
    ∃ s', headStep occ w.length s (dir w s.H) (w.length - s.H - s.T) pln = some s' ∧
    s'.H = s.H + 1 ∧ s'.T = s.T ∧ s'.hdE = Pv w (s.H + 1) ∧
    Good w (occ.set! (Pv w (s.H + 1)) true) s' :=
  headStep_okA hS hN hG hR hτ pln false false hpo (fun h => absurd h (by simp))

/-- `tailStep_okA` without the per-plane test (the statement of the first version) -/
theorem tailStep_ok (hτ : TauOK w) (pln : Bool) (hpo : pln = true → PlaneOK w) :
    ∃ s', tailStep occ w.length s (dir w (w.length - s.T - 1)) (w.length - s.H - s.T) pln = some s' ∧
      s'.H = s.H ∧ s'.T = s.T + 1 ∧ s'.tlE = Pv w (w.length - s.T - 1) ∧
      Good w (occ.set! (Pv w (w.length - s.T - 1)) true) s' :=
  tailStep_okA hS hN hG hR hτ pln false false hpo (fun h => absurd h (by simp))

end

end

end L42.SP
