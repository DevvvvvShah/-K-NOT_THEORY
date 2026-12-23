/-
  Lean42.CertLink -- from the Fox 7-colouring certificates of `Lean42.Certs` to `7 < colP`.

  Route (the three links named in the header of `Lean42.Certs`):

  (L1) `arcSol_of_fox`: a list `x` of residues mod 7 that satisfies the Fox rows of `cs` gives an element of
       `ArcSol (codeOf cs) hc` (Lean42.ColSem), namely the function `foxFun`, which gives arc `a` the value
       `x[a]` in `Z/7`.  The Fox row of crossing `c` reads `2 x[o] - x[a] - x[e] = 0` in `Z/7`, where `e` is
       the arc that starts at the under event of `c`, `a` is the arc before it and `o` is the arc of the
       over event of `c`.  This is exactly the arc equation at the under event of `c`, which is what
       `ArcSol` asks, since `ac_R7 : ac ε o x = 2 o - x` on `Z/7`.
  (L2) `uniqueOver_codeOf`: every crossing name labels exactly one over event of `codeOf cs`.
  (L3) `eight_le_colG`: distinct certified colourings give distinct arc solutions (`foxFun` is injective on
       lists of length `cs.length` with entries below 7), so `8 <= card ArcSol <= colG R7 (codeOf cs)` by
       `card_le_colG` (Lean42.ColLower).
  Then `colP_gt_of_certOK` turns `7 < colG R7 (codeOf cs)` into `7 < colP` by `colG_gevs_eq` and
  `vset_ptOf` (Lean42.Match), and `colP_gt_of_symD` is the corollary for the 48 x 6 images.

  The hypotheses `PosDen` and `DistinctPos` of a regular diagram come from `DiagramSpec`
  (`posDen_of_diagram`, `distinctPos_of_diagram`).
-/
import Lean42.Certs
import Lean42.Match
import Lean42.ColLower
import Lean42.FoxBridge
import Lean42.DiagramSpec

set_option autoImplicit false

namespace Lean42
open Len52

/-! ## The arc solution of a list of residues -/

/-- The function on the arcs read off a list of residues: arc `a` gets the value `x[a]` in `Z/7`
    (with `x[a] = 0` beyond the end of the list). -/
def foxFun (n : ℕ) (x : List ℕ) : Fin n → R7 :=
  fun a => (show R7 from ((x.getD a.1 0 : ℕ) : ZMod 7))

theorem xa_foxFun (G : List (GEv ℕ)) (hc : 0 < nUnd G G.length) (x : List ℕ) (k : ℕ)
    (hk : k < nUnd G G.length) :
    xa G hc (foxFun (nUnd G G.length) x) k = (show R7 from ((x.getD k 0 : ℕ) : ZMod 7)) := by
  unfold xa foxFun
  simp only [Nat.mod_eq_of_lt hk]
  all_goals rfl

/-- A residue list has all its values below 7 when its entries are. -/
theorem getD_lt7 (x : List ℕ) (h : ∀ a ∈ x, a < 7) (k : ℕ) : x.getD k 0 < 7 := by
  by_cases hk : k < x.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact h _ (List.getElem_mem hk)
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : x.length ≤ k), Option.getD_none]
    norm_num

/-! ## The Fox row of one crossing, in terms of the code -/

/-- the Fox row of `cr` as written in `Len52.foxRows` -/
def foxRowOf (cs : List Crossing) (cr : Crossing) : List Int :=
  bump cs.length (Len52.arcAt (underSorted cs) cr.over) 2
    (bump cs.length ((Len52.idxOf (underSorted cs) cr.under + cs.length - 1) % cs.length) (-1)
      (bump cs.length (Len52.idxOf (underSorted cs) cr.under) (-1) (List.replicate cs.length 0)))

theorem foxRowOf_mem {cs : List Crossing} {c : ℕ} (hc : c < cs.length) : foxRowOf cs cs[c] ∈ foxRows cs := by
  unfold foxRows
  exact List.mem_map.2 ⟨cs[c], List.getElem_mem hc, rfl⟩

/-- The Fox equation of crossing `c`, in the arc numbers of the code: `e` is the number of under events
    before the under event of `c`, `a = e - 1` (mod the number of arcs) is the arc before it, and `o` is the
    arc of the over event of `c`.  The row vanishes mod 7 for every Fox colouring. -/
theorem fox_row_at {cs : List Crossing} (hP : PosDen cs) (hD : DistinctPos cs) (x : List ℕ)
    (hlen : x.length = cs.length) (hrow : ∀ r ∈ foxRows cs, dotI r x % 7 = 0) (c : ℕ) (hc : c < cs.length) :
    (2 * ((x.getD ((cntU cs cs[c].over + cs.length - 1) % cs.length) 0 : ℕ) : ℤ)
      - ((x.getD ((cntU cs cs[c].under + cs.length - 1) % cs.length) 0 : ℕ) : ℤ)
      - ((x.getD (cntU cs cs[c].under) 0 : ℕ) : ℤ)) % 7 = 0 := by
  have hpos : 0 < cs.length := by omega
  have h1 := hrow _ (foxRowOf_mem hc)
  unfold foxRowOf at h1
  rw [idxOf_under hP hD cs[c] (List.getElem_mem hc), arc_of_over] at h1
  rw [dotI_row (cntU cs cs[c].under) ((cntU cs cs[c].over + cs.length - 1) % cs.length) x hlen
    (cntU_lt _ (List.getElem_mem hc)) (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)] at h1
  exact h1

/-- Reduction of an integer Fox equation to `Z/7`. -/
theorem zmod_of_fox_row {x : List ℕ} {o a e : ℕ}
    (h : (2 * ((x.getD o 0 : ℕ) : ℤ) - ((x.getD a 0 : ℕ) : ℤ) - ((x.getD e 0 : ℕ) : ℤ)) % 7 = 0) :
    ((x.getD e 0 : ℕ) : ZMod 7) = 2 * ((x.getD o 0 : ℕ) : ZMod 7) - ((x.getD a 0 : ℕ) : ZMod 7) := by
  have hdvd : (7 : ℤ) ∣ (2 * ((x.getD o 0 : ℕ) : ℤ) - ((x.getD a 0 : ℕ) : ℤ) - ((x.getD e 0 : ℕ) : ℤ)) :=
    Int.dvd_of_emod_eq_zero h
  have h0 : ((2 * ((x.getD o 0 : ℕ) : ℤ) - ((x.getD a 0 : ℕ) : ℤ) - ((x.getD e 0 : ℕ) : ℤ) : ℤ) : ZMod 7)
      = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 (by exact_mod_cast hdvd)
  push_cast at h0
  linear_combination -h0

/-! ## Under events of the code -/

/-- An under event of the code at position `i` is the under event of some crossing `c`, and the number of
    under events before it is the number of under passages of `c` before its position. -/
theorem under_data {cs : List Crossing} (hP : PosDen cs) (hD : DistinctPos cs) (i : ℕ)
    (hi : i < (codeOf cs).length) (hov : (codeOf cs)[i].over = false) :
    ∃ c, ∃ hc : c < cs.length, (codeOf cs)[i].cid = c ∧ nUnd (codeOf cs) i = cntU cs cs[c].under := by
  obtain ⟨hi', hG, hn⟩ := passage_at hP hD i hi
  obtain ⟨j, hj, h⟩ := (mem_passages cs _).1 ((sortedP_perm cs).subset (List.getElem_mem hi'))
  rcases h with h | h
  · have hsnd : (codeOf cs)[i] = ⟨j, false, true⟩ := by rw [hG, h]
    exact ⟨j, hj, by rw [hsnd], by rw [hn, h]⟩
  · exfalso
    have hov' : (codeOf cs)[i].over = true := by rw [hG, h]
    simp [hov] at hov'

/-- **L1.**  A Fox colouring of the diagram gives an arc solution of the code. -/
theorem arcSol_of_fox {cs : List Crossing} (hP : PosDen cs) (hD : DistinctPos cs)
    (hc : 0 < nUnd (codeOf cs) (codeOf cs).length) (x : List ℕ) (hlen : x.length = cs.length)
    (hrow : ∀ r ∈ foxRows cs, dotI r x % 7 = 0) :
    ArcSol (Q := R7) (codeOf cs) hc (foxFun (nUnd (codeOf cs) (codeOf cs).length) x) := by
  intro i hi hov
  obtain ⟨c, hcl, hcid, hnu⟩ := under_data hP hD i hi hov
  -- the arc after the under event of `c` is the arc `e = cntU under`
  have h1 : arcAt (codeOf cs) (i + 1) = cntU cs cs[c].under := by
    have hs : (if (codeOf cs)[i].over then 0 else 1) = 1 := by simp [hov]
    rw [arcAt_codeOf, nUnd_succ _ _ hi, hnu, hs]
    have hb := cntU_lt cs[c] (List.getElem_mem hcl)
    have e : cntU cs cs[c].under + 1 + cs.length - 1 = cntU cs cs[c].under + cs.length := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  -- the arc before it is `a = (e - 1) mod c`
  have h2 : arcAt (codeOf cs) i = (cntU cs cs[c].under + cs.length - 1) % cs.length := by
    rw [arcAt_codeOf, hnu]
  -- the arc of the over event of `c`
  obtain ⟨_, _, _, _, _, h3⟩ := row_data hP hD c hcl
  have key := zmod_of_fox_row (fox_row_at hP hD x hlen hrow c hcl)
  rw [hcid, xa_foxFun (codeOf cs) hc x (arcAt (codeOf cs) (i + 1)) (arcAt_lt _ hc _),
    xa_foxFun (codeOf cs) hc x (arcAt (codeOf cs) (ovIdx (codeOf cs) c)) (arcAt_lt _ hc _),
    xa_foxFun (codeOf cs) hc x (arcAt (codeOf cs) i) (arcAt_lt _ hc _), h1, h2, h3]
  refine Eq.trans ?_ (ac_R7 _ _ _).symm
  exact key

/-! ## L2: each crossing has one over event -/

/-- **L2.**  Every crossing name labels at most one over event of `codeOf cs`. -/
theorem uniqueOver_codeOf {cs : List Crossing} (hP : PosDen cs) (hD : DistinctPos cs) :
    UniqueOver (codeOf cs) := by
  -- an over event of the code is the sorted over passage of its crossing
  have hover : ∀ m (hm : m < (sortedP cs).length), (sortedP cs)[m].2.over = true →
      ∃ k, ∃ hk : k < cs.length, (sortedP cs)[m] = (cs[k].over, ⟨k, true, true⟩) := by
    intro m hm hov'
    obtain ⟨k, hk, h⟩ := (mem_passages cs _).1 ((sortedP_perm cs).subset (List.getElem_mem hm))
    rcases h with h | h
    · rw [h] at hov'
      simp at hov'
    · exact ⟨k, hk, h⟩
  intro i j hi hj hoi hoj hcid
  obtain ⟨hi', hGi, -⟩ := passage_at hP hD i hi
  obtain ⟨hj', hGj, -⟩ := passage_at hP hD j hj
  have hsi : (sortedP cs)[i].2.over = true := by rw [← hGi]; exact hoi
  have hsj : (sortedP cs)[j].2.over = true := by rw [← hGj]; exact hoj
  obtain ⟨k1, hk1, e1⟩ := hover i hi' hsi
  obtain ⟨k2, hk2, e2⟩ := hover j hj' hsj
  have c1 : (codeOf cs)[i].cid = k1 := by rw [hGi, e1]
  have c2 : (codeOf cs)[j].cid = k2 := by rw [hGj, e2]
  have hk : k1 = k2 := c1.symm.trans (hcid.trans c2)
  subst hk
  have hpw : ∀ m n (hm : m < (sortedP cs).length) (hn : n < (sortedP cs).length), m < n →
      keyOf (sortedP cs)[m].1 < keyOf (sortedP cs)[n].1 := fun m n hm hn h =>
    (List.pairwise_iff_getElem.1 (sortedP_pairwise hP hD)) m n hm hn h
  rcases lt_trichotomy i j with h | h | h
  · have := hpw i j hi' hj' h
    rw [e1, e2] at this
    simp at this
  · exact h
  · have := hpw j i hj' hi' h
    rw [e1, e2] at this
    simp at this

/-! ## L3: distinct colourings give distinct arc solutions -/

/-- A list of length `cs.length` is recovered from its arc function (the values lie below 7). -/
theorem foxFun_inj {cs : List Crossing} {x y : List ℕ}
    (hx : x.length = cs.length) (hy : y.length = cs.length) (hxl : ∀ a ∈ x, a < 7) (hyl : ∀ a ∈ y, a < 7)
    (h : foxFun (nUnd (codeOf cs) (codeOf cs).length) x = foxFun (nUnd (codeOf cs) (codeOf cs).length) y) :
    x = y := by
  have hv : ∀ k, k < cs.length → x.getD k 0 = y.getD k 0 := by
    intro k hk
    have hk' : k < nUnd (codeOf cs) (codeOf cs).length := by rw [nUnd_total]; exact hk
    have e := congrFun h ⟨k, hk'⟩
    have e2 := congrArg (ZMod.val : ZMod 7 → ℕ) e
    simp only [foxFun] at e2
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (getD_lt7 x hxl k),
      Nat.mod_eq_of_lt (getD_lt7 y hyl k)] at e2
    exact e2
  refine List.ext_getElem (hx.trans hy.symm) fun k h1 h2 => ?_
  have := hv k (by omega)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this

/-- the lists of a certificate have length `cs.length`, so there is at least one arc -/
theorem fox_len_pos {n : ℕ} (xs : List (List ℕ)) (hnd : xs.Nodup) (h8 : 8 ≤ xs.length)
    (hl : ∀ x ∈ xs, x.length = n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exfalso
    have hall : ∀ x ∈ xs, x = [] := fun x hx => List.length_eq_zero_iff.1 (by rw [hl x hx, h0])
    have hsub : xs.toFinset ⊆ {[]} := fun x hx => Finset.mem_singleton.2 (hall x (List.mem_toFinset.1 hx))
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton, List.toFinset_card_of_nodup hnd] at this
    omega
  · exact h0

/-- **L3.**  Eight distinct Fox colourings give at least eight arc solutions, hence `8 <= colG`. -/
theorem eight_le_colG {cs : List Crossing} (hP : PosDen cs) (hD : DistinctPos cs)
    (hc : 0 < nUnd (codeOf cs) (codeOf cs).length) (xs : List (List ℕ)) (hnd : xs.Nodup) (h8 : 8 ≤ xs.length)
    (hx : ∀ x ∈ xs, x.length = cs.length ∧ (∀ a ∈ x, a < 7) ∧ ∀ r ∈ foxRows cs, dotI r x % 7 = 0) :
    8 ≤ colG R7 (codeOf cs) := by
  classical
  have hcard : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup hnd
  have hle : xs.toFinset.card ≤ (Finset.univ.filter (ArcSol (Q := R7) (codeOf cs) hc)).card := by
    apply Finset.card_le_card_of_injOn (fun x => foxFun (nUnd (codeOf cs) (codeOf cs).length) x)
    · intro x hxm
      have hxs : x ∈ xs := List.mem_toFinset.1 (Finset.mem_coe.1 hxm)
      obtain ⟨hl, _, hr⟩ := hx x hxs
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, arcSol_of_fox hP hD hc x hl hr⟩
    · intro x hxm y hym hxy
      have hxs : x ∈ xs := List.mem_toFinset.1 (Finset.mem_coe.1 hxm)
      have hys : y ∈ xs := List.mem_toFinset.1 (Finset.mem_coe.1 hym)
      obtain ⟨hxl, hx7, -⟩ := hx x hxs
      obtain ⟨hyl, hy7, -⟩ := hx y hys
      exact foxFun_inj hxl hyl hx7 hy7 hxy
  have hcolG := card_le_colG (Q := R7) (codeOf cs) (uniqueOver_codeOf hP hD) hc
  omega

/-! ## The main statements -/

/-- **Main link, in terms of the Fox colouring.**  A polygon word whose diagram `cs` has a list `xs` of eight
    distinct Fox colourings (residues mod 7 of the crossing rows, all entries below 7) satisfies `7 < colP`. -/
theorem colP_gt_of_fox (D : V3) (w : List Nat) (hpoly : Len52.IsPolygon w) (hz : 0 < D.z)
    {cs : List Crossing} (hcs : diagram D w = some cs) (xs : List (List ℕ)) (hnd : xs.Nodup)
    (h8 : 8 ≤ xs.length)
    (hx : ∀ x ∈ xs, x.length = cs.length ∧ (∀ a ∈ x, a < 7) ∧ ∀ r ∈ foxRows cs, dotI r x % 7 = 0) :
    7 < colP R7 (dA D.x D.z) (dA D.y D.z) (wpoly w) := by
  have hP : PosDen cs := posDen_of_diagram hcs
  have hD : DistinctPos cs := distinctPos_of_diagram hcs
  have hlen : 0 < cs.length := fox_len_pos xs hnd h8 (fun x hxm => (hx x hxm).1)
  have hc : 0 < nUnd (codeOf cs) (codeOf cs).length := by rw [nUnd_total]; exact hlen
  have h7 := eight_le_colG hP hD hc xs hnd h8 hx
  have hvs : (Len52.vset w).Nodup := hpoly.2.2.2
  unfold colP
  rw [← vset_ptOf, colG_gevs_eq hz hvs hcs]
  omega

/-- **Main link.**  The statement for a certificate of `Lean42.Certs`. -/
theorem colP_gt_of_certOK (D : V3) (w : List Nat) (hpoly : Len52.IsPolygon w) (hz : 0 < D.z)
    (xs : List (List Nat)) (h : Certs.certOK D w xs = true) :
    7 < colP R7 (dA D.x D.z) (dA D.y D.z) (wpoly w) := by
  obtain ⟨cs, hcs, hnd, h8, hx⟩ := Certs.certOK_sound D w xs h
  exact colP_gt_of_fox D w hpoly hz hcs xs hnd h8 hx

/-- the 48 images of the word `wordW` are polygons; checked by the kernel for each symmetry -/
def polyOK (w : List Nat) : Bool :=
  decide (4 ≤ w.length) && w.all (fun d => decide (d < 6)) && decide (Len52.vtx w w.length = 0) &&
    decide (Len52.vset w).Nodup

theorem polyOK_sound (w : List Nat) (h : polyOK w = true) : Len52.IsPolygon w := by
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, fun d hd => by simpa using h2 d hd, h3, h4⟩

theorem polyAll_ok : (List.range 48).all (fun s => polyOK (Certs.wordW.map (Certs.symF s))) = true := by
  decide +kernel

theorem isPolygon_sym (s : ℕ) (hs : s < 48) : Len52.IsPolygon (Certs.wordW.map (Certs.symF s)) :=
  polyOK_sound _ (List.all_eq_true.1 polyAll_ok s (List.mem_range.2 hs))

/-- **Corollary for the images.**  For `s < 48` and a direction `D` of `colorDirs`, the image word
    `wordW.map (symF s)` has `7 < colP`. -/
theorem colP_gt_of_symD (s : ℕ) (hs : s < 48) (D : V3) (hD : D ∈ Len52.colorDirs) :
    7 < colP R7 (dA D.x D.z) (dA D.y D.z) (wpoly (Certs.wordW.map (Certs.symF s))) := by
  obtain ⟨xs, hxs⟩ := Certs.cert_all s hs D hD
  have hz : 0 < D.z := by
    simp [Len52.colorDirs] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact colP_gt_of_certOK D _ (isPolygon_sym s hs) hz xs hxs

end Lean42
