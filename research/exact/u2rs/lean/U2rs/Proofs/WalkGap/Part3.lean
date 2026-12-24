import U2rs.Proofs.Rel
import U2rs.Proofs.WalkLeg
import L42.SP.GW.Gap
import L42.SP.Aot
import U2rs.Proofs.WalkGap.Part2

/-! Part 3 of 3 of `U2rs.Proofs.WalkGap` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
namespace U2rs
namespace WalkGap
open Aeneas L42 L42.SP Lean42.Spec

private local instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Std.Array.repeat 3#usize 0#i32, Std.Array.repeat 3#usize 0#u64, Std.Array.repeat 56#usize 0#i32⟩⟩

section Entries
variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
  {occ : Array Bool} {st : L42.St} (hG : Good w occ st)
  {s : Srch} {N : Nat} (hrel : Rel s occ st N)
include hS hN hG

include hrel in
/-- Admissibility fact (3): when `r1 ≥ 2`, `q_{r1 - 1}` and `q_{r1 - 2}` satisfy every guard of
`gw_entry2` and `gw_entry2_from`, and for every `j ≤ r1 - 2` we have
`mdist (q_j) (q_{r1 - 2}) + 2 ≤ r1 - j`. -/
theorem gap_entry2_ok (hR2 : 2 ≤ gapLen w st) :
    let r1 := gapLen w st
    let kq := gapK w st (r1 - 1)
    let c := gapV w st (r1 - 1)
    let k2 := gapK w st (r1 - 2)
    let c2 := gapV w st (r1 - 2)
    kq < 6 ∧
    ¬ (0 ≤ rustT1 s ∧ (kq : Int) = ((((rustT1 s).toNat ^^^ 1) : Nat) : Int)) ∧
    (c : Int) = (st.tlE : Int) - stepDelta kq ∧
    c ≠ st.hdE ∧
    ((s.cinf.val[c]!).val &&& 128) = 0 ∧
    k2 < 6 ∧
    k2 ≠ kq ^^^ 1 ∧
    ¬ (0 ≤ rustT0 s ∧ (k2 : Int) = ((((rustT0 s).toNat ^^^ 1) : Nat) : Int)) ∧
    (c2 : Int) = (c : Int) - stepDelta k2 ∧
    c2 ≠ st.tlE ∧
    (c2 = st.hdE ∨ ((s.cinf.val[c2]!).val &&& 128) = 0) ∧
    (∀ j ≤ r1 - 2, mdist (gapV w st j) c2 + 2 ≤ r1 - j) := by
  have h4 := len4 hS hN
  have hgap := hG.gap
  obtain ⟨hkq6, hnt1, hc_eq, _⟩ := gap_entry1_ok hS hN hG hrel
  have hc_ne_hd : gapV w st (gapLen w st - 1) ≠ st.hdE :=
    gapV_ne_hd hS hN hG (by omega) (by omega)
  have hc_free : ((s.cinf.val[gapV w st (gapLen w st - 1)]!).val &&& 128) = 0 :=
    gapV_cinf_free hS hN hG hrel (by omega) (by omega)
  have hk2_lt : gapK w st (gapLen w st - 2) < 6 := gapK_lt hS hN hG _
  have hk2_ne_kq : gapK w st (gapLen w st - 2) ≠ gapK w st (gapLen w st - 1) ^^^ 1 := by
    have hno := gap_interior_noU1 hS hN hG (u := gapLen w st - 2) (by omega)
    rw [show gapLen w st - 2 + 1 = gapLen w st - 1 by omega, ← rev_eq_xor hk2_lt] at hno
    rw [← rev_eq_xor hkq6]
    exact ne_rev_symm hno
  have hk2_nt0 : ¬ (0 ≤ rustT0 s ∧
      (gapK w st (gapLen w st - 2) : Int) = ((((rustT0 s).toNat ^^^ 1) : Nat) : Int)) := by
    have hp := gap_tail_prev_not_rev_t0 hS hN hG hrel
    dsimp only at hp
    rwa [if_pos hR2] at hp
  have hc2_eq : (gapV w st (gapLen w st - 2) : Int) =
      (gapV w st (gapLen w st - 1) : Int) - stepDelta (gapK w st (gapLen w st - 2)) := by
    have hb := gapV_back_eq hS hN hG (j := gapLen w st - 2) (by omega)
    rw [show gapLen w st - 2 + 1 = gapLen w st - 1 by omega] at hb
    exact hb
  have hc2_ne_tl : gapV w st (gapLen w st - 2) ≠ st.tlE := by
    unfold gapV gapLen at *
    rw [tlE_eq hG]
    intro he
    rcases Pv_inj hS hN (by omega) (by omega) he with h | h | h <;> omega
  have hc2_free : gapV w st (gapLen w st - 2) = st.hdE ∨
      ((s.cinf.val[gapV w st (gapLen w st - 2)]!).val &&& 128) = 0 := by
    by_cases h2 : gapLen w st = 2
    · left
      rw [h2]
      exact gapV_zero hS hN hG
    · right
      exact gapV_cinf_free hS hN hG hrel (by omega) (by omega)
  have hdist : ∀ j ≤ gapLen w st - 2,
      mdist (gapV w st j) (gapV w st (gapLen w st - 2)) + 2 ≤ gapLen w st - j := by
    intro j hj
    have hd := gapV_mdist_le hS hN hG hj (by omega : gapLen w st - 2 ≤ gapLen w st)
    omega
  exact ⟨hkq6, hnt1, hc_eq, hc_ne_hd, hc_free, hk2_lt, hk2_ne_kq, hk2_nt0, hc2_eq, hc2_ne_tl,
    hc2_free, hdist⟩

/-- Combined `ent_dist` admissibility for any `j < gapLen w st`:
either `j = r1 - 1` (so `q_j = q_{r1 - 1}` is the entry cell and `1 ≤ r1 - j`),
or `j ≤ r1 - 2` (so `r1 ≥ 2` and `mdist q_j q_{r1 - 2} + 2 ≤ r1 - j`, while `1 ≤ r1 - j` too). -/
theorem gap_ent_dist_cases {j : Nat} (hj : j < gapLen w st) :
    1 ≤ gapLen w st - j ∧
    (gapV w st j = gapV w st (gapLen w st - 1) ∨
      (2 ≤ gapLen w st ∧ j ≤ gapLen w st - 2 ∧
        mdist (gapV w st j) (gapV w st (gapLen w st - 2)) + 2 ≤ gapLen w st - j)) := by
  refine ⟨by omega, ?_⟩
  by_cases hlast : j = gapLen w st - 1
  · left; rw [hlast]
  · right
    have hj2 : j ≤ gapLen w st - 2 := by omega
    have hR2 : 2 ≤ gapLen w st := by omega
    have hd := gapV_mdist_le hS hN hG hj2 (by omega : gapLen w st - 2 ≤ gapLen w st)
    exact ⟨hR2, hj2, by omega⟩

end Entries

/-! ## 5. Pending obligations and `gw_collect` / `gw_dominate` admissibility -/

section Pending

variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
  {occ : Array Bool} {st : L42.St} (hG : Good w occ st)
  {s : Srch} {N : Nat} (hrel : Rel s occ st N)

include hS hN hG hrel

/-- Admissibility fact (1): every pending Rust obligation `k < nn` of row `li` has an interior
gap-walk site `q_j` (`1 ≤ j < r1`) that passes `gw_collect`'s triangle-inequality filter
`mdist hd q_j + mdist q_j tl ≤ r1`. -/
theorem gap_pend_site {li nn : Std.Usize} (hpr : PendRel s li nn st.pend)
    {k : Nat} (hk : k < nn.val) :
    let ob := s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!
    ∃ j u, 1 ≤ j ∧ j < gapLen w st ∧ u < ob.cnt.val ∧
      (ob.site.val[u]!).val.toNat = gapV w st j ∧
      mdist st.hdE (gapV w st j) ≤ j ∧
      mdist (gapV w st j) st.tlE ≤ gapLen w st - j ∧
      mdist st.hdE (gapV w st j) + mdist (gapV w st j) st.tlE ≤ gapLen w st ∧
      freeC occ st.tlE (gapV w st j) = true ∧
      ((s.cinf.val[gapV w st j]!).val &&& 128) = 0 := by
  intro ob
  obtain ⟨C, hC_mem, hC_sub⟩ := hpr.ob_sub k hk
  obtain ⟨x, hx_mem, p, hp1, hp2, rfl⟩ := hG.pend C hC_mem
  obtain ⟨u, hu, hup⟩ := hC_sub (Pv w p) hx_mem
  have hgap := hG.gap
  refine ⟨p - st.H, u, by omega, by unfold gapLen; omega, hu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold gapV
    rw [show st.H + (p - st.H) = p by omega]
    exact hup
  · have h1 := gapV_mdist_le hS hN hG (a := 0) (b := p - st.H) (by omega) (by unfold gapLen; omega)
    rw [gapV_zero hS hN hG] at h1
    omega
  · have h2 := gapV_mdist_le hS hN hG (a := p - st.H) (b := gapLen w st)
      (by unfold gapLen; omega) (le_refl _)
    rw [gapV_end hS hN hG] at h2
    exact h2
  · have h1 := gapV_mdist_le hS hN hG (a := 0) (b := p - st.H) (by omega) (by unfold gapLen; omega)
    have h2 := gapV_mdist_le hS hN hG (a := p - st.H) (b := gapLen w st)
      (by unfold gapLen; omega) (le_refl _)
    rw [gapV_zero hS hN hG] at h1
    rw [gapV_end hS hN hG] at h2
    unfold gapLen at h2 ⊢
    omega
  · exact gapV_freeC hS hN hG (by omega) (by unfold gapLen; omega)
  · exact gapV_cinf_free hS hN hG hrel (by omega) (by unfold gapLen; omega)

end Pending

/-- Sub-collection helper for `gw_dominate`: if every obligation mask `msk[i]` (`i < k`) contains a
collected site visited by the gap walk in `1 .. r1 - 1`, then every kept mask `keep[j]` drawn from
`msk[0..k)` also contains a gap-walk site in `1 .. r1 - 1`. -/
theorem gap_dominate_subset {w : List Nat} {st : L42.St} {m k kk : Nat}
    {cell msk keep : Nat → Nat}
    (hmsk : ∀ i < k, ∃ c j, c < m ∧ 1 ≤ j ∧ j < gapLen w st ∧
      cell c = gapV w st j ∧ (msk i).testBit c = true)
    (hkeep : ∀ t < kk, ∃ i < k, keep t = msk i) :
    ∀ t < kk, ∃ c j, c < m ∧ 1 ≤ j ∧ j < gapLen w st ∧
      cell c = gapV w st j ∧ (keep t).testBit c = true := by
  intro t ht
  obtain ⟨i, hi, heq⟩ := hkeep t ht
  rw [heq]
  exact hmsk i hi

/-! ## 6. Per-axis counts along the gap walk, `trav` bounds, `AotLow`, and `wc_pass` -/

/-- Number of axis-`A` letters among the first `j` steps of the gap walk (`w_H .. w_{H+j-1}`). -/
def gapPrefCnt (w : List Nat) (st : L42.St) (A j : Nat) : Nat :=
  countAxis A ((w.drop st.H).take j)

/-- Number of axis-`A` letters among the remaining `r1 - j` steps of the gap walk (`w_{H+j} .. w_{N-T-1}`). -/
def gapRemCnt (w : List Nat) (st : L42.St) (A j : Nat) : Nat :=
  countAxis A ((w.drop (st.H + j)).take (gapLen w st - j))

/-- Total number of axis-`A` letters in the gap (`gapL w st.H st.T`). -/
def gapTotCnt (w : List Nat) (st : L42.St) (A : Nat) : Nat :=
  countAxis A (gapL w st.H st.T)

theorem countAxis_drop_take_split (w : List Nat) (A a : Nat) :
    ∀ j n, a + j + n ≤ w.length →
      countAxis A ((w.drop a).take j) + countAxis A ((w.drop (a + j)).take n) =
        countAxis A ((w.drop a).take (j + n))
  | _, 0, _ => by simp [countAxis]
  | j, n + 1, h => by
    have ih := countAxis_drop_take_split w A a j n (by omega)
    rw [show j + (n + 1) = (j + n) + 1 by omega,
      take_drop_succ w (a := a + j) (n := n) (by omega),
      take_drop_succ w (a := a) (n := j + n) (by omega),
      countAxis_append, countAxis_append,
      show a + j + n = a + (j + n) by omega]
    omega

theorem countAxis_sum_drop_take {w : List Nat} (h6 : ∀ d ∈ w, d < 6) (a : Nat) :
    ∀ n, a + n ≤ w.length →
      countAxis 0 ((w.drop a).take n) + countAxis 1 ((w.drop a).take n) +
        countAxis 2 ((w.drop a).take n) = n
  | 0, _ => by simp [countAxis]
  | n + 1, h => by
    have ih := countAxis_sum_drop_take h6 a n (by omega)
    rw [take_drop_succ w (by omega), countAxis_append, countAxis_append, countAxis_append,
      countAxis_single, countAxis_single, countAxis_single]
    have h1 := axis_sum_one (dir_lt h6 (a + n))
    omega

theorem gapPrefCnt_zero (w : List Nat) (st : L42.St) (A : Nat) :
    gapPrefCnt w st A 0 = 0 := by
  simp [gapPrefCnt, countAxis]

theorem gapPrefCnt_succ {w : List Nat} {st : L42.St} (hgap : st.H + st.T < w.length)
    (A : Nat) {j : Nat} (hj : j < gapLen w st) :
    gapPrefCnt w st A (j + 1) =
      gapPrefCnt w st A j + if axis (gapK w st j) = A then 1 else 0 := by
  unfold gapPrefCnt gapK gapLen at *
  rw [take_drop_succ w (by omega), countAxis_append, countAxis_single]

theorem gapPrefCnt_add_remCnt {w : List Nat} {st : L42.St} (hgap : st.H + st.T < w.length)
    (A : Nat) {j : Nat} (hj : j ≤ gapLen w st) :
    gapPrefCnt w st A j + gapRemCnt w st A j = gapTotCnt w st A := by
  unfold gapPrefCnt gapRemCnt gapTotCnt gapL gapLen at *
  have h := countAxis_drop_take_split w A st.H j (w.length - st.H - st.T - j) (by omega)
  rw [show j + (w.length - st.H - st.T - j) = w.length - st.T - st.H by omega] at h
  exact h

theorem gapTotCnt_add_placed {w : List Nat} {st : L42.St} (hgap : st.H + st.T < w.length)
    (A : Nat) :
    countAxis A (placed w st.H st.T) + gapTotCnt w st A = countAxis A w := by
  unfold gapTotCnt
  exact (countAxis_split w (Nat.le_of_lt hgap) A).symm

theorem gapPrefCnt_sum {w : List Nat} (h6 : ∀ d ∈ w, d < 6) {st : L42.St}
    (hgap : st.H + st.T < w.length) {j : Nat} (hj : j ≤ gapLen w st) :
    gapPrefCnt w st 0 j + gapPrefCnt w st 1 j + gapPrefCnt w st 2 j = j := by
  unfold gapPrefCnt gapLen at *
  exact countAxis_sum_drop_take h6 st.H j (by omega)

theorem gapRemCnt_sum {w : List Nat} (h6 : ∀ d ∈ w, d < 6) {st : L42.St}
    (hgap : st.H + st.T < w.length) {j : Nat} (hj : j ≤ gapLen w st) :
    gapRemCnt w st 0 j + gapRemCnt w st 1 j + gapRemCnt w st 2 j = gapLen w st - j := by
  unfold gapRemCnt gapLen at *
  exact countAxis_sum_drop_take h6 (st.H + j) (w.length - st.H - st.T - j) (by omega)

section AxisTravel

variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
  {occ : Array Bool} {st : L42.St} (hG : Good w occ st)

include hS hN hG

omit hS hN hG in
theorem isCoord_coordV3 {A : Nat} (hA : A < 3) : IsCoord' (coordV3 A) A := by
  rcases (show A = 0 ∨ A = 1 ∨ A = 2 by omega) with rfl | rfl | rfl
  · exact isCoord_x
  · exact isCoord_y'
  · exact isCoord_z'

theorem gapV_axCoord {A m : Nat} (hA : A < 3) (hm : m ≤ gapLen w st) :
    axCoord A (gapV w st m) = coordV3 A (vtx w (st.H + m)) := by
  have hgap := hG.gap
  unfold gapV gapLen at *
  have hin := vtx_inB hS hN (m := st.H + m) (by omega)
  unfold Pv
  rcases (show A = 0 ∨ A = 1 ∨ A = 2 by omega) with rfl | rfl | rfl
  · exact cx_pk hin
  · exact cy_pk hin
  · exact cz_pk hin

/-- Travel lower bound along the suffix of the gap walk from `j` to `r1`, allowing overshoot
(`co(q_{ml}) ≤ lo` and `hi ≤ co(q_{mh})`), as produced by Rust's `wc_l[rem]` and `wc_h[rem]`. -/
theorem gapRemCnt_ge_trav {A j : Nat} (hA : A < 3) (hj : j ≤ gapLen w st) {lo hi : Int}
    (hlo_s : lo ≤ axCoord A (gapV w st j))
    (hlo_t : lo ≤ axCoord A (gapV w st (gapLen w st)))
    (hhi_s : axCoord A (gapV w st j) ≤ hi)
    (hhi_t : axCoord A (gapV w st (gapLen w st)) ≤ hi)
    (hml : ∃ ml, j ≤ ml ∧ ml ≤ gapLen w st ∧ axCoord A (gapV w st ml) ≤ lo)
    (hmh : ∃ mh, j ≤ mh ∧ mh ≤ gapLen w st ∧ hi ≤ axCoord A (gapV w st mh)) :
    L42.trav (axCoord A (gapV w st j)) (axCoord A (gapV w st (gapLen w st))) lo hi ≤
      (gapRemCnt w st A j : Int) := by
  have hgap := hG.gap
  obtain ⟨ml, hml1, hml2, hml_le⟩ := hml
  obtain ⟨mh, hmh1, hmh2, hmh_ge⟩ := hmh
  set g : Nat → Int := fun t => coordV3 A (vtx w t)
  have hg_j : axCoord A (gapV w st j) = g (st.H + j) := gapV_axCoord hS hN hG hA hj
  have hg_end : axCoord A (gapV w st (gapLen w st)) = g (st.H + gapLen w st) :=
    gapV_axCoord hS hN hG hA (le_refl _)
  have hg_ml : axCoord A (gapV w st ml) = g (st.H + ml) := gapV_axCoord hS hN hG hA hml2
  have hg_mh : axCoord A (gapV w st mh) = g (st.H + mh) := gapV_axCoord hS hN hG hA hmh2
  have hend : st.H + j + (gapLen w st - j) = st.H + gapLen w st := by omega
  have hat_l : Att g (st.H + j) (st.H + j + (gapLen w st - j)) (g (st.H + ml)) :=
    ⟨st.H + ml, by omega, by omega, rfl⟩
  have hat_h : Att g (st.H + j) (st.H + j + (gapLen w st - j)) (g (st.H + mh)) :=
    ⟨st.H + mh, by omega, by omega, rfl⟩
  have htr := trav_le g (st.H + j) (gapLen w st - j) hat_l hat_h
    (by omega) (by rw [hend]; omega) (by omega) (by rw [hend]; omega)
  rw [hend] at htr
  have htv := tv_count hS.1.2.1 (isCoord_coordV3 hA) (st.H + j) (gapLen w st - j)
    (by unfold gapLen at hj ⊢; omega)
  have hmono : L42.trav (g (st.H + j)) (g (st.H + gapLen w st)) lo hi ≤
      L42.trav (g (st.H + j)) (g (st.H + gapLen w st)) (g (st.H + ml)) (g (st.H + mh)) := by
    unfold L42.trav
    omega
  rw [hg_j, hg_end]
  unfold gapRemCnt
  exact le_trans hmono (le_trans htr (by simpa [gapLen] using htv.le))

/-- Clamped `wc_pass` form of `gapRemCnt_ge_trav`: handles both `rem = 0` (sentinels outside
`[min q_j tl, max q_j tl]`) and `rem ≠ 0` uniformly. -/
theorem gapRemCnt_ge_trav_clamped {A j : Nat} (hA : A < 3) (hj : j ≤ gapLen w st) {wcl wch : Int}
    (hwcl : wcl ≥ min (axCoord A (gapV w st j)) (axCoord A (gapV w st (gapLen w st))) ∨
      ∃ ml, j ≤ ml ∧ ml ≤ gapLen w st ∧ axCoord A (gapV w st ml) ≤ wcl)
    (hwch : wch ≤ max (axCoord A (gapV w st j)) (axCoord A (gapV w st (gapLen w st))) ∨
      ∃ mh, j ≤ mh ∧ mh ≤ gapLen w st ∧ wch ≤ axCoord A (gapV w st mh)) :
    L42.trav (axCoord A (gapV w st j)) (axCoord A (gapV w st (gapLen w st)))
      (min (min (axCoord A (gapV w st j)) (axCoord A (gapV w st (gapLen w st)))) wcl)
      (max (max (axCoord A (gapV w st j)) (axCoord A (gapV w st (gapLen w st)))) wch) ≤
      (gapRemCnt w st A j : Int) := by
  have hml : ∃ ml, j ≤ ml ∧ ml ≤ gapLen w st ∧
      axCoord A (gapV w st ml) ≤
        min (min (axCoord A (gapV w st j)) (axCoord A (gapV w st (gapLen w st)))) wcl := by
    rcases hwcl with hge | ⟨ml, h1, h2, hle⟩
    · by_cases hjt : axCoord A (gapV w st j) ≤ axCoord A (gapV w st (gapLen w st))
      · exact ⟨j, le_refl _, hj, by omega⟩
      · exact ⟨gapLen w st, hj, le_refl _, by omega⟩
    · by_cases h1' : wcl ≤ min (axCoord A (gapV w st j)) (axCoord A (gapV w st (gapLen w st)))
      · exact ⟨ml, h1, h2, by omega⟩
      · by_cases hjt : axCoord A (gapV w st j) ≤ axCoord A (gapV w st (gapLen w st))
        · exact ⟨j, le_refl _, hj, by omega⟩
        · exact ⟨gapLen w st, hj, le_refl _, by omega⟩
  have hmh : ∃ mh, j ≤ mh ∧ mh ≤ gapLen w st ∧
      max (max (axCoord A (gapV w st j)) (axCoord A (gapV w st (gapLen w st)))) wch ≤
        axCoord A (gapV w st mh) := by
    rcases hwch with hle | ⟨mh, h1, h2, hge⟩
    · by_cases hjt : axCoord A (gapV w st j) ≤ axCoord A (gapV w st (gapLen w st))
      · exact ⟨gapLen w st, hj, le_refl _, by omega⟩
      · exact ⟨j, le_refl _, hj, by omega⟩
    · by_cases h1' : max (axCoord A (gapV w st j)) (axCoord A (gapV w st (gapLen w st))) ≤ wch
      · exact ⟨mh, h1, h2, by omega⟩
      · by_cases hjt : axCoord A (gapV w st j) ≤ axCoord A (gapV w st (gapLen w st))
        · exact ⟨gapLen w st, hj, le_refl _, by omega⟩
        · exact ⟨j, le_refl _, hj, by omega⟩
  exact gapRemCnt_ge_trav hS hN hG hA hj (by omega) (by omega) (by omega) (by omega) hml hmh

/-- Bridge from Surface B's `Aot.AotLow` (`aot_l[q] ≤ evenUp (c_q + axNeed_q)`) to `WalkGap.AotLow`
(`aot_l[q] ≤ countAxis q w`). -/
theorem aotLow_of_evenUp_axNeed {s : Srch} (hcnt : CntEq w st)
    (h0 : (s.aot_l.val[0]!).val ≤ L42.evenUp ((st.c.x : Int) + L42.axNeed L42.cx st.hdE st.tlE st.pend))
    (h1 : (s.aot_l.val[1]!).val ≤ L42.evenUp ((st.c.y : Int) + L42.axNeed L42.cy st.hdE st.tlE st.pend))
    (h2 : (s.aot_l.val[2]!).val ≤ L42.evenUp ((st.c.z : Int) + L42.axNeed L42.cz st.hdE st.tlE st.pend)) :
    AotLow w s := by
  have hgap := hG.gap
  have hpl : ∀ ob ∈ st.pend, ∃ x ∈ ob, Gap w st.H st.T x := hG.pend
  have nx := axNeed_gap hS hN isCoord_x (co := L42.cx) (fun _ hv => cx_pk hv) hgap st.pend hpl
  have ny := axNeed_gap hS hN isCoord_y' (co := L42.cy) (fun _ hv => cy_pk hv) hgap st.pend hpl
  have nz := axNeed_gap hS hN isCoord_z' (co := L42.cz) (fun _ hv => cz_pk hv) hgap st.pend hpl
  rw [← hdE_eq hG, ← tlE_eq hG] at nx ny nz
  have s0 := countAxis_split w (Nat.le_of_lt hgap) 0
  have s1 := countAxis_split w (Nat.le_of_lt hgap) 1
  have s2 := countAxis_split w (Nat.le_of_lt hgap) 2
  have e0 := count_even hS.1 isCoord_x
  have e1 := count_even hS.1 isCoord_y'
  have e2 := count_even hS.1 isCoord_z'
  obtain ⟨hcx, hcy, hcz⟩ := hcnt
  have L0 := evenUp_le (n := (st.c.x : Int) + L42.axNeed L42.cx st.hdE st.tlE st.pend)
    (F := (countAxis 0 w : Int)) (by omega) (by omega)
  have L1 := evenUp_le (n := (st.c.y : Int) + L42.axNeed L42.cy st.hdE st.tlE st.pend)
    (F := (countAxis 1 w : Int)) (by omega) (by omega)
  have L2 := evenUp_le (n := (st.c.z : Int) + L42.axNeed L42.cz st.hdE st.tlE st.pend)
    (F := (countAxis 2 w : Int)) (by omega) (by omega)
  exact ⟨le_trans h0 L0, le_trans h1 L1, le_trans h2 L2⟩

/-- Admissibility fact (4a): at any step `j ≤ r1` of the gap walk, raising the even-rounded
remaining travel bound `evenUp (cur_A + t_A)` to `s.aot_l[A]` (under `AotLow`) still stays
at most the final count `countAxis A w`. -/
theorem wc_axis_bound_le_final {s : Srch} {N : Nat} (hrel : Rel s occ st N)
    (hcnt : CntEq w st) (hAot : AotLow w s) {A j : Nat} (hA : A < 3) (hj : j ≤ gapLen w st)
    {tA : Int} (htA : tA ≤ (gapRemCnt w st A j : Int)) :
    max (L42.evenUp ((s.cnt.val[A]!).val + (gapPrefCnt w st A j : Int) + tA))
        (s.aot_l.val[A]!).val ≤ (countAxis A w : Int) := by
  have hgap := hG.gap
  have hsplit := gapPrefCnt_add_remCnt hgap A hj
  have hpl := gapTotCnt_add_placed hgap A
  have hcur : (s.cnt.val[A]!).val = (countAxis A (placed w st.H st.T) : Int) := by
    rcases (show A = 0 ∨ A = 1 ∨ A = 2 by omega) with rfl | rfl | rfl
    · rw [hrel.cx, hcnt.1]
    · rw [hrel.cy, hcnt.2.1]
    · rw [hrel.cz, hcnt.2.2]
  have hev : countAxis A w % 2 = 0 := count_even hS.1 (isCoord_coordV3 hA)
  have h1 : L42.evenUp ((s.cnt.val[A]!).val + (gapPrefCnt w st A j : Int) + tA) ≤
      (countAxis A w : Int) :=
    evenUp_le (by omega) (by omega)
  have h2 : (s.aot_l.val[A]!).val ≤ (countAxis A w : Int) := by
    rcases (show A = 0 ∨ A = 1 ∨ A = 2 by omega) with rfl | rfl | rfl
    · exact hAot.1
    · exact hAot.2.1
    · exact hAot.2.2
  exact max_le h1 h2

/-- Admissibility fact (4b): for any per-axis final lower bounds `L0, L1, L2` bounded by the final
counts of `w` (e.g. from `wc_axis_bound_le_final`), at step `j ≤ r1` of the gap walk:
1. the sum of remaining axis deficits `fut_A = max 0 (L_A - cur_A)` satisfies `j + fut ≤ r1`, and
2. the DMON5 sorted test `max L0 (max L1 L2) + max L1 L2 + L2 ≤ w.length` holds. -/
theorem wc_pass_ok {s : Srch} {N : Nat} (hrel : Rel s occ st N) (hcnt : CntEq w st)
    {j : Nat} (hj : j ≤ gapLen w st) {L0 L1 L2 : Int}
    (hL0 : L0 ≤ (countAxis 0 w : Int))
    (hL1 : L1 ≤ (countAxis 1 w : Int))
    (hL2 : L2 ≤ (countAxis 2 w : Int)) :
    let cur0 : Int := (s.cnt.val[0]!).val + (gapPrefCnt w st 0 j : Int)
    let cur1 : Int := (s.cnt.val[1]!).val + (gapPrefCnt w st 1 j : Int)
    let cur2 : Int := (s.cnt.val[2]!).val + (gapPrefCnt w st 2 j : Int)
    (j : Int) + (max 0 (L0 - cur0) + max 0 (L1 - cur1) + max 0 (L2 - cur2)) ≤
      (gapLen w st : Int) ∧
    max L0 (max L1 L2) + max L1 L2 + L2 ≤ (w.length : Int) := by
  have hgap := hG.gap
  have hsp0 := gapPrefCnt_add_remCnt hgap 0 hj
  have hsp1 := gapPrefCnt_add_remCnt hgap 1 hj
  have hsp2 := gapPrefCnt_add_remCnt hgap 2 hj
  have hpl0 := gapTotCnt_add_placed hgap 0
  have hpl1 := gapTotCnt_add_placed hgap 1
  have hpl2 := gapTotCnt_add_placed hgap 2
  have hrem := gapRemCnt_sum hS.1.2.1 hgap hj
  have hsum := countAxis_sum w hS.1.2.1
  have hord := hS.2.2.2.1
  have hc0 : (s.cnt.val[0]!).val = (countAxis 0 (placed w st.H st.T) : Int) := by
    rw [hrel.cx, hcnt.1]
  have hc1 : (s.cnt.val[1]!).val = (countAxis 1 (placed w st.H st.T) : Int) := by
    rw [hrel.cy, hcnt.2.1]
  have hc2 : (s.cnt.val[2]!).val = (countAxis 2 (placed w st.H st.T) : Int) := by
    rw [hrel.cz, hcnt.2.2]
  constructor <;> omega

/-- Direct `wc_pass` admissibility combining `wc_axis_bound_le_final` and `wc_pass_ok`
given per-axis remaining lower bounds `t0, t1, t2` (e.g. from `gapRemCnt_ge_trav_clamped`). -/
theorem wc_pass_of_trav {s : Srch} {N : Nat} (hrel : Rel s occ st N)
    (hcnt : CntEq w st) (hAot : AotLow w s) {j : Nat} (hj : j ≤ gapLen w st)
    {t0 t1 t2 : Int}
    (ht0 : t0 ≤ (gapRemCnt w st 0 j : Int))
    (ht1 : t1 ≤ (gapRemCnt w st 1 j : Int))
    (ht2 : t2 ≤ (gapRemCnt w st 2 j : Int)) :
    let cur0 : Int := (s.cnt.val[0]!).val + (gapPrefCnt w st 0 j : Int)
    let cur1 : Int := (s.cnt.val[1]!).val + (gapPrefCnt w st 1 j : Int)
    let cur2 : Int := (s.cnt.val[2]!).val + (gapPrefCnt w st 2 j : Int)
    let L0 : Int := max (L42.evenUp (cur0 + t0)) (s.aot_l.val[0]!).val
    let L1 : Int := max (L42.evenUp (cur1 + t1)) (s.aot_l.val[1]!).val
    let L2 : Int := max (L42.evenUp (cur2 + t2)) (s.aot_l.val[2]!).val
    (j : Int) + (max 0 (L0 - cur0) + max 0 (L1 - cur1) + max 0 (L2 - cur2)) ≤
      (gapLen w st : Int) ∧
    max L0 (max L1 L2) + max L1 L2 + L2 ≤ (w.length : Int) :=
  wc_pass_ok hS hN hG hrel hcnt hj
    (wc_axis_bound_le_final hS hN hG hrel hcnt hAot (by omega) hj ht0)
    (wc_axis_bound_le_final hS hN hG hrel hcnt hAot (by omega) hj ht1)
    (wc_axis_bound_le_final hS hN hG hrel hcnt hAot (by omega) hj ht2)

end AxisTravel
end WalkGap
end U2rs
