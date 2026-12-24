import U2rs.Proofs.Rel
import U2rs.Proofs.WalkLeg
import L42.SP.GW.Gap
import L42.SP.Aot

/-! # (D1) The gap walk of a surviving word `w` and its admissibility for Rust's `gwalk3`

At a node `(st, occ)` of a `Survive` word `w` (`w.length ≤ L42.maxN`, `Good w occ st`, `Rel s occ st w.length`),
let `r1 = w.length - st.H - st.T` be the number of unplaced letters. The *gap walk* consists of:
* vertices `gapV w st j = Pv w (st.H + j)` for `j = 0, ..., r1` (`q_0 = st.hdE`, `q_{r1} = st.tlE`),
* letters  `gapK w st j = dir w (st.H + j)` for `j = 0, ..., r1 - 1`.

This file establishes all gap-walk properties needed by D3 (`WalkTables.lean`) and D4 (`WalkDfs.lean`):
1. Every vertex lies in `Box` (including `q_{r1}` when `st.T = 0`), consecutive vertices are at
   Manhattan distance 1 (`gapV_adj`), interior vertices (`1 ≤ j < r1`) are distinct from `hd` and `tl`,
   free in L42 (`freeC`) and unblocked in Rust (`cinf & 0x80 = 0`).
2. `legD` and `legHalf` lower bounds along the gap walk, lifted from L42's `fmask` (`allowedB`) to
   Rust's wider free-neighbor mask `w_f` (`allowedR`).
3. Letter rules across both joins (head join `rustH1`/`rustH2`, interior steps, tail join
   `rustT0`/`rustT1`), showing Rust's `blocked` test at the closing step is false.
4. Admissibility of `q_{r1-1}` for `gw_entry1`, of `q_{r1-2}` (when `r1 ≥ 2`) for `gw_entry2` /
   `gw_entry2_from`, and the `ent_dist` lower bound `mdist q_j q_{r1-2} + 2 ≤ r1 - j`.
5. Pending-obligation reachability for `gw_collect` / `gw_dominate`: every Rust pending obligation has
   a gap-walk site `q_j` (`1 ≤ j < r1`) with `mdist hd q_j + mdist q_j tl ≤ r1`.
6. Per-axis counts along the gap walk, `trav` lower bounds (`trav_le` + `trav_mono`) for `wc_l`/`wc_h`,
   and under `AotLow` both the remaining-step bound `j + fut ≤ r1` and the DMON5 sorted test.
-/

set_option maxRecDepth 20000

namespace U2rs.WalkGap
open Aeneas L42 L42.SP Lean42.Spec

/-! ## 1. Gap-walk definitions, grid helpers, and interface predicates -/

/-- Remaining length `r1 = N - H - T` of the gap walk. -/
def gapLen (w : List Nat) (st : L42.St) : Nat := w.length - st.H - st.T

/-- Vertex `q_j = v_{H+j}` (`0 ≤ j ≤ gapLen w st`) of the gap walk. -/
def gapV (w : List Nat) (st : L42.St) (j : Nat) : Nat := Pv w (st.H + j)

/-- Letter `w_{H+j}` (`0 ≤ j < gapLen w st`) of step `j` of the gap walk. -/
def gapK (w : List Nat) (st : L42.St) (j : Nat) : Nat := dir w (st.H + j)

/-- Signed grid offset of direction `k < 6`, matching Rust's `DELTA = [1, -1, 64, -64, 4096, -4096]`. -/
def stepDelta : Nat → Int
  | 0 => 1
  | 1 => -1
  | 2 => 64
  | 3 => -64
  | 4 => 4096
  | _ => -4096

/-- Axis coordinate selector on packed cell indices (`cx`, `cy`, `cz`). -/
def axCoord : Nat → (Nat → Int)
  | 0 => L42.cx
  | 1 => L42.cy
  | _ => L42.cz

/-- Axis coordinate selector on `V3`. -/
def coordV3 : Nat → (V3 → Int)
  | 0 => fun v => v.x
  | 1 => fun v => v.y
  | _ => fun v => v.z

/-- Rust's first tail letter `t0 = if nt ≥ 1 then lt(-nt) else -1` (used in `gw_entries` / `w3_dfsc`). -/
def rustT0 (s : Srch) : Int :=
  if 1 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val).toNat]!).val else -1

/-- Rust's second tail letter `t1 = if nt ≥ 2 then lt(-nt + 1) else -1` (used in `gw_entries` / `w3_dfsc`). -/
def rustT1 (s : Srch) : Int :=
  if 2 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val + 1).toNat]!).val else -1

/-- Rust's last head letter `l1 = if nh ≥ 1 then lt(nh - 1) else 7` (root `l1` of `w3_dfsc`). -/
def rustH1 (s : Srch) : Int :=
  if 1 ≤ s.nh.val then (s.lb.val[(60 + s.nh.val - 1).toNat]!).val else 7

/-- Rust's second-to-last head letter `l2 = if nh ≥ 2 then lt(nh - 2) else 7` (root `l2` of `w3_dfsc`). -/
def rustH2 (s : Srch) : Int :=
  if 2 ≤ s.nh.val then (s.lb.val[(60 + s.nh.val - 2).toNat]!).val else 7

/-- Minimal pending-obligation relation needed for the gap walk: every Rust pending entry
`k < nn` of row `li` is in bounds and contains all sites of some L42 obligation in `pl`. -/
private local instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Std.Array.repeat 3#usize 0#i32, Std.Array.repeat 3#usize 0#u64, Std.Array.repeat 56#usize 0#i32⟩⟩

structure PendRel (s : Srch) (li nn : Std.Usize) (pl : List L42.Ob) : Prop where
  hli : li.val < s.pend.val.length
  hnn : nn.val ≤ 224
  hoi0 : ∀ k < nn.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val
  hoi1 : ∀ k < nn.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length
  ob_sub : ∀ k < nn.val,
    ∃ C ∈ pl, ∀ p ∈ C,
      ∃ u < (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val,
        ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[u]!).val.toNat = p

/-- `AotLow w s`: each axis lower bound stored in `s.aot_l` is at most the final count of
letters of `w` on that axis. -/
def AotLow (w : List Nat) (s : Srch) : Prop :=
  (s.aot_l.val[0]!).val ≤ (countAxis 0 w : Int) ∧
  (s.aot_l.val[1]!).val ≤ (countAxis 1 w : Int) ∧
  (s.aot_l.val[2]!).val ≤ (countAxis 2 w : Int)

/-- `CntEq w st`: `st.c` records the axis counts of the placed letters `placed w st.H st.T`. -/
def CntEq (w : List Nat) (st : L42.St) : Prop :=
  st.c.x = countAxis 0 (placed w st.H st.T) ∧
  st.c.y = countAxis 1 (placed w st.H st.T) ∧
  st.c.z = countAxis 2 (placed w st.H st.T)

theorem cntEq_of_eq {w : List Nat} {st : L42.St} (h : st.c = cntOf (placed w st.H st.T)) :
    CntEq w st := by
  unfold CntEq
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

theorem rev_eq_xor {k : Nat} (hk : k < 6) : rev k = k ^^^ 1 := by
  rcases six_cases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem rv_eq_xor {k : Nat} (hk : k < 6) : rv k = k ^^^ 1 := by
  rw [rv_eq]
  exact rev_eq_xor hk

theorem mdist_mv {u k : Nat} (hu : Box u) (hk : k < 6) : mdist u (mv u k) = 1 := by
  unfold Box at hu
  rcases six_cases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · have e : mv u 0 = u + 1 := rfl
    rw [e, mdist_eq, show (u + 1) % 64 = u % 64 + 1 by omega,
      show (u + 1) / 64 % 64 = u / 64 % 64 by omega, show (u + 1) / 4096 = u / 4096 by omega]
    unfold absd; split <;> split <;> split <;> omega
  · have e : mv u 1 = u - 1 := rfl
    rw [e, mdist_eq, show (u - 1) % 64 = u % 64 - 1 by omega,
      show (u - 1) / 64 % 64 = u / 64 % 64 by omega, show (u - 1) / 4096 = u / 4096 by omega]
    unfold absd; split <;> split <;> split <;> omega
  · have e : mv u 2 = u + 64 := rfl
    rw [e, mdist_eq, show (u + 64) % 64 = u % 64 by omega,
      show (u + 64) / 64 % 64 = u / 64 % 64 + 1 by omega, show (u + 64) / 4096 = u / 4096 by omega]
    unfold absd; split <;> split <;> split <;> omega
  · have e : mv u 3 = u - 64 := rfl
    rw [e, mdist_eq, show (u - 64) % 64 = u % 64 by omega,
      show (u - 64) / 64 % 64 = u / 64 % 64 - 1 by omega, show (u - 64) / 4096 = u / 4096 by omega]
    unfold absd; split <;> split <;> split <;> omega
  · have e : mv u 4 = u + 4096 := rfl
    rw [e, mdist_eq, show (u + 4096) % 64 = u % 64 by omega,
      show (u + 4096) / 64 % 64 = u / 64 % 64 by omega, show (u + 4096) / 4096 = u / 4096 + 1 by omega]
    unfold absd; split <;> split <;> split <;> omega
  · have e : mv u 5 = u - 4096 := rfl
    rw [e, mdist_eq, show (u - 4096) % 64 = u % 64 by omega,
      show (u - 4096) / 64 % 64 = u / 64 % 64 by omega, show (u - 4096) / 4096 = u / 4096 - 1 by omega]
    unfold absd; split <;> split <;> split <;> omega

theorem mv_eq_add_delta {u k : Nat} (hu : Box u) (hk : k < 6) :
    (mv u k : Int) = (u : Int) + stepDelta k := by
  unfold Box at hu
  rcases six_cases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · have e : mv u 0 = u + 1 := rfl; rw [e]; simp [stepDelta]
  · have e : mv u 1 = u - 1 := rfl; rw [e]; simp [stepDelta]; omega
  · have e : mv u 2 = u + 64 := rfl; rw [e]; simp [stepDelta]
  · have e : mv u 3 = u - 64 := rfl; rw [e]; simp [stepDelta]; omega
  · have e : mv u 4 = u + 4096 := rfl; rw [e]; simp [stepDelta]
  · have e : mv u 5 = u - 4096 := rfl; have hs : stepDelta 5 = -4096 := rfl; rw [e, hs]; omega

theorem axis_sum_one {d : Nat} (hd : d < 6) :
    (if axis d = 0 then 1 else 0) + (if axis d = 1 then 1 else 0) +
      (if axis d = 2 then 1 else 0) = 1 := by
  rcases six_cases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## 2. Vertices, box, adjacency, freeness, and leg bounds along the gap walk -/

section GapWalk
variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
  {occ : Array Bool} {st : L42.St} (hG : Good w occ st)
include hS hN hG

theorem gapLen_pos : 1 ≤ gapLen w st := by
  have := hG.gap
  unfold gapLen
  omega

theorem gapV_zero : gapV w st 0 = st.hdE := by
  unfold gapV
  rw [Nat.add_zero, hdE_eq hG]

theorem gapV_end : gapV w st (gapLen w st) = st.tlE := by
  have := hG.gap
  unfold gapV gapLen
  rw [show st.H + (w.length - st.H - st.T) = w.length - st.T by omega, tlE_eq hG]

theorem gapK_lt (j : Nat) : gapK w st j < 6 :=
  dir_lt hS.1.2.1 _

theorem gapV_succ {j : Nat} (hj : j < gapLen w st) :
    mv (gapV w st j) (gapK w st j) = gapV w st (j + 1) := by
  have := hG.gap
  unfold gapV gapK gapLen at *
  rw [mv_Pv hS hN (by omega), Nat.add_assoc]

theorem gapV_pred {j : Nat} (hj : j < gapLen w st) :
    mv (gapV w st (j + 1)) (rev (gapK w st j)) = gapV w st j := by
  have := hG.gap
  unfold gapV gapK gapLen at *
  have h := mvrev_Pv hS hN (p := st.H + j + 1) (by omega) (by omega)
  simpa [Nat.add_assoc] using h

/-- `Box (Pv w p)` extended to `p ≤ w.length` (the closing vertex `v_N = 0` is `ORG`). -/
theorem box_Pv_le {p : Nat} (hp : p ≤ w.length) : Box (Pv w p) := by
  by_cases hlt : p < w.length
  · exact box_Pv hS hN hG hlt
  · have he : p = w.length := by omega
    subst he
    unfold Pv
    rw [hS.1.2.2.1, ← ORG_eq]
    exact box_ORG

theorem box_gapV {j : Nat} (hj : j ≤ gapLen w st) : Box (gapV w st j) := by
  have := hG.gap
  unfold gapV gapLen at *
  exact box_Pv_le hS hN hG (by omega)

theorem gapV_lt {j : Nat} (hj : j ≤ gapLen w st) : gapV w st j < 131072 := by
  have h := box_lt (box_gapV hS hN hG hj)
  omega

theorem gapV_adj {j : Nat} (hj : j < gapLen w st) :
    mdist (gapV w st j) (gapV w st (j + 1)) = 1 := by
  rw [← gapV_succ hS hN hG hj]
  exact mdist_mv (box_gapV hS hN hG (by omega)) (gapK_lt hS hN hG j)

theorem gapV_step_eq {j : Nat} (hj : j < gapLen w st) :
    (gapV w st (j + 1) : Int) = (gapV w st j : Int) + stepDelta (gapK w st j) := by
  rw [← gapV_succ hS hN hG hj]
  exact mv_eq_add_delta (box_gapV hS hN hG (by omega)) (gapK_lt hS hN hG j)

theorem gapV_back_eq {j : Nat} (hj : j < gapLen w st) :
    (gapV w st j : Int) = (gapV w st (j + 1) : Int) - stepDelta (gapK w st j) := by
  have h := gapV_step_eq hS hN hG hj
  omega

theorem gapV_mdist_le {a b : Nat} (hab : a ≤ b) (hb : b ≤ gapLen w st) :
    mdist (gapV w st a) (gapV w st b) ≤ b - a := by
  have := hG.gap
  unfold gapV gapLen at *
  have h := (mdist_Pv hS hN (i := st.H + a) (j := st.H + b) (by omega) (by omega)).1
  omega

theorem gapV_ne_tl {j : Nat} (hj1 : 1 ≤ j) (hj2 : j < gapLen w st) :
    gapV w st j ≠ st.tlE := by
  have := hG.gap
  unfold gapV gapLen at *
  rw [tlE_eq hG]
  intro he
  rcases Pv_inj hS hN (by omega) (by omega) he with h | h | h <;> omega

theorem gapV_ne_hd {j : Nat} (hj1 : 1 ≤ j) (hj2 : j < gapLen w st) :
    gapV w st j ≠ st.hdE := by
  have := hG.gap
  unfold gapV gapLen at *
  rw [hdE_eq hG]
  intro he
  rcases Pv_inj hS hN (by omega) (by omega) he with h | h | h <;> omega

theorem gapV_occ_free {j : Nat} (hj1 : 1 ≤ j) (hj2 : j < gapLen w st) :
    occ.getD (gapV w st j) false = false := by
  have := hG.gap
  unfold gapV gapLen at *
  exact occ_free hS hN hG.occ (by omega) (by omega)

theorem gapV_allowedB {j : Nat} (hj1 : 1 ≤ j) (hj2 : j < gapLen w st) :
    L42.allowedB (gapV w st j) = true := by
  have hlt := gapV_lt hS hN hG (Nat.le_of_lt hj2)
  rw [← Geometry.allowed_eq _ hlt]
  have := hG.gap
  unfold gapV gapLen at *
  exact allowed_vtx hS hN (by omega) (by omega)

theorem gapV_freeC {j : Nat} (hj1 : 1 ≤ j) (hj2 : j < gapLen w st) :
    freeC occ st.tlE (gapV w st j) = true := by
  have hne := gapV_ne_tl hS hN hG hj1 hj2
  have hocc := gapV_occ_free hS hN hG hj1 hj2
  have halw := gapV_allowedB hS hN hG hj1 hj2
  have hlt := gapV_lt hS hN hG (Nat.le_of_lt hj2)
  rw [← Geometry.allowed_eq _ hlt] at halw
  unfold freeC
  simp [hne, occAt, hocc, halw]

theorem gapV_src {j : Nat} (hj : j < gapLen w st) :
    Src occ st.hdE (gapV w st j) := by
  have := hG.gap
  unfold gapV gapLen at *
  exact src_gap hS hN hG (by omega) (by omega)

/-- Every interior vertex of the gap walk is unblocked in Rust (`cinf & 0x80 = 0`). -/
theorem gapV_cinf_free {s : Srch} {N : Nat} (hrel : Rel s occ st N)
    {j : Nat} (hj1 : 1 ≤ j) (hj2 : j < gapLen w st) :
    ((s.cinf.val[gapV w st j]!).val &&& 128) = 0 := by
  have hlt := gapV_lt hS hN hG (by omega : j ≤ gapLen w st)
  have hocc := gapV_occ_free hS hN hG hj1 hj2
  have halwR := allowedR_of_B _ (gapV_allowedB hS hN hG hj1 hj2)
  have hro : (s.occ.val[gapV w st j]!).val = 0 := by
    by_contra hne
    have := (hrel.occR _ hlt).mp hne
    rw [hocc] at this
    exact Bool.false_ne_true this
  have hra : (s.allowed.val[gapV w st j]!).val ≠ 0 := (hrel.alw _ hlt).mpr halwR
  by_contra hc
  rcases (hrel.cinfR _ hlt).mp hc with h1 | h2
  · exact h1 hro
  · exact hra h2

/-- L42 `legD` lower bound between any two interior gap-walk vertices. -/
theorem gap_legD_le {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < gapLen w st) :
    legD (gapV w st a) (fmask occ st.tlE (gapV w st a))
         (gapV w st b) (fmask occ st.tlE (gapV w st b)) ≤ b - a :=
  legD_le (fun _ _ h2 => box_gapV hS hN hG (by omega))
    (fun _ _ h2 => gapV_adj hS hN hG (by omega)) hab
    (fun _ h1 h2 => gapV_freeC hS hN hG (by omega) (by omega))

/-- One-sided leg bound `WalkLeg.legHalf_le` along the gap walk (covers both `a = 0` with `pen = 0`
and interior `a ≥ 1` with `pen ≤ 2`). -/
theorem gap_legHalf_le {a b : Nat} (hab : a < b) (hb : b < gapLen w st)
    (pen : Nat) (hpen : pen ≤ 2) (hp : pen ≠ 0 → 1 ≤ a) :
    mdist (gapV w st a) (gapV w st b) +
      (if (fmask occ st.tlE (gapV w st b) &&& tw (gapV w st b) (gapV w st a) != 0) = true
       then 0 else pen) ≤ b - a :=
  U2rs.WalkLeg.legHalf_le (c := gapV w st)
    (fun _ _ h2 => box_gapV hS hN hG (by omega))
    (fun _ _ h2 => gapV_adj hS hN hG (by omega))
    hab
    (fun _ h1 h2 => gapV_freeC hS hN hG (by omega) (by omega))
    pen hpen (fun hne => gapV_freeC hS hN hG (by have := hp hne; omega) (by omega))

end GapWalk

/-! ### Lifting L42's `fmask` (`allowedB`) to Rust's wider `w_f` (`allowedR`) -/

theorem rust_free_of_freeC {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat}
    (hrel : Rel s occ st N) {p : Nat} (hfr : freeC occ st.tlE p = true) :
    p < 131072 ∧ p ≠ st.tlE ∧ ((s.cinf.val[p]!).val &&& 128) = 0 := by
  unfold freeC at hfr
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hfr
  rcases hfr with ⟨⟨hne, hocc⟩, halw⟩
  have hocc' : occ.getD p false = false := hocc
  have hlt : p < 131072 := by
    have := box_lt (allowed_box halw)
    omega
  have halwB : L42.allowedB p = true := by
    rw [← Geometry.allowed_eq p hlt]; exact halw
  have halwR := allowedR_of_B p halwB
  have hro : (s.occ.val[p]!).val = 0 := by
    by_contra ho
    have := (hrel.occR p hlt).mp ho
    rw [hocc'] at this
    exact Bool.false_ne_true this
  have hra : (s.allowed.val[p]!).val ≠ 0 := (hrel.alw p hlt).mpr halwR
  have hcinf : ((s.cinf.val[p]!).val &&& 128) = 0 := by
    by_contra hc
    rcases (hrel.cinfR p hlt).mp hc with h1 | h2
    · exact h1 hro
    · exact hra h2
  exact ⟨hlt, hne, hcinf⟩

theorem freeC_of_fmask_bit {occ : Array Bool} {b c k : Nat}
    (h : (fmask occ b c).testBit k = true) :
    k < 6 ∧ freeC occ b (mv c k) = true := by
  unfold fmask at h
  simp only [Nat.testBit_or, testBit_ite, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  by_cases hk : k < 6
  · refine ⟨hk, ?_⟩
    rcases six_cases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp +decide at h <;> exact h
  · exfalso
    have hpow : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    repeat (rcases h with h | h)
    all_goals
      have h2 := h.2
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide) hpow)] at h2
      exact Bool.false_ne_true h2

theorem rust_fmask_superset {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat}
    (hrel : Rel s occ st N) {u wf : Nat}
    (hwf : ∀ k < 6, ((s.cinf.val[mv u k]!).val &&& 128) = 0 → mv u k ≠ st.tlE →
      wf.testBit k = true) :
    ∀ k, (fmask occ st.tlE u).testBit k = true → wf.testBit k = true := by
  intro k hk
  obtain ⟨hk6, hfr⟩ := freeC_of_fmask_bit hk
  obtain ⟨_, hne, hcinf⟩ := rust_free_of_freeC hrel hfr
  exact hwf k hk6 hcinf hne

theorem and_ne_mono {f1 f2 t : Nat} (hsub : ∀ k, f1.testBit k = true → f2.testBit k = true)
    (h : (f1 &&& t != 0) = true) : (f2 &&& t != 0) = true := by
  have hne : f1 &&& t ≠ 0 := by simpa using h
  have hex : ∃ k, (f1 &&& t).testBit k = true := by
    refine Classical.byContradiction fun hno => hne ?_
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.zero_testBit]
    cases hb : (f1 &&& t).testBit k
    · rfl
    · exact absurd ⟨k, hb⟩ hno
  obtain ⟨k, hk⟩ := hex
  rw [Nat.testBit_and, Bool.and_eq_true] at hk
  exact and_ne_of_bits (hsub k hk.1) hk.2

theorem legD_mono_fmask {u v f1 f1' f2 f2' : Nat}
    (h1 : ∀ k, f1.testBit k = true → f1'.testBit k = true)
    (h2 : ∀ k, f2.testBit k = true → f2'.testBit k = true) :
    legD u f1' v f2' ≤ legD u f1 v f2 := by
  unfold legD
  by_cases he : (u == v) = true
  · rw [if_pos he, if_pos he]
  rw [if_neg he, if_neg he]
  by_cases hok : (f1 &&& tw u v != 0 && f2 &&& tw v u != 0) = true
  · rw [if_pos hok]
    have hok' : (f1' &&& tw u v != 0 && f2' &&& tw v u != 0) = true := by
      rw [Bool.and_eq_true] at hok ⊢
      exact ⟨and_ne_mono h1 hok.1, and_ne_mono h2 hok.2⟩
    rw [if_pos hok']
  · rw [if_neg hok]
    split <;> omega

/-- Rust `D` table entry (`legD` with Rust's `w_f` masks) is a lower bound on `b - a`. -/
theorem gap_rust_legD_le {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
    {occ : Array Bool} {st : L42.St} (hG : Good w occ st)
    {s : Srch} {N : Nat} (hrel : Rel s occ st N)
    {a b wfa wfb : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < gapLen w st)
    (hwfa : ∀ k < 6, ((s.cinf.val[mv (gapV w st a) k]!).val &&& 128) = 0 →
      mv (gapV w st a) k ≠ st.tlE → wfa.testBit k = true)
    (hwfb : ∀ k < 6, ((s.cinf.val[mv (gapV w st b) k]!).val &&& 128) = 0 →
      mv (gapV w st b) k ≠ st.tlE → wfb.testBit k = true) :
    legD (gapV w st a) wfa (gapV w st b) wfb ≤ b - a :=
  le_trans
    (legD_mono_fmask (rust_fmask_superset hrel hwfa) (rust_fmask_superset hrel hwfb))
    (gap_legD_le hS hN hG ha hab hb)

/-- Rust `w_hv` one-sided leg bound with Rust's `w_f` mask at the target site `gapV w st b`. -/
theorem gap_rust_legHalf_le {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
    {occ : Array Bool} {st : L42.St} (hG : Good w occ st)
    {s : Srch} {N : Nat} (hrel : Rel s occ st N)
    {a b wfb : Nat} (hab : a < b) (hb : b < gapLen w st)
    (pen : Nat) (hpen : pen ≤ 2) (hp : pen ≠ 0 → 1 ≤ a)
    (hwfb : ∀ k < 6, ((s.cinf.val[mv (gapV w st b) k]!).val &&& 128) = 0 →
      mv (gapV w st b) k ≠ st.tlE → wfb.testBit k = true) :
    mdist (gapV w st a) (gapV w st b) +
      (if (wfb &&& tw (gapV w st b) (gapV w st a) != 0) = true then 0 else pen) ≤ b - a := by
  have hbase := gap_legHalf_le hS hN hG hab hb pen hpen hp
  by_cases hok : (fmask occ st.tlE (gapV w st b) &&& tw (gapV w st b) (gapV w st a) != 0) = true
  · have hok' := and_ne_mono (rust_fmask_superset hrel hwfb) hok
    rw [if_pos hok']
    rw [if_pos hok] at hbase
    exact hbase
  · rw [if_neg hok] at hbase
    split <;> omega

/-! ## 3. Letter rules across both joins and tail `blocked` test -/

theorem td0_eq_fwdL0 {st : L42.St} (hlen : st.td.length = st.T) (hT : 1 ≤ st.T) :
    st.td[0]! = st.fwdL.headD 7 := by
  unfold L42.St.fwdL
  cases htd : st.td with
  | nil => rw [htd] at hlen; simp at hlen; omega
  | cons a rest => simp

theorem td1_eq_fwdL1 {st : L42.St} (hlen : st.td.length = st.T) (hT : 2 ≤ st.T) :
    st.td[1]! = st.fwdL.getD 1 7 := by
  unfold L42.St.fwdL
  rcases htd : st.td with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rw [htd] at hlen; simp at hlen; omega
  · rw [htd] at hlen; simp at hlen; omega
  · simp [List.getD_eq_getElem?_getD]

theorem hd0_eq_backL0 {st : L42.St} (hlen : st.hd.length = st.H) (hH : 1 ≤ st.H) :
    st.hd[0]! = st.backL.headD 7 := by
  unfold L42.St.backL
  cases hhd : st.hd with
  | nil => rw [hhd] at hlen; simp at hlen; omega
  | cons a rest => simp

theorem hd1_eq_backL1 {st : L42.St} (hlen : st.hd.length = st.H) (hH : 2 ≤ st.H) :
    st.hd[1]! = st.backL.getD 1 7 := by
  unfold L42.St.backL
  rcases hhd : st.hd with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rw [hhd] at hlen; simp at hlen; omega
  · rw [hhd] at hlen; simp at hlen; omega
  · simp [List.getD_eq_getElem?_getD]

section Letters
variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
  {occ : Array Bool} {st : L42.St} (hG : Good w occ st)
  {s : Srch} {N : Nat} (hrel : Rel s occ st N)
include hS hN hG hrel

theorem rustT0_eq (hT : 1 ≤ st.T) :
    rustT0 s = (dir w (w.length - st.T) : Int) := by
  have hgap := hG.gap
  have hT_eq := hrel.hT
  have hHT := hrel.hHT
  unfold rustT0
  rw [if_pos (by omega)]
  have hidx : (60 - s.nt.val).toNat = 60 - st.T := by omega
  rw [hidx, hrel.td st.T hT (le_refl _), Nat.sub_self, td0_eq_fwdL0 hrel.td_len hT,
    fwdL_eq hG, headD_eq, gm, if_pos (by omega), Option.getD_some,
    Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

theorem rustT0_neg (hT : st.T = 0) : rustT0 s = -1 := by
  have hT_eq := hrel.hT
  unfold rustT0
  rw [if_neg (by omega)]

theorem rustT1_eq (hT : 2 ≤ st.T) :
    rustT1 s = (dir w (w.length - st.T + 1) : Int) := by
  have hgap := hG.gap
  have hT_eq := hrel.hT
  have hHT := hrel.hHT
  unfold rustT1
  rw [if_pos (by omega)]
  have hidx : (60 - s.nt.val + 1).toNat = 60 - (st.T - 1) := by omega
  rw [hidx, hrel.td (st.T - 1) (by omega) (by omega), show st.T - (st.T - 1) = 1 by omega,
    td1_eq_fwdL1 hrel.td_len hT, fwdL_eq hG, getD_eq, gm, if_pos (by omega), Option.getD_some,
    Nat.mod_eq_of_lt (by omega)]

theorem rustT1_neg (hT : st.T < 2) : rustT1 s = -1 := by
  have hT_eq := hrel.hT
  unfold rustT1
  rw [if_neg (by omega)]

theorem rustH1_eq (hH : 1 ≤ st.H) :
    rustH1 s = (dir w (st.H - 1) : Int) := by
  have hgap := hG.gap
  have hH_eq := hrel.hH
  unfold rustH1
  rw [if_pos (by omega)]
  have hidx : (60 + s.nh.val - 1).toNat = 60 + (st.H - 1) := by omega
  rw [hidx, hrel.hd (st.H - 1) (by omega), show st.H - 1 - (st.H - 1) = 0 by omega,
    hd0_eq_backL0 hrel.hd_len hH, backL_eq hG, headD_eq, gm, if_pos (by omega), Option.getD_some,
    show st.H + w.length - 1 - 0 = (st.H - 1) + w.length by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem rustH1_none (hH : st.H = 0) : rustH1 s = 7 := by
  have hH_eq := hrel.hH
  unfold rustH1
  rw [if_neg (by omega)]

theorem rustH2_eq (hH : 2 ≤ st.H) :
    rustH2 s = (dir w (st.H - 2) : Int) := by
  have hgap := hG.gap
  have hH_eq := hrel.hH
  unfold rustH2
  rw [if_pos (by omega)]
  have hidx : (60 + s.nh.val - 2).toNat = 60 + (st.H - 2) := by omega
  rw [hidx, hrel.hd (st.H - 2) (by omega), show st.H - 1 - (st.H - 2) = 1 by omega,
    hd1_eq_backL1 hrel.hd_len hH, backL_eq hG, getD_eq, gm, if_pos (by omega), Option.getD_some,
    show st.H + w.length - 1 - 1 = (st.H - 2) + w.length by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem rustH2_none (hH : st.H < 2) : rustH2 s = 7 := by
  have hH_eq := hrel.hH
  unfold rustH2
  rw [if_neg (by omega)]

/-- Head-join U-turn rule in Rust: `gapK w st 0 ≠ rustH1 s ^ 1`. -/
theorem gap_head_l1_ok :
    (gapK w st 0 : Int) ≠ ((((rustH1 s).toNat ^^^ 1) : Nat) : Int) := by
  have hgap := hG.gap
  by_cases hH : 1 ≤ st.H
  · rw [rustH1_eq hS hN hG hrel hH]
    have hlt := dir_lt hS.1.2.1 (st.H - 1)
    have hno := noU1 hS hN (j := st.H - 1) (by omega)
    rw [show st.H - 1 + 1 = st.H by omega, Nat.mod_eq_of_lt (by omega), rev_eq_xor hlt] at hno
    unfold gapK
    rw [Nat.add_zero]
    intro heq
    simp only [Int.toNat_natCast, Int.ofNat_inj] at heq
    exact hno heq
  · rw [rustH1_none hS hN hG hrel (by omega)]
    have hk := gapK_lt hS hN hG 0
    have h7 : ((((7 : Int).toNat ^^^ 1) : Nat) : Int) = 6 := by decide
    rw [h7]
    omega

/-- Head-join width-1 U rule at step 0 in Rust: `gapK w st 0 ≠ rustH2 s ^ 1`. -/
theorem gap_head_l2_ok :
    (gapK w st 0 : Int) ≠ ((((rustH2 s).toNat ^^^ 1) : Nat) : Int) := by
  have hgap := hG.gap
  by_cases hH : 2 ≤ st.H
  · rw [rustH2_eq hS hN hG hrel hH]
    have hlt := dir_lt hS.1.2.1 (st.H - 2)
    have hno := noU2 hS hN (i := st.H - 2) (by omega)
    rw [show st.H - 2 + 2 = st.H by omega, Nat.mod_eq_of_lt (by omega), rev_eq_xor hlt] at hno
    unfold gapK
    rw [Nat.add_zero]
    intro heq
    simp only [Int.toNat_natCast, Int.ofNat_inj] at heq
    exact hno heq
  · rw [rustH2_none hS hN hG hrel (by omega)]
    have hk := gapK_lt hS hN hG 0
    have h7 : ((((7 : Int).toNat ^^^ 1) : Nat) : Int) = 6 := by decide
    rw [h7]
    omega

/-- Head-join width-1 U rule at step 1 in Rust (when `gapLen ≥ 2`): `gapK w st 1 ≠ rustH1 s ^ 1`. -/
theorem gap_step1_l2_ok (hR2 : 2 ≤ gapLen w st) :
    (gapK w st 1 : Int) ≠ ((((rustH1 s).toNat ^^^ 1) : Nat) : Int) := by
  have hgap := hG.gap
  unfold gapLen at hR2
  by_cases hH : 1 ≤ st.H
  · rw [rustH1_eq hS hN hG hrel hH]
    have hlt := dir_lt hS.1.2.1 (st.H - 1)
    have hno := noU2 hS hN (i := st.H - 1) (by omega)
    rw [show st.H - 1 + 2 = st.H + 1 by omega, Nat.mod_eq_of_lt (by omega), rev_eq_xor hlt] at hno
    unfold gapK
    intro heq
    simp only [Int.toNat_natCast, Int.ofNat_inj] at heq
    exact hno heq
  · rw [rustH1_none hS hN hG hrel (by omega)]
    have hk := gapK_lt hS hN hG 1
    have h7 : ((((7 : Int).toNat ^^^ 1) : Nat) : Int) = 6 := by decide
    rw [h7]
    omega

/-- Tail-join U-turn rule: if `t0 ≥ 0`, then `gapK w st (r1 - 1) ≠ t0 ^ 1`. -/
theorem gap_tail_not_rev_t0 :
    ¬ (0 ≤ rustT0 s ∧ (gapK w st (gapLen w st - 1) : Int) = ((((rustT0 s).toNat ^^^ 1) : Nat) : Int)) := by
  have hgap := hG.gap
  by_cases hT : 1 ≤ st.T
  · rw [rustT0_eq hS hN hG hrel hT]
    rintro ⟨_, heq⟩
    have hlt := dir_lt hS.1.2.1 (w.length - st.T)
    have hno := noU1 hS hN (j := w.length - st.T - 1) (by omega)
    rw [show w.length - st.T - 1 + 1 = w.length - st.T by omega, Nat.mod_eq_of_lt (by omega)] at hno
    have hsym := ne_rev_symm hno
    rw [rev_eq_xor hlt] at hsym
    unfold gapK gapLen at heq
    rw [show st.H + (w.length - st.H - st.T - 1) = w.length - st.T - 1 by omega] at heq
    simp only [Int.toNat_natCast, Int.ofNat_inj] at heq
    exact hsym heq
  · rw [rustT0_neg hS hN hG hrel (by omega)]
    rintro ⟨h0, _⟩
    omega

/-- Tail-join width-1 U rule: if `t1 ≥ 0`, then `gapK w st (r1 - 1) ≠ t1 ^ 1`. -/
theorem gap_tail_not_rev_t1 :
    ¬ (0 ≤ rustT1 s ∧ (gapK w st (gapLen w st - 1) : Int) = ((((rustT1 s).toNat ^^^ 1) : Nat) : Int)) := by
  have hgap := hG.gap
  by_cases hT : 2 ≤ st.T
  · rw [rustT1_eq hS hN hG hrel hT]
    rintro ⟨_, heq⟩
    have hlt := dir_lt hS.1.2.1 (w.length - st.T + 1)
    have hno := noU2 hS hN (i := w.length - st.T - 1) (by omega)
    rw [show w.length - st.T - 1 + 2 = w.length - st.T + 1 by omega, Nat.mod_eq_of_lt (by omega)] at hno
    have hsym := ne_rev_symm hno
    rw [rev_eq_xor hlt] at hsym
    unfold gapK gapLen at heq
    rw [show st.H + (w.length - st.H - st.T - 1) = w.length - st.T - 1 by omega] at heq
    simp only [Int.toNat_natCast, Int.ofNat_inj] at heq
    exact hsym heq
  · rw [rustT1_neg hS hN hG hrel (by omega)]
    rintro ⟨h0, _⟩
    omega

/-- Tail-join width-1 U rule for the penultimate letter (`gapK w st (r1 - 2)` when `r1 ≥ 2`,
or `rustH1 s` when `r1 = 1`): if `t0 ≥ 0`, it is not `t0 ^ 1`. -/
theorem gap_tail_prev_not_rev_t0 :
    let prev : Int :=
      if 2 ≤ gapLen w st then (gapK w st (gapLen w st - 2) : Int) else rustH1 s
    ¬ (0 ≤ rustT0 s ∧ prev = ((((rustT0 s).toNat ^^^ 1) : Nat) : Int)) := by
  intro prev
  have hgap := hG.gap
  by_cases hT : 1 ≤ st.T
  · rw [rustT0_eq hS hN hG hrel hT]
    rintro ⟨_, heq⟩
    have hlt := dir_lt hS.1.2.1 (w.length - st.T)
    dsimp only [prev] at heq
    by_cases hR2 : 2 ≤ gapLen w st
    · rw [if_pos hR2] at heq
      unfold gapLen at hR2
      have hno := noU2 hS hN (i := w.length - st.T - 2) (by omega)
      rw [show w.length - st.T - 2 + 2 = w.length - st.T by omega, Nat.mod_eq_of_lt (by omega)] at hno
      have hsym := ne_rev_symm hno
      rw [rev_eq_xor hlt] at hsym
      unfold gapK gapLen at heq
      rw [show st.H + (w.length - st.H - st.T - 2) = w.length - st.T - 2 by omega] at heq
      simp only [Int.toNat_natCast, Int.ofNat_inj] at heq
      exact hsym heq
    · rw [if_neg hR2] at heq
      unfold gapLen at hR2
      by_cases hH : 1 ≤ st.H
      · rw [rustH1_eq hS hN hG hrel hH] at heq
        have hno := noU2 hS hN (i := st.H - 1) (by omega)
        rw [show st.H - 1 + 2 = w.length - st.T by omega, Nat.mod_eq_of_lt (by omega)] at hno
        have hsym := ne_rev_symm hno
        rw [rev_eq_xor hlt] at hsym
        simp only [Int.toNat_natCast, Int.ofNat_inj] at heq
        exact hsym heq
      · rw [rustH1_none hS hN hG hrel (by omega)] at heq
        have hxor : (dir w (w.length - st.T)) ^^^ 1 < 6 := by
          rw [← rev_eq_xor hlt]; exact rev_lt hlt
        simp only [Int.toNat_natCast] at heq
        omega
  · rw [rustT0_neg hS hN hG hrel (by omega)]
    rintro ⟨h0, _⟩
    omega

/-- Rust's `blocked` test at the closing step of `w3_dfsc` (stepping by `k` from a state whose
previous letter is `l1` into `tl`, against tail letters `t0`, `t1`). -/
def tailBlocked (k : Nat) (l1 t0 t1 : Int) : Prop :=
  (0 ≤ t0 ∧ ((k : Int) = (((t0.toNat ^^^ 1) : Nat) : Int) ∨ l1 = (((t0.toNat ^^^ 1) : Nat) : Int))) ∨
  (0 ≤ t1 ∧ (k : Int) = (((t1.toNat ^^^ 1) : Nat) : Int))

/-- The closing step of the gap walk is never `blocked` in `w3_dfsc`. -/
theorem gap_tail_not_blocked :
    let prev : Int :=
      if 2 ≤ gapLen w st then (gapK w st (gapLen w st - 2) : Int) else rustH1 s
    ¬ tailBlocked (gapK w st (gapLen w st - 1)) prev (rustT0 s) (rustT1 s) := by
  intro prev hblk
  rcases hblk with ⟨ht0, hk | hp⟩ | ⟨ht1, hk⟩
  · exact gap_tail_not_rev_t0 hS hN hG hrel ⟨ht0, hk⟩
  · exact gap_tail_prev_not_rev_t0 hS hN hG hrel ⟨ht0, hp⟩
  · exact gap_tail_not_rev_t1 hS hN hG hrel ⟨ht1, hk⟩

end Letters

section GapL1L2
variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
  {occ : Array Bool} {st : L42.St} (hG : Good w occ st)
include hS hN hG

/-- Re-export L42's `L1_ok` in terms of `gapK` and `gapLen`. -/
theorem gap_L1_ok {u : Nat} (hu : u < gapLen w st) :
    gapK w st u ≠ rv (L1 w st u) :=
  L1_ok hS hN hG hu

/-- Re-export L42's `L2_ok` in terms of `gapK` and `gapLen`. -/
theorem gap_L2_ok {u : Nat} (hu : u < gapLen w st) :
    gapK w st u ≠ rv (L2 w st u) :=
  L2_ok hS hN hG hu

/-- Interior consecutive steps of the gap walk have no U-turn (`k_{u+1} ≠ k_u ^ 1`). -/
theorem gap_interior_noU1 {u : Nat} (hu : u + 1 < gapLen w st) :
    gapK w st (u + 1) ≠ gapK w st u ^^^ 1 := by
  have h := gap_L1_ok hS hN hG hu
  unfold L1 at h
  rw [if_neg (by omega), show st.H + (u + 1) - 1 = st.H + u by omega] at h
  unfold gapK at h ⊢
  rw [rv_eq_xor (dir_lt hS.1.2.1 _)] at h
  exact h

/-- Interior steps two apart have no width-1 U (`k_{u+2} ≠ k_u ^ 1`). -/
theorem gap_interior_noU2 {u : Nat} (hu : u + 2 < gapLen w st) :
    gapK w st (u + 2) ≠ gapK w st u ^^^ 1 := by
  have h := gap_L2_ok hS hN hG hu
  unfold L2 L1 at h
  rw [if_neg (by omega), if_neg (by omega), show st.H + (u + 2 - 1) - 1 = st.H + u by omega] at h
  unfold gapK at h ⊢
  rw [rv_eq_xor (dir_lt hS.1.2.1 _)] at h
  exact h

end GapL1L2

/-! ## 4. Entry-cell admissibility (`gw_entry1`, `gw_entry2`, `gw_entry2_from`, `ent_dist`) -/

section Entries
variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
  {occ : Array Bool} {st : L42.St} (hG : Good w occ st)
  {s : Srch} {N : Nat} (hrel : Rel s occ st N)
include hS hN hG

/-- Re-export L42's `ent_last` for `gapV w st (r1 - 1)`. -/
theorem gap_ent_last :
    (⟨ux (gapV w st (gapLen w st - 1)), uy (gapV w st (gapLen w st - 1)),
      uz (gapV w st (gapLen w st - 1))⟩ : C3) ∈ gEnt occ st := by
  have hgap := hG.gap
  have h := ent_last hS hN hG (gapLen w st)
  unfold gapV gapLen
  rw [show st.H + (w.length - st.H - st.T - 1) = w.length - st.T - 1 by omega]
  exact h

/-- Re-export L42's `ent2_last` for `gapV w st (r1 - 2)` when `3 ≤ gapLen w st`. -/
theorem gap_ent2_last (hR3 : 3 ≤ gapLen w st) :
    (⟨ux (gapV w st (gapLen w st - 2)), uy (gapV w st (gapLen w st - 2)),
      uz (gapV w st (gapLen w st - 2))⟩ : C3) ∈ (gE2 occ st).toList := by
  have hgap := hG.gap
  unfold gapLen at hR3
  have h := ent2_last hS hN hG (by omega : st.H + 2 < w.length - st.T)
  unfold gapV gapLen
  rw [show st.H + (w.length - st.H - st.T - 2) = w.length - st.T - 2 by omega]
  exact h

include hrel in
/-- Admissibility fact (2): `q_{r1 - 1}` is a valid entry cell accepted by Rust's `gw_entry1`:
its closing letter `kq` satisfies `kq < 6` and `kq ≠ t1 ^ 1`, `q_{r1 - 1} = tl - DELTA[kq]`,
and `q_{r1 - 1}` is either `hd` (when `r1 = 1`) or unblocked (`cinf & 0x80 = 0`). -/
theorem gap_entry1_ok :
    let r1 := gapLen w st
    let kq := gapK w st (r1 - 1)
    let c := gapV w st (r1 - 1)
    kq < 6 ∧
    ¬ (0 ≤ rustT1 s ∧ (kq : Int) = ((((rustT1 s).toNat ^^^ 1) : Nat) : Int)) ∧
    (c : Int) = (st.tlE : Int) - stepDelta kq ∧
    (c = st.hdE ∨ ((s.cinf.val[c]!).val &&& 128) = 0) := by
  have hR1 := gapLen_pos hS hN hG
  refine ⟨gapK_lt hS hN hG _, gap_tail_not_rev_t1 hS hN hG hrel, ?_, ?_⟩
  · have hb := gapV_back_eq hS hN hG (j := gapLen w st - 1) (by omega)
    rw [show gapLen w st - 1 + 1 = gapLen w st by omega, gapV_end hS hN hG] at hb
    exact hb
  · by_cases h1 : gapLen w st = 1
    · left
      rw [h1]
      exact gapV_zero hS hN hG
    · right
      exact gapV_cinf_free hS hN hG hrel (by omega) (by omega)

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

end U2rs.WalkGap
