import U2rs.Proofs.Rel
import U2rs.Proofs.WalkLeg
import L42.SP.GW.Gap
import L42.SP.Aot

/-! Part 1 of 3 of `U2rs.Proofs.WalkGap` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
namespace U2rs
namespace WalkGap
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

end WalkGap
end U2rs
