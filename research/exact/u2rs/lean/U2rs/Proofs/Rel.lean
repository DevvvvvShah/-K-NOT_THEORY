import U2rs.Proofs.Geometry
import U2rs.Proofs.Basic
import L42.Search
/-! # The abstraction relation `Rel` and the invariant `Inv`

`Inv s` is a property of the Rust state `s : Search` alone: array lengths, ranges of the counters, positions
inside the table.  It says nothing about the epoch counters of the walk: a bound on them is not kept by a step
(a long enough run passes any bound), so an invariant with such a bound cannot be preserved.

`Rel s occ st` says that the Rust state `s` is a faithful picture of the L42 state `st` and the L42 occupancy
array `occ`.  L42 lists are newest first.  The Rust arrays `pb` (positions) and `lb` (letters) are indexed
from the origin of the word, at offset `OFS = 60`: head index `k` (`0 <= k <= H`) is at `60 + k`; tail index
`k` (`0 <= k <= T`, counted back from the origin) is at `60 - k`.
-/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs

abbrev Srch := u2rs.search.Search

/-- `Inv s`: what must hold of every Rust state that the search visits (no L42 object is mentioned). -/
structure Inv (s : Srch) : Prop where
  /-- the tables `occ`, `cinf`, `allowed` have `NS = 131072` entries -/
  occ_len : s.occ.val.length = 131072
  cinf_len : s.cinf.val.length = 131072
  allowed_len : s.allowed.val.length = 131072
  /-- `N <= 50` (and `N >= 2`), so no `i32` overflows: all coordinates are in `[-50, 50]` -/
  n_rng : 2 ≤ s.c.n.val ∧ s.c.n.val ≤ 50
  /-- head and tail letter counts -/
  nh_rng : 0 ≤ s.nh.val
  nt_rng : 0 ≤ s.nt.val
  nht_rng : s.nh.val + s.nt.val ≤ s.c.n.val
  /-- the per-axis letter counts -/
  cnt_rng : ∀ j (h : j < s.cnt.val.length), 0 ≤ (s.cnt.val[j]).val ∧ (s.cnt.val[j]).val ≤ 1000
  /-- every placed position is a valid table index, and is the origin or an allowed cell of the Rust table -/
  pos_ok : ∀ k : Int, -s.nt.val ≤ k → k ≤ s.nh.val →
    0 ≤ (s.pb.val[(60 + k).toNat]!).val ∧ (s.pb.val[(60 + k).toNat]!).val < 131072 ∧
    ((s.pb.val[(60 + k).toNat]!).val = 14368 ∨ (s.allowed.val[(s.pb.val[(60 + k).toNat]!).val.toNat]!).val ≠ 0)
  /-- each placed position is within `|k|` steps of the origin, coordinate by coordinate (`k` = its index) -/
  pos_dist : ∀ k : Int, -s.nt.val ≤ k → k ≤ s.nh.val →
    |L42.cx (s.pb.val[(60 + k).toNat]!).val.toNat| ≤ |k| ∧
    |L42.cy (s.pb.val[(60 + k).toNat]!).val.toNat| ≤ |k| ∧
    |L42.cz (s.pb.val[(60 + k).toNat]!).val.toNat| ≤ |k|
  /-- the obligation table stays inside its array (nothing is said of the rows of `npend` below the node: the
  search does not restore them) -/
  nobs_rng : s.nobs.val ≤ 224

/-- The cell table of the Rust search: `lexgt` and the box `|x|, |y| <= 27`, `z <= 26` (L42 has 25 for all three). -/
def allowedR (p : Nat) : Bool :=
  decide (p < L42.NS) &&
  (decide (L42.cz p > 0) || (decide (L42.cz p = 0) && (decide (L42.cy p > 0) || (decide (L42.cy p = 0) && decide (L42.cx p > 0))))) &&
  decide ((L42.cx p).natAbs ≤ 27) && decide ((L42.cy p).natAbs ≤ 27) && decide (L42.cz p ≤ 26)

/-- `allowedR` is wider than `allowedB`, and equal to it on points whose x, y and z are within 25. -/
theorem allowedB_of_R (p : Nat) (h : allowedR p = true) (hx : (L42.cx p).natAbs ≤ 25) (hy : (L42.cy p).natAbs ≤ 25)
    (hz : L42.cz p ≤ 25) :
    L42.allowedB p = true := by
  unfold allowedR at h; unfold L42.allowedB
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h ⊢
  omega

theorem allowedR_of_B (p : Nat) (h : L42.allowedB p = true) : allowedR p = true := by
  unfold allowedR; unfold L42.allowedB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h ⊢
  omega

/-- Letter `a` of an L42 list, as an integer (default 7 outside the list, as `getD _ 7` in L42). -/
def lgb (l : List Nat) (i : Nat) : Int := (l[i]! : Nat)

/-- `Rel s occ st`: the Rust state `s` shows the L42 state `st` and occupancy `occ`.  `N` is the length. -/
structure Rel (s : Srch) (occ : Array Bool) (st : L42.St) (N : Nat) : Prop where
  hN : s.c.n.val = N
  hH : s.nh.val = st.H
  hT : s.nt.val = st.T
  /-- the word has at most 50 letters -/
  hHT : st.H + st.T ≤ 50
  /-- shapes of the L42 lists -/
  hp_len : st.hp.length = st.H + 1
  tp_len : st.tp.length = st.T + 1
  hd_len : st.hd.length = st.H
  td_len : st.td.length = st.T
  /-- the letters are letters -/
  hd_small : ∀ x ∈ st.hd, x < 6
  td_small : ∀ x ∈ st.td, x < 6
  /-- head positions: `pb[60 + k] = v_k` (`hp = v_H, ..., v_0`) -/
  hp : ∀ k, k ≤ st.H → (s.pb.val[60 + k]!).val = (st.hp[st.H - k]! : Nat)
  /-- tail positions: `pb[60 - k] = v_{n-k}` (`tp = v_{n-T}, ..., v_n`) -/
  tp : ∀ k, k ≤ st.T → (s.pb.val[60 - k]!).val = (st.tp[st.T - k]! : Nat)
  /-- head letters: `lb[60 + k] = w_k` (`hd = w_{H-1}, ..., w_0`) -/
  hd : ∀ k, k < st.H → (s.lb.val[60 + k]!).val = (st.hd[st.H - 1 - k]! : Nat)
  /-- tail letters: `lb[60 - k] = w_{n-k}` (`td = w_{n-T}, ..., w_{n-1}`) -/
  td : ∀ k, 1 ≤ k → k ≤ st.T → (s.lb.val[60 - k]!).val = (st.td[st.T - k]! : Nat)
  /-- the letter counts per axis -/
  cx : (s.cnt.val[0]!).val = (st.c.x : Int)
  cy : (s.cnt.val[1]!).val = (st.c.y : Int)
  cz : (s.cnt.val[2]!).val = (st.c.z : Int)
  /-- occupancy -/
  occR : ∀ p, p < 131072 → ((s.occ.val[p]!).val ≠ 0 ↔ occ.getD p false = true)
  /-- the table of allowed points of Rust (the box is wider than in L42: see `allowedB_of_R`) -/
  alw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true)
  /-- bit 7 of `cinf` is the flag "blocked": occupied or not allowed -/
  cinfR : ∀ p, p < 131072 → (((s.cinf.val[p]!).val &&& 128) ≠ 0 ↔ ((s.occ.val[p]!).val ≠ 0 ∨ (s.allowed.val[p]!).val = 0))

end U2rs
