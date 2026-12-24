import U2rs.Proofs.Rel
import U2rs.Proofs.WalkLeg
import L42.SP.GW.Gap
import L42.SP.Aot
import U2rs.Proofs.WalkGap.Part1

/-! Part 2 of 3 of `U2rs.Proofs.WalkGap` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
namespace U2rs
namespace WalkGap
open Aeneas L42 L42.SP Lean42.Spec

private local instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Std.Array.repeat 3#usize 0#i32, Std.Array.repeat 3#usize 0#u64, Std.Array.repeat 56#usize 0#i32⟩⟩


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

end Entries
end WalkGap
end U2rs
