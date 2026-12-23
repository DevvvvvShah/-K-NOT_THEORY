import U2rs.Proofs.Aot
import U2rs.Proofs.Face.Base
import L42.SP.Aotp
/-! # Travel bounds of rcFast: the node of a word, and the three-axis length test

`TNode s w H T` relates the fields of a Rust state that the travel tests read to the node of the word `w`
with `H` head and `T` tail letters.  `sorted_accepts`: any three even lower bounds that are at most the axis
counts of `w` pass the sorted test `x + y + z <= n`. -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP U2rs.Aot

namespace U2rs.Travel

/-- the state `s` is at the node `(H, T)` of the word `w` (the fields the travel tests read) -/
structure TNode (s : Srch) (w : List Nat) (H T : Nat) : Prop where
  surv : Survive w
  len50 : w.length ≤ 50
  gap : H + T < w.length
  hn : s.c.n.val = w.length
  hhd : s.hd.val = (Pv w H : Int)
  htl : s.tl.val = (Pv w (w.length - T) : Int)
  hcnt : ∀ q < 3, (s.cnt.val[q]!).val = (countAxis q (placed w H T) : Int)

/-- letters of axis `q` in the gap -/
abbrev gq (w : List Nat) (H T q : Nat) : Int := (countAxis q (gapL w H T) : Int)

section
variable {s : Srch} {w : List Nat} {H T : Nat} (hN : TNode s w H T)
include hN

theorem TNode.len52 : w.length ≤ 52 := by have := hN.len50; omega

theorem TNode.inB {m : Nat} (hm : m ≤ w.length) : InB (vtx w m) := vtx_inB hN.surv hN.len52 hm

theorem TNode.Pv_lt {m : Nat} (hm : m ≤ w.length) : Pv w m < 131072 := U2rs.Face.pk_lt (hN.inB hm)

theorem TNode.axCoord_Pv {m q : Nat} (hm : m ≤ w.length) (hq : q < 3) :
    axCoord q (Pv w m) = crd q (vtx w m) := by
  have h := hN.inB hm
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl <;>
    simp [axCoord, Pv, crd, cx_pk h, cy_pk h, cz_pk h]

theorem TNode.hd0 : 0 ≤ s.hd.val ∧ s.hd.val < 131072 := by
  have := hN.Pv_lt (m := H) (by have := hN.gap; omega)
  rw [hN.hhd]; omega

theorem TNode.tl0 : 0 ≤ s.tl.val ∧ s.tl.val < 131072 := by
  have := hN.Pv_lt (m := w.length - T) (by omega)
  rw [hN.htl]; omega

theorem TNode.hd_nat : s.hd.val.toNat = Pv w H := by rw [hN.hhd]; simp

theorem TNode.tl_nat : s.tl.val.toNat = Pv w (w.length - T) := by rw [hN.htl]; simp

/-- the total variation of the level along the gap is the number of gap letters of the axis -/
theorem TNode.tv_gap {q : Nat} (hq : q < 3) : tv (Gw w q) H (w.length - T - H) = gq w H T q := by
  have := hN.gap
  rw [tv_congr H (w.length - T - H) (fun t _ h2 => Gw_eq hN.surv.1 (by omega)),
    tv_count hN.surv.1.2.1 (isCoord_crd hq) H (w.length - T - H) (by omega)]
  rfl

/-- **The travel of the box `[l, h]`** around the two ends of the gap, with `l` and `h` levels of the walk of
the gap, is at most the letters of that axis in the gap. -/
theorem TNode.trav_le_gap {q : Nat} (hq : q < 3) {l h : Int}
    (hl : ∃ t, H ≤ t ∧ t ≤ w.length - T ∧ crd q (vtx w t) = l)
    (hh : ∃ t, H ≤ t ∧ t ≤ w.length - T ∧ crd q (vtx w t) = h)
    (h1 : l ≤ crd q (vtx w H)) (h2 : crd q (vtx w H) ≤ h)
    (h3 : l ≤ crd q (vtx w (w.length - T))) (h4 : crd q (vtx w (w.length - T)) ≤ h) :
    L42.trav (crd q (vtx w H)) (crd q (vtx w (w.length - T))) l h ≤ gq w H T q := by
  have hgap := hN.gap
  obtain ⟨tl, a1, a2, rfl⟩ := hl
  obtain ⟨th, b1, b2, rfl⟩ := hh
  have hH : H ≤ w.length := by omega
  have hM : w.length - T ≤ w.length := by omega
  have hs : SitesIn (Pv w) H (w.length - T) [[Pv w tl], [Pv w th]] := by
    intro ob hob
    rcases List.mem_cons.1 hob with rfl | hob
    · exact ⟨Pv w tl, List.mem_singleton_self _, tl, a1, a2, rfl⟩
    · rw [List.mem_singleton] at hob
      subst hob
      exact ⟨Pv w th, List.mem_singleton_self _, th, b1, b2, rfl⟩
  have le := axNeed_le (co := axCoord q) (P := Pv w) (g := fun t => crd q (vtx w t))
    (a := H) (b := w.length - T) (by omega)
    (fun m _ hm => hN.axCoord_Pv (by omega) hq) _ hs
  rw [tv_count hN.surv.1.2.1 (isCoord_crd hq) H (w.length - T - H) (by omega), axNeed_eq] at le
  have base := base_le_multiNeed (axCoord q) (axCoord q (Pv w H)) (axCoord q (Pv w (w.length - T)))
    (L42.sglRange (axCoord q) [[Pv w tl], [Pv w th]]
      (min (axCoord q (Pv w H)) (axCoord q (Pv w (w.length - T))))
      (max (axCoord q (Pv w H)) (axCoord q (Pv w (w.length - T))))).1
    (L42.sglRange (axCoord q) [[Pv w tl], [Pv w th]]
      (min (axCoord q (Pv w H)) (axCoord q (Pv w (w.length - T))))
      (max (axCoord q (Pv w H)) (axCoord q (Pv w (w.length - T))))).2 [[Pv w tl], [Pv w th]]
  have cov := sglRange_cover (axCoord q) [[Pv w tl], [Pv w th]]
    (min (axCoord q (Pv w H)) (axCoord q (Pv w (w.length - T))))
    (max (axCoord q (Pv w H)) (axCoord q (Pv w (w.length - T))))
  have c1 := (cov.2.2 (Pv w tl) (by simp)).1
  have c2 := (cov.2.2 (Pv w th) (by simp)).2
  rw [hN.axCoord_Pv (by omega : tl ≤ w.length) hq] at c1
  rw [hN.axCoord_Pv (by omega : th ≤ w.length) hq] at c2
  have mono := trav_mono (axCoord q (Pv w H)) (axCoord q (Pv w (w.length - T))) _ _ _ _ c1 c2
  have := le_trans mono (le_trans base le)
  rwa [hN.axCoord_Pv hH hq, hN.axCoord_Pv hM hq] at this

end

theorem addU (x y : Std.Usize) (h : x.val + y.val ≤ 100000) : x + y ⦃ z => z.val = x.val + y.val ⦄ :=
  Std.Usize.add_spec (x := x) (y := y) (by scalar_tac)

theorem add32 (x y : Std.I32) (h : -100000 ≤ x.val + y.val ∧ x.val + y.val ≤ 100000) :
    x + y ⦃ z => z.val = x.val + y.val ⦄ :=
  IScalar.add_spec (x := x) (y := y) (by scalar_tac) (by scalar_tac)

/-! ## The sorted test -/

/-- three even lower bounds that are at most the axis counts of `w` pass the test -/
theorem sorted_accepts {w : List Nat} (hS : Survive w) {L0 L1 L2 : Int}
    (h0 : L0 ≤ countAxis 0 w) (h1 : L1 ≤ countAxis 1 w) (h2 : L2 ≤ countAxis 2 w) :
    accTest (w.length : Int) L0 L1 L2 := by
  have hsum := countAxis_sum w hS.1.2.1
  have hord := hS.2.2.2.1
  unfold accTest
  omega

/-- the rounded bound `evenUp (placed + t)` with `t` at most the gap letters is at most the axis count -/
theorem even_axis {w : List Nat} (hS : Survive w) {H T q : Nat} (hg : H + T < w.length) (hq : q < 3) {t : Int}
    (ht : t ≤ gq w H T q) :
    L42.evenUp ((countAxis q (placed w H T) : Int) + t) ≤ countAxis q w := by
  have s := countAxis_split w (Nat.le_of_lt hg) q
  have e := count_even hS.1 (isCoord_crd hq)
  unfold gq at ht
  exact evenUp_le (by omega) (by omega)

end U2rs.Travel
