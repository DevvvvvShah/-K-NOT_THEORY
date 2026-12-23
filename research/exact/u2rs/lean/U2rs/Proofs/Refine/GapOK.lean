import U2rs.Proofs.Travel.Ax1d
import U2rs.Proofs.Pend

/-! # `PreOK` and `MultiOK` (the hypotheses of the Travel lemmas) from the pending relation -/

open Aeneas Aeneas.Std Result
open Lean42.Spec L42 L42.SP U2rs.Aot

namespace U2rs.Refine
open U2rs U2rs.Travel

local instance instInhabitedObGap : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Std.Array.repeat 3#usize 0#i32, Std.Array.repeat 3#usize 0#u64, Std.Array.repeat 56#usize 0#i32⟩⟩

/-- If every obligation of `P` has a site on the closed gap, the Rust list `pend[li][0 .. np)` that points into `P`
satisfies what `pre1_ok` and `aot_ok` read of it. -/
theorem gapOK {s : Srch} {w : List Nat} {H T : Nat} {li np : Std.Usize} {P : List (List Nat)}
    (hN : TNode s w H T) (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hR : PendRel s.obs s.pend li.val np.val P)
    (hG : ∀ ob ∈ P, ∃ x ∈ ob, ∃ p, H ≤ p ∧ p ≤ w.length - T ∧ x = Pv w p)
    (hray : s.rayidx.val = -1) : PreOK s w H T li np ∧ MultiOK s w H T li np := by
  have ent : ∀ k, ((s.pend.val[li.val]!).val[k]!).val = pent s.pend li.val k := fun _ => rfl
  -- a site of each obligation that is a vertex of the closed gap
  have site : ∀ k < np.val, ∃ h : (pent s.pend li.val k).toNat < s.obs.val.length,
      s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]! = s.obs.val[(pent s.pend li.val k).toNat]'h ∧
      ObWF (s.obs.val[(pent s.pend li.val k).toNat]'h) ∧
      ∃ u p, u < (s.obs.val[(pent s.pend li.val k).toNat]'h).cnt.val ∧ H ≤ p ∧ p ≤ w.length - T ∧
        ((s.obs.val[(pent s.pend li.val k).toNat]'h).site.val[u]!).val = (Pv w p : Int) := by
    intro k hk
    obtain ⟨h0, hl, hwf, ob, hob, hs⟩ := hR k hk
    obtain ⟨x, hx, p, hp1, hp2, hxp⟩ := hG ob hob
    obtain ⟨u, hu, e⟩ := hs x hx
    refine ⟨hl, ?_, hwf, u, p, hu, hp1, hp2, by rw [e, hxp]⟩
    rw [List.getElem!_eq_getElem?_getD, ent, List.getElem?_eq_getElem hl]; rfl
  -- the coordinates of that site
  have coords : ∀ p ≤ w.length, ∀ q < 3, ∀ c : Int, c = (Pv w p : Int) →
      axCoord q c.toNat = crd q (vtx w p) := by
    intro p hp q hq c hc
    rw [hc, Int.toNat_natCast, hN.axCoord_Pv hp hq]
  refine ⟨⟨hli, hnp, fun k hk => (hR k hk).1, fun k hk => (hR k hk).2.1, ?_, ?_⟩, ?_⟩
  · intro k hk h1 q hq
    obtain ⟨hl, e, hwf, u, p, hu, hp1, hp2, hsite⟩ := site k hk
    rw [e] at h1 ⊢
    have hu0 : u = 0 := by omega
    subst hu0
    refine ⟨p, hp1, hp2, ?_⟩
    have c := coords p (by omega) q hq _ hsite
    obtain ⟨c0, c1, c2⟩ := hwf.mask.2
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
    · rw [c0]; exact c.symm
    · rw [c1]; exact c.symm
    · rw [c2]; exact c.symm
  · intro k hk _ heq q hq _
    exfalso
    have h0 := (hR k hk).1
    rw [← ent, heq, hray] at h0
    omega
  · intro k hk _
    obtain ⟨hl, e, hwf, u, p, hu, hp1, hp2, hsite⟩ := site k hk
    rw [e]
    refine ⟨p, hp1, hp2, fun q hq => ?_⟩
    have c := coords p (by omega) q hq _ hsite
    obtain ⟨b0, b1, b2⟩ := hwf.mask.1 u hu
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
    · rw [← c]; exact b0
    · rw [← c]; exact b1
    · rw [← c]; exact b2

/-- the node of a representative word as the Travel lemmas see it -/
theorem tnode_of {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {w : List Nat} (hS : Survive w)
    (hN : w.length = 48) (hR : Rel s occ st 48) (hG : L42.SP.Good w occ st) (hhd : s.hd.val = (st.hdE : Int))
    (htl : s.tl.val = (st.tlE : Int)) : TNode s w st.H st.T := by
  have hhdv : st.hdE = Pv w st.H := by
    unfold L42.St.hdE; rw [hG.hp]; simp [L42.SP.hpW, List.range_succ]
  have htlv : st.tlE = Pv w (w.length - st.T) := by
    unfold L42.St.tlE; rw [hG.tp]; simp [L42.SP.tpW, List.range_succ_eq_map]
  exact
    { surv := hS, len48 := by omega, gap := hG.gap
      hn := by rw [hN]; exact hR.hN
      hhd := by rw [hhd, hhdv]
      htl := by rw [htl, htlv]
      hcnt := by
        intro q hq
        rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
        · rw [hR.cx, hG.c]; rfl
        · rw [hR.cy, hG.c]; rfl
        · rw [hR.cz, hG.c]; rfl }

theorem gq_nonneg (w : List Nat) (H T q : Nat) : 0 ≤ gq w H T q := by unfold gq; omega

end U2rs.Refine
