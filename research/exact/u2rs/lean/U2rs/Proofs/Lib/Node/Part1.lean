import U2rs.Proofs.Lib.Table
import U2rs.Proofs.Pend
import U2rs.Proofs.Geo
import L42.SP.State

/-! Part 1 of 4 of `U2rs.Proofs.Lib.Node` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP
namespace U2rs
namespace Lib

instance : Inhabited u2rs.search.Ob :=
  ⟨{ cnt := 0#usize, site := Array.repeat 56#usize 0#i32, c1 := Array.repeat 3#usize 0#i32,
     cm := Array.repeat 3#usize 0#u64 }⟩

/-- the hypotheses on the word: those of `libTable_holds`, and `Survive` for the geometry -/
structure LibWord (w : List Nat) : Prop where
  surv : Survive w
  knot : ∃ T : List Nat → Prop, KnotClass T ∧ T w
  irred : Irred w
  len8 : 8 ≤ w.length
  lenMax : w.length ≤ maxN%

/-- index of the signed position `j` of the node (head `j >= 0`, tail `j < 0`) in the cyclic word -/
def idx (w : List Nat) (j : Int) : Nat := (j % (w.length : Int)).toNat

/-- the Rust state `s` shows the node of `w` with `H` head letters and `T` tail letters -/
structure LibNode (s : Srch) (w : List Nat) (H T : Nat) : Prop where
  hn : s.c.n.val = w.length
  hH : s.nh.val = H
  hT : s.nt.val = T
  gap : H + T < w.length
  letters : ∀ j : Int, -(T : Int) ≤ j → j < H → (s.lb.val[(60 + j).toNat]!).val = (dir w (idx w j) : Int)
  pos : ∀ j : Int, -(T : Int) ≤ j → j ≤ H → (s.pb.val[(60 + j).toNat]!).val = (Pv w (idx w j) : Int)
  occ_len : s.occ.val.length = 131072
  allowed_len : s.allowed.val.length = 131072
  occR : ∀ p, p < 131072 →
    ((s.occ.val[p]!).val ≠ 0 ↔ ∃ i, (i ≤ H ∨ w.length - T ≤ i) ∧ i ≤ w.length ∧ p = Pv w i)
  alw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true)

theorem idx_nonneg (w : List Nat) (k : Nat) (h : k < w.length) : idx w (k : Int) = k := by
  unfold idx
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp

theorem idx_neg (w : List Nat) (k : Nat) (h1 : 1 ≤ k) (h : k ≤ w.length) : idx w (-(k : Int)) = w.length - k := by
  unfold idx
  rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem idx_lt (w : List Nat) (hw : 0 < w.length) (j : Int) : idx w j < w.length := by
  unfold idx
  have h1 := Int.emod_nonneg j (show (w.length : Int) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos j (show (0 : Int) < w.length by omega)
  omega

theorem idx_add (w : List Nat) (hw : 0 < w.length) (j : Int) (t : Nat) :
    idx w (j + t) = (idx w j + t) % w.length := by
  unfold idx
  have h1 := Int.emod_nonneg j (show (w.length : Int) ≠ 0 by omega)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h1
  have key : (j + t) % (w.length : Int) = ((a + t) % w.length : Nat) := by
    rw [Int.natCast_emod, Int.natCast_add, ← ha, Int.emod_add_emod]
  rw [key, ha]; simp only [Int.toNat_natCast]

/-- `Rel` + `Inv` + `L42.SP.Good` (the representative's node in L42) give `LibNode` -/
theorem libNode_of_rel {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} {w : List Nat}
    (h : Rel s occ st N) (hI : Inv s) (hG : L42.SP.Good w occ st) (hN : w.length = N) :
    LibNode s w st.H st.T := by
  have hgap := hG.gap
  refine ⟨by rw [hN]; exact h.hN, h.hH, h.hT, hgap, ?_, ?_, hI.occ_len, hI.allowed_len, ?_, h.alw⟩
  · intro j h1 h2
    rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
    · have hk : k < st.H := by omega
      rw [show (60 + (k : Int)).toNat = 60 + k by omega, h.hd k hk, idx_nonneg w k (by omega), hG.hd]
      rw [List.getElem!_eq_getElem?_getD, g_hdW, if_pos (by omega),
        show st.H - 1 - (st.H - 1 - k) = k by omega]
      rfl
    · by_cases h0 : k = 0
      · subst h0
        have hk : 0 < st.H := by omega
        rw [show (60 + -((0 : Nat) : Int)).toNat = 60 + 0 by omega, h.hd 0 hk,
          show (-((0 : Nat) : Int)) = ((0 : Nat) : Int) by omega, idx_nonneg w 0 (by omega), hG.hd]
        rw [List.getElem!_eq_getElem?_getD, g_hdW, if_pos (by omega),
          show st.H - 1 - (st.H - 1 - 0) = 0 by omega]
        rfl
      · have hk : k ≤ st.T := by omega
        rw [show (60 + -(k : Int)).toNat = 60 - k by omega, h.td k (by omega) hk,
          idx_neg w k (by omega) (by omega), hG.td]
        rw [List.getElem!_eq_getElem?_getD, g_tdW, if_pos (by omega),
          show w.length - st.T + (st.T - k) = w.length - k by omega]
        rfl
  · intro j h1 h2
    have head : ∀ k : Nat, k ≤ st.H → (s.pb.val[60 + k]!).val = (Pv w k : Int) := by
      intro k hk
      rw [h.hp k hk, hG.hp, List.getElem!_eq_getElem?_getD, g_hpW, if_pos (by omega),
        show st.H - (st.H - k) = k by omega]
      rfl
    rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
    · rw [show (60 + (k : Int)).toNat = 60 + k by omega, head k (by omega), idx_nonneg w k (by omega)]
    · by_cases h0 : k = 0
      · subst h0
        rw [show (60 + -((0 : Nat) : Int)).toNat = 60 + 0 by omega,
          show (-((0 : Nat) : Int)) = ((0 : Nat) : Int) by omega, head 0 (by omega), idx_nonneg w 0 (by omega)]
      · have hk : k ≤ st.T := by omega
        rw [show (60 + -(k : Int)).toNat = 60 - k by omega, h.tp k hk, idx_neg w k (by omega) (by omega), hG.tp,
          List.getElem!_eq_getElem?_getD, g_tpW, if_pos (by omega),
          show w.length - st.T + (st.T - k) = w.length - k by omega]
        rfl
  · intro p hp
    rw [h.occR p hp]
    exact hG.occ p

/-! ## Geometry: cells of a table entry around a vertex of the word -/

/-- cell `s` of a table entry at the vertex `v_i` is inside the packed grid -/
theorem cell_range {w : List Nat} (hw : LibWord w) {i : Nat} (hi : i ≤ w.length) (s : V3)
    (hs : -3 ≤ s.x ∧ s.x ≤ 3 ∧ -3 ≤ s.y ∧ s.y ≤ 3 ∧ -2 ≤ s.z ∧ s.z ≤ 3) :
    0 ≤ (Pv w i : Int) + off s ∧ (Pv w i : Int) + off s < 131072 := by
  have hv := vtx_VB hw.surv (by have := hw.lenMax; omega) hi
  -- the grid has 32 layers: the height of a representative word is bounded much more sharply than its width
  have hz := vtx_z8 hw.surv hw.lenMax hi
  unfold VB at hv
  unfold Pv pk off
  omega

/-- **the table on a representative word**: every entry for the arc at `i` has a cell that is a vertex -/
theorem lib_witness {w : List Nat} (hw : LibWord w) {e : List Nat × List V3} {i : Nat} (hi : i < w.length)
    (he : e ∈ libTable) (harc : e.1 = (rotN i w).take e.1.length) (h6 : ∀ s ∈ e.2,
      -3 ≤ s.x ∧ s.x ≤ 3 ∧ -3 ≤ s.y ∧ s.y ≤ 3 ∧ -2 ≤ s.z ∧ s.z ≤ 3) :
    ∃ k < e.2.length, ∃ p < w.length, (Pv w i : Int) + off (e.2[k]!) = (Pv w p : Int) := by
  obtain ⟨T, hT, hTw⟩ := hw.knot
  obtain ⟨s, hs, hv⟩ := libTable_holds T hT w hTw hw.irred hw.len8 hw.surv.2.2.2.1 e he i hi harc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨p, hp, hpv⟩ := L42.SP.mem_vset.1 hv
  refine ⟨k, hk, p, hp, ?_⟩
  have hb : e.2[k]! = e.2[k] := by simp [hk]
  have b := h6 _ (List.getElem_mem hk)
  have vi := vtx_VB hw.surv (by have := hw.lenMax; omega) (Nat.le_of_lt hi)
  have vp := vtx_VB hw.surv (by have := hw.lenMax; omega) (Nat.le_of_lt hp)
  unfold VB at vi vp
  rw [hb]
  unfold Pv pk off
  rw [hpv] at vp ⊢
  simp only [V3.add_x, V3.add_y, V3.add_z] at vp ⊢
  omega

/-! ## The arc of `m` letters at `i` -/

def arc (w : List Nat) (i m : Nat) : List Nat := (List.range m).map fun k => dir w ((i + k) % w.length)

@[simp] theorem length_arc (w : List Nat) (i m : Nat) : (arc w i m).length = m := by simp [arc]

theorem arc_small {w : List Nat} (hw : LibWord w) (i m : Nat) : ∀ x ∈ arc w i m, x < 6 := by
  intro x hx
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
  exact dir_lt hw.surv.1.2.1 _

theorem arc_take (w : List Nat) (i m : Nat) (hm : m ≤ w.length) : arc w i m = (rotN i w).take m := by
  apply List.ext_getElem
  · simp; omega
  intro k h1 h2
  have hk : k < w.length := by rw [length_arc] at h1; omega
  have h := dir_rotN i w k hk
  have e : dir (rotN i w) k = (rotN i w)[k]'(by simpa using hk) := by
    unfold dir
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk)]; rfl
  simp only [arc, List.getElem_map, List.getElem_range, List.getElem_take]
  rw [← e, h, Nat.add_comm]

theorem arc_cons (w : List Nat) (i m : Nat) (hi : i < w.length) :
    arc w i (m + 1) = dir w i :: arc w ((i + 1) % w.length) m := by
  unfold arc
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
  · apply List.map_congr_left
    intro k _
    show dir w ((i + (k + 1)) % w.length) = dir w (((i + 1) % w.length + k) % w.length)
    rw [Nat.mod_add_mod]
    congr 2; omega

theorem arc_snoc (w : List Nat) (i m : Nat) : arc w i (m + 1) = arc w i m ++ [dir w ((i + m) % w.length)] := by
  simp [arc, List.range_succ]

/-! ## `lib_find` terminates (soundness does not need its result) -/

theorem lib_find_spec (key : Std.I32) : u2rs.search.Search.lib_find key ⦃ _ => True ⦄ := by
  unfold u2rs.search.Search.lib_find u2rs.search.Search.lib_find_loop
  apply loop.spec_decr_nat (fun p => p.2.val - p.1.val) (fun p => p.2.val ≤ 232)
  · rintro ⟨lo, hi⟩ hhi
    simp only at hhi ⊢
    unfold u2rs.search.Search.lib_find_loop.body
    by_cases h : lo < hi
    · simp only [h, ite_true]
      have h' : lo.val < hi.val := by scalar_tac
      step as ⟨i, hi1⟩
      step as ⟨mid, hmid⟩
      have hm : mid.val < 232 ∧ lo.val ≤ mid.val ∧ mid.val < hi.val := by scalar_tac
      step as ⟨i1, hi1'⟩
      split
      · step as ⟨lo1, hlo1⟩
        exact ⟨hhi, by scalar_tac⟩
      · simp only [WP.spec_ok]
        exact ⟨by omega, by omega⟩
    · simp only [h, ite_false, WP.spec_ok]
  · simp only; rw [lib_N]

/-! ## `lib_row` -/

/-- the obligation `ob` is well formed and has a site that is a vertex of the gap -/
def NewOb (w : List Nat) (H T : Nat) (ob : u2rs.search.Ob) : Prop :=
  ObWF ob ∧ ∃ p, H < p ∧ p < w.length - T ∧ siteOf ob (Pv w p)

/-- `s'` is `s` with another obligation vector -/
structure RowPost (w : List Nat) (H T : Nat) (s : Srch) (oi : Std.Usize) (r : Std.I32) (s' : Srch) : Prop where
  frame : s' = { s with obs := s'.obs }
  len : s'.obs.val.length = s.obs.val.length
  other : ∀ q, q ≠ oi.val → s'.obs.val[q]! = s.obs.val[q]!
  res : r.val = 1 ∨ (r.val = 0 ∧ NewOb w H T (s'.obs.val[oi.val]!))

/-- invariant of the loop of `lib_row`: `v` the obligation vector, `res`, `k` -/
structure RowInv (s : Srch) (base : Std.I32) (cell : Nat → Int) (nc oi : Nat)
    (v : alloc.vec.Vec u2rs.search.Ob) (res : Std.I32) (k : Nat) : Prop where
  len : v.val.length = s.obs.val.length
  other : ∀ q, q ≠ oi → v.val[q]! = s.obs.val[q]!
  res01 : res.val = 0 ∨ res.val = 1
  k_le : k ≤ nc
  cnt_le : (v.val[oi]!).cnt.val ≤ k
  sites : ∀ u < (v.val[oi]!).cnt.val, 0 ≤ ((v.val[oi]!).site.val[u]!).val ∧
    allowedR ((v.val[oi]!).site.val[u]!).val.toNat = true
  seen : res.val = 0 → ∀ k' < k, (s.occ.val[(base.val + cell k').toNat]!).val = 0 ∧
    ((s.allowed.val[(base.val + cell k').toNat]!).val ≠ 0 →
      ∃ u < (v.val[oi]!).cnt.val, ((v.val[oi]!).site.val[u]!).val = base.val + cell k')

end Lib
end U2rs
