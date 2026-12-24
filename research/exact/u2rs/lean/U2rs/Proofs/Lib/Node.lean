import U2rs.Proofs.Lib.Table
import U2rs.Proofs.Pend
import U2rs.Proofs.Geo
import L42.SP.State
/-! # `-lib`, node form: `upd_lib` on the node of a representative word

`upd_lib_spec`: on a state that shows the node of a word `w` satisfying the hypotheses of `libTable_holds`, the
translated `upd_lib` terminates without error, returns `true`, changes only `obs`, `pend` (row `t`) and `nobs`, and
every obligation it adds has a site that is a vertex of the gap of `w`. -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP

namespace U2rs.Lib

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

theorem lib_row_spec {w : List Nat} {H T : Nat} {s : Srch} (hw : LibWord w) (hL : LibNode s w H T)
    (base : Std.I32) (i oi : Std.Usize) (i0 : Nat) (hi0 : i0 < w.length) (hbase : base.val = (Pv w i0 : Int))
    (e : List Nat × List V3) (he : EntryAt i.val e) (hi : i.val < 232)
    (harc : e.1 = (rotN i0 w).take e.1.length) (hoi : oi.val < s.obs.val.length) :
    u2rs.search.Search.lib_row s base i oi ⦃ p => RowPost w H T s oi p.1 p.2 ⦄ := by
  have hncl : i.val < u2rs.libtab.LIB_NC.val.length := by simp; omega
  obtain ⟨k0, hk0, p0, hp0, hcell0⟩ := lib_witness hw hi0 he.mem harc he.box
  have hcells : ∀ k < e.2.length, 0 ≤ base.val + off (e.2[k]!) ∧ base.val + off (e.2[k]!) < 131072 := by
    intro k hk
    have hm : e.2[k]! ∈ e.2 := by simp [hk]
    rw [hbase]; exact cell_range hw (Nat.le_of_lt hi0) _ (he.box _ hm)
  have h4 := he.nc4
  unfold u2rs.search.Search.lib_row
  let* ⟨o, back, ho, hback⟩ ← alloc.vec.Vec.index_mut_usize_spec s.obs oi (by simp only [alloc.vec.Vec.length]; omega)
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = (e.2.length : Int) := by
    rw [hi1, ← he.nc, gb _ _ hncl]
  step as ⟨nc, hnc⟩
  have hncv : nc.val = e.2.length := by
    have := hcast_usize i1 (by omega)
    scalar_tac
  have hv0 : (back { o with cnt := 0#usize }).val = s.obs.val.set oi.val { o with cnt := 0#usize } := by
    rw [hback, alloc.vec.Vec.set_val_eq]
  have inv0 : RowInv s base (fun k => off (e.2[k]!)) nc.val oi.val (back { o with cnt := 0#usize }) 0#i32 0 := by
    have hz : ((back { o with cnt := 0#usize }).val[oi.val]!).cnt.val = 0 := by
      rw [hv0, gs_self _ _ _ hoi]; rfl
    refine ⟨by rw [hv0]; simp, fun q hq => by rw [hv0, gs_ne _ _ _ _ hq], Or.inl (by simp), by omega,
      by omega, fun u hu => by omega, fun _ k' hk' => by omega⟩
  -- the loop
  refine WP.spec_bind (Pₘ := fun q => ∃ k, RowInv s base (fun k => off (e.2[k]!)) nc.val oi.val q.1 q.2 k ∧
      (q.2.val = 0 → k = nc.val)) ?_ ?_
  · unfold u2rs.search.Search.lib_row_loop
    apply loop.spec_decr_nat (fun p => nc.val - p.2.2.val)
      (fun p => RowInv s base (fun k => off (e.2[k]!)) nc.val oi.val p.1 p.2.1 p.2.2.val)
    · rintro ⟨v, res, k⟩ hinv
      simp only at hinv ⊢
      unfold u2rs.search.Search.lib_row_loop.body
      by_cases hk : k < nc
      · simp only [hk, ite_true]
        have hk' : k.val < nc.val := by scalar_tac
        by_cases hres : res = 0#i32
        · simp only [hres, ite_true]
          have hres0 : res.val = 0 := by rw [hres]; rfl
          step as ⟨i12, hi12⟩
          step as ⟨i13, hi13⟩
          have h13 : i13.val = 4 * i.val + k.val := by scalar_tac
          have h13l : i13.val < u2rs.libtab.LIB_C.val.length := by simp; omega
          step as ⟨i14, hi14⟩
          have h14 : i14.val = off (e.2[k.val]!) := by
            rw [← he.cell k.val (by omega), hi14, ← h13, gb _ _ h13l]
          have hr := hcells k.val (by omega)
          step as ⟨s2, hs2⟩
          have hs2v : s2.val = base.val + off (e.2[k.val]!) := by scalar_tac
          have hs2r : 0 ≤ s2.val ∧ s2.val < 131072 := by rw [hs2v]; exact hr
          refine WP.spec_bind (occupied_spec _ s2 hs2r hL.occ_len) ?_
          intro b2 hb2
          dsimp only at hb2
          by_cases hocc : (s.occ.val[s2.val.toNat]!).val ≠ 0
          · have : b2 = true := by rw [hb2]; exact decide_eq_true hocc
            simp only [this, ite_true, bind_ok]
            step as ⟨k1, hk1⟩
            have c := hinv.cnt_le
            refine ⟨⟨hinv.len, hinv.other, Or.inr (by simp), by scalar_tac, by scalar_tac, hinv.sites,
              fun h => ?_⟩, by scalar_tac⟩
            simp at h
          · have : b2 = false := by rw [hb2]; exact decide_eq_false hocc
            simp only [this, Bool.false_eq_true, ite_false, Std.bind_assoc]
            have hocc0 : (s.occ.val[s2.val.toNat]!).val = 0 := by simpa using hocc
            refine WP.spec_bind (is_allowed_spec _ s2 hs2r hL.allowed_len) ?_
            intro b3 hb3
            dsimp only at hb3
            by_cases hal : (s.allowed.val[s2.val.toNat]!).val ≠ 0
            · have : b3 = true := by rw [hb3]; exact decide_eq_true hal
              simp only [this, ite_true, Std.bind_assoc]
              have hoiv : oi.val < v.val.length := by rw [hinv.len]; exact hoi
              let* ⟨o0, ho0⟩ ← alloc.vec.Vec.index_usize_spec v oi (by simp only [alloc.vec.Vec.length]; omega)
              let* ⟨x1, hx1, hx2⟩ ← alloc.vec.Vec.index_mut_usize_spec v oi
                (by simp only [alloc.vec.Vec.length]; omega)
              obtain ⟨o1, back1⟩ := x1
              change o1 = v.val[oi.val]'hoiv at hx1
              change back1 = v.set oi at hx2
              have ho1 := hx1
              have hback1 := hx2
              simp only [Std.uncurry_apply_pair, Std.bind_assoc]
              have ho0' : o0 = v.val[oi.val]! := by rw [ho0, gb _ _ hoiv]
              have ho1' : o1 = v.val[oi.val]! := by rw [ho1, gb _ _ hoiv]
              have hcnt : o0.cnt.val ≤ k.val := by rw [ho0']; exact hinv.cnt_le
              have hcnt56 : o0.cnt.val < 56 := by omega
              step as ⟨a20, ha20⟩
              step as ⟨i15, hi15⟩
              have h15 : i15.val = o0.cnt.val + 1 := by scalar_tac
              have hv1 : (back1 { o1 with site := a20 }).val = v.val.set oi.val { o1 with site := a20 } := by
                rw [hback1, alloc.vec.Vec.set_val_eq]
              let* ⟨x2, hx3, hx4⟩ ← alloc.vec.Vec.index_mut_usize_spec (back1 { o1 with site := a20 }) oi
                (by simp only [alloc.vec.Vec.length]; rw [hv1]; simp; omega)
              obtain ⟨o2, back2⟩ := x2
              have ho2 : o2 = (back1 { o1 with site := a20 }).val[oi.val]'(by rw [hv1]; simpa using hoiv) := hx3
              have hback2 : back2 = (back1 { o1 with site := a20 }).set oi := hx4
              simp only [Std.uncurry_apply_pair]
              have ho2' : o2 = { o1 with site := a20 } := by
                have : oi.val < (back1 { o1 with site := a20 }).val.length := by rw [hv1]; simpa using hoiv
                rw [ho2, ← gb _ _ this, hv1, gs_self _ _ _ hoiv]
              step as ⟨k1, hk1⟩
              have hk1v : k1.val = k.val + 1 := by rw [hk1]
              have hv2 : (back2 { o2 with cnt := i15 }).val =
                  v.val.set oi.val { site := a20, cnt := i15, c1 := o1.c1, cm := o1.cm } := by
                rw [hback2, alloc.vec.Vec.set_val_eq, hv1, ho2', List.set_set]
              have hget : (back2 { o2 with cnt := i15 }).val[oi.val]! =
                  { site := a20, cnt := i15, c1 := o1.c1, cm := o1.cm } := by
                rw [hv2, gs_self _ _ _ hoiv]
              have hsite : ∀ u, u ≠ o0.cnt.val → a20.val[u]! = (v.val[oi.val]!).site.val[u]! := by
                intro u hu
                rw [ha20, Std.Array.set_val_eq, gs_ne _ _ _ _ hu, ho1']
              have hnew : a20.val[o0.cnt.val]! = s2 := by
                rw [ha20, Std.Array.set_val_eq, gs_self _ _ _ (by simp; omega)]
              have hcnteq : o0.cnt.val = (v.val[oi.val]!).cnt.val := by rw [ho0']
              refine ⟨⟨by rw [hv2]; simp [hinv.len], fun q hq => by rw [hv2, gs_ne _ _ _ _ hq]; exact hinv.other q hq,
                Or.inl (by simp), by omega, by rw [hget]; show i15.val ≤ k1.val; omega, ?_, ?_⟩, by omega⟩
              · intro u hu
                rw [hget] at hu ⊢
                change u < i15.val at hu
                show 0 ≤ (a20.val[u]!).val ∧ allowedR (a20.val[u]!).val.toNat = true
                by_cases hu' : u = o0.cnt.val
                · rw [hu', hnew]
                  exact ⟨hs2r.1, (hL.alw _ (by omega)).1 hal⟩
                · rw [hsite u hu']; exact hinv.sites u (by omega)
              · intro _ k' hk''
                rw [hget]
                show _ ∧ (_ → ∃ u < i15.val, (a20.val[u]!).val = _)
                by_cases hkk : k' = k.val
                · subst hkk
                  rw [← hs2v]
                  exact ⟨hocc0, fun _ => ⟨o0.cnt.val, by omega, by rw [hnew]⟩⟩
                · obtain ⟨h1, h2⟩ := hinv.seen hres0 k' (by omega)
                  refine ⟨h1, fun ha => ?_⟩
                  obtain ⟨u, hu, hue⟩ := h2 ha
                  exact ⟨u, by omega, by rw [hsite u (by omega)]; exact hue⟩
            · have : b3 = false := by rw [hb3]; exact decide_eq_false hal
              simp only [this, Bool.false_eq_true, ite_false, bind_ok]
              step as ⟨k1, hk1⟩
              have hk1v : k1.val = k.val + 1 := by scalar_tac
              have c := hinv.cnt_le
              refine ⟨⟨hinv.len, hinv.other, Or.inl (by simp), by omega, by omega, hinv.sites, fun _ k' hk'' => ?_⟩,
                by omega⟩
              by_cases hkk : k' = k.val
              · subst hkk
                rw [← hs2v]
                exact ⟨hocc0, fun h => absurd h hal⟩
              · exact hinv.seen hres0 k' (by omega)
        · simp only [hres, ite_false, WP.spec_ok]
          have h01 := hinv.res01
          have h1 : res.val = 1 := by
            rcases h01 with h | h
            · exact absurd (Std.IScalar.eq_of_val_eq (show res.val = (0#i32).val by rw [h]; rfl)) hres
            · exact h
          exact ⟨k.val, hinv, fun h => by omega⟩
      · simp only [hk, ite_false, WP.spec_ok]
        have hkn : k.val = nc.val := by
          have h1 := hinv.k_le
          have h2 : ¬ k.val < nc.val := by scalar_tac
          omega
        exact ⟨k.val, hinv, fun _ => hkn⟩
    · exact inv0
  · rintro ⟨v1, res⟩ ⟨k, hinv, hk⟩
    dsimp only at hinv hk
    simp only [Std.uncurry_apply_pair]
    have hoiv : oi.val < v1.val.length := by rw [hinv.len]; exact hoi
    by_cases hres : res = 0#i32
    · rw [ite_eq_left hres]
      have hres0 : res.val = 0 := by rw [hres]; rfl
      have hkn := hk hres0
      -- the witness cell is a site
      have wit : ∃ p, H < p ∧ p < w.length - T ∧ ∃ u < (v1.val[oi.val]!).cnt.val,
          ((v1.val[oi.val]!).site.val[u]!).val = (Pv w p : Int) := by
        obtain ⟨hfree, hsite⟩ := hinv.seen hres0 k0 (by omega)
        have hc : base.val + off (e.2[k0]!) = (Pv w p0 : Int) := by rw [hbase]; exact hcell0
        have hr := hcells k0 hk0
        have ht : (base.val + off (e.2[k0]!)).toNat = Pv w p0 := by rw [hc]; simp
        rw [ht] at hfree hsite
        have hlt : Pv w p0 < 131072 := by omega
        have hgap : H < p0 ∧ p0 < w.length - T := by
          have hn : ¬ ∃ j, (j ≤ H ∨ w.length - T ≤ j) ∧ j ≤ w.length ∧ Pv w p0 = Pv w j := fun h =>
            (hL.occR _ hlt).2 h hfree
          constructor
          · apply Nat.lt_of_not_le; intro h; exact hn ⟨p0, Or.inl h, by omega, rfl⟩
          · apply Nat.lt_of_not_le; intro h; exact hn ⟨p0, Or.inr h, by omega, rfl⟩
        have hal : allowedR (Pv w p0) = true := by
          apply allowedR_of_B
          have h := allowed_vtx hw.surv (by have := hw.lenMax; omega) (m := p0) (by omega) hp0
          have h' : L42.allowed (Pv w p0) = true := h
          rwa [U2rs.Geometry.allowed_eq _ (by rw [show L42.NS = 131072 by decide]; exact hlt)] at h'
        obtain ⟨u, hu, hue⟩ := hsite ((hL.alw _ hlt).2 hal)
        exact ⟨p0, hgap.1, hgap.2, u, hu, by rw [hue, hc]⟩
      obtain ⟨p, hp1, hp2, u, hu, hue⟩ := wit
      let* ⟨o1, ho1⟩ ← alloc.vec.Vec.index_usize_spec v1 oi (by simp only [alloc.vec.Vec.length]; omega)
      have ho1' : o1 = v1.val[oi.val]! := by rw [ho1, gb _ _ hoiv]
      have hpos : o1.cnt > 0#usize := by rw [ho1']; scalar_tac
      rw [ite_eq_left hpos]
      let* ⟨o2, back2, ho2, hback2⟩ ← alloc.vec.Vec.index_mut_usize_spec v1 oi
        (by simp only [alloc.vec.Vec.length]; omega)
      have ho2' : o2 = v1.val[oi.val]! := by rw [ho2, gb _ _ hoiv]
      have hc4 : o2.cnt.val ≤ 4 := by
        rw [ho2']; have := hinv.cnt_le; have := hinv.k_le; omega
      have hsites : ∀ u < o2.cnt.val, 0 ≤ (o2.site.val[u]!).val ∧ (o2.site.val[u]!).val < 131072 := by
        rw [ho2']
        intro u hu
        have h := hinv.sites u hu
        refine ⟨h.1, ?_⟩
        have := h.2
        unfold allowedR at this
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        have : ((v1.val[oi.val]!).site.val[u]!).val.toNat < L42.NS := this.1.1.1.1
        rw [show L42.NS = 131072 by decide] at this
        omega
      have hu2 : u < o2.cnt.val := by rw [ho2']; exact hu
      let* ⟨o3, h3c, h3s, h3m, _, _, _⟩ ← ob_masks_spec2 o2 (by omega) (by omega) hsites
      have hv3 : (back2 o3).val = v1.val.set oi.val o3 := by rw [hback2, alloc.vec.Vec.set_val_eq]
      have hget : (back2 o3).val[oi.val]! = o3 := by rw [hv3, gs_self _ _ _ hoiv]
      refine ⟨rfl, by show (back2 o3).val.length = _; rw [hv3]; simp [hinv.len], fun q hq => ?_,
        Or.inr ⟨hres0, ?_⟩⟩
      · show (back2 o3).val[q]! = _
        rw [hv3, gs_ne _ _ _ _ hq]; exact hinv.other q hq
      · show NewOb w H T ((back2 o3).val[oi.val]!)
        rw [hget]
        refine ⟨⟨by rw [h3c]; omega, by rw [h3c]; omega, fun u hu => ?_, h3m⟩, p, hp1, hp2, u,
          by rw [h3c]; exact hu2, by rw [h3s, ho2']; exact hue⟩
        rw [h3c, ho2'] at hu
        rw [h3s, ho2']
        exact hinv.sites u hu
    · simp only [hres, ↓reduceIte, WP.spec_ok]
      have h1 : res.val = 1 := by
        rcases hinv.res01 with h | h
        · exact absurd (Std.IScalar.eq_of_val_eq (show res.val = (0#i32).val by rw [h]; rfl)) hres
        · exact h
      exact ⟨rfl, hinv.len, hinv.other, Or.inl h1⟩

/-! ## `lib_obs_from` -/

/-- what a run of `lib_obs_from` (or of `upd_lib`) may change: new obligations in the slots from `s.nobs` on,
listed in row `t` of the pending table from `nn` on; every new one has a site in the gap -/
structure Added (w : List Nat) (H T : Nat) (s s' : Srch) (t nn nn' : Nat) : Prop where
  frame : s' = { s with obs := s'.obs, pend := s'.pend, nobs := s'.nobs }
  obs_len : s'.obs.val.length = s.obs.val.length
  pend_len : s'.pend.val.length = s.pend.val.length
  nobs_le : s.nobs.val ≤ s'.nobs.val ∧ s'.nobs.val ≤ max s.nobs.val 223
  nn_le : nn ≤ nn' ∧ nn' ≤ max nn 223
  obs_old : ∀ q < s.nobs.val, s'.obs.val[q]! = s.obs.val[q]!
  row_other : ∀ r, r ≠ t → s'.pend.val[r]! = s.pend.val[r]!
  row_old : ∀ k < nn, pent s'.pend t k = pent s.pend t k
  new : ∀ k, nn ≤ k → k < nn' → (s.nobs.val : Int) ≤ pent s'.pend t k ∧ pent s'.pend t k < s'.nobs.val ∧
    (pent s'.pend t k).toNat < s'.obs.val.length ∧ NewOb w H T (s'.obs.val[(pent s'.pend t k).toNat]!)

theorem Added.refl (w : List Nat) (H T : Nat) (s : Srch) (t nn : Nat) : Added w H T s s t nn nn :=
  ⟨rfl, rfl, rfl, ⟨le_refl _, by omega⟩, ⟨le_refl _, by omega⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun k h1 h2 => by omega⟩

theorem Added.trans {w : List Nat} {H T : Nat} {s s1 s2 : Srch} {t nn nn1 nn2 : Nat}
    (a : Added w H T s s1 t nn nn1) (b : Added w H T s1 s2 t nn1 nn2) : Added w H T s s2 t nn nn2 := by
  have h1 := a.nobs_le; have h2 := b.nobs_le; have h3 := a.nn_le; have h4 := b.nn_le
  refine ⟨?_, b.obs_len.trans a.obs_len, b.pend_len.trans a.pend_len, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    fun q hq => (b.obs_old q (by omega)).trans (a.obs_old q hq),
    fun r hr => (b.row_other r hr).trans (a.row_other r hr),
    fun k hk => (b.row_old k (by omega)).trans (a.row_old k hk), fun k hk1 hk2 => ?_⟩
  · have e1 := a.frame; have e2 := b.frame
    generalize s2.obs = o2 at e2 ⊢
    generalize s2.pend = p2 at e2 ⊢
    generalize s2.nobs = n2 at e2 ⊢
    subst e2
    rw [e1]
  · by_cases h : k < nn1
    · obtain ⟨c1, c2, c3, c4⟩ := a.new k hk1 h
      have e : pent s2.pend t k = pent s1.pend t k := b.row_old k h
      rw [e]
      refine ⟨c1, by omega, by rw [b.obs_len]; exact c3, ?_⟩
      rw [b.obs_old _ (by omega)]; exact c4
    · obtain ⟨c1, c2, c3, c4⟩ := b.new k (by omega) hk2
      exact ⟨by omega, c2, c3, c4⟩

theorem LibNode.congr {s s' : Srch} {w : List Nat} {H T : Nat} (h : LibNode s w H T)
    (e : s' = { s with obs := s'.obs, pend := s'.pend, nobs := s'.nobs }) : LibNode s' w H T := by
  generalize s'.obs = o at e
  generalize s'.pend = p at e
  generalize s'.nobs = n at e
  subst e
  exact ⟨h.hn, h.hH, h.hT, h.gap, h.letters, h.pos, h.occ_len, h.allowed_len, h.occR, h.alw⟩

theorem PW_eq : u2rs.cfg.PW = ok 224#usize := by
  have h : (4#usize * 56#usize : Result Std.Usize) ⦃ r => r.val = 224 ⦄ := by
    step as ⟨r, hr⟩
    exact hr
  unfold u2rs.cfg.PW u2rs.cfg.MAXN
  cases hc : (4#usize * 56#usize : Result Std.Usize) with
  | ret r =>
    rw [hc] at h
    have hr : r.val = 224 := (WP.spec_ok r).1 h
    have : r = 224#usize := UScalar.eq_of_val_eq (by rw [hr]; rfl)
    rw [this]
  | vis e k => rw [hc] at h; exact ((WP.spec_vis e k).mp h).elim
  | div => rw [hc] at h; exact (WP.spec_div.mp h).elim

theorem lib_obs_from_spec {w : List Nat} {H T : Nat} (hw : LibWord w) (base key : Std.I32) (t : Std.Usize)
    (i0 m : Nat) (hi0 : i0 < w.length) (hbase : base.val = (Pv w i0 : Int))
    (hm : m ≤ 6) (hkey : key.val = (m * 46656 + codeL (arc w i0 m) : Nat)) :
    ∀ (j : Nat) (i : Std.Usize), 232 - i.val = j → ∀ (s : Srch) (nn : Std.Usize), LibNode s w H T →
      t.val < s.pend.val.length → 224 ≤ s.obs.val.length → s.nobs.val ≤ 224 → nn.val ≤ 224 →
      u2rs.search.Search.lib_obs_from s i key base t nn ⦃ p =>
        p.1.1 = true ∧ Added w H T s p.2 t.val nn.val p.1.2.val ⦄ := by
  intro j
  induction j with
  | zero =>
    intro i hi s nn _ _ _ _ _
    rw [u2rs.search.Search.lib_obs_from]
    have : i ≥ u2rs.libtab.LIB_N := by have := lib_N; scalar_tac
    simp only [this, ite_true, WP.spec_ok]
    exact ⟨trivial, Added.refl _ _ _ _ _ _⟩
  | succ j ih =>
    intro i hi s nn hL ht hobs hnobs hnn
    rw [u2rs.search.Search.lib_obs_from]
    have hil : i.val < 232 := by omega
    have : ¬ i ≥ u2rs.libtab.LIB_N := by have := lib_N; scalar_tac
    simp only [this, ite_false]
    have hkl : i.val < u2rs.libtab.LIB_KEY.val.length := by simp; omega
    step as ⟨i1, hi1⟩
    by_cases hk : i1 != key
    · simp only [hk, ite_true, WP.spec_ok]
      exact ⟨trivial, Added.refl _ _ _ _ _ _⟩
    · simp only [hk, Bool.false_eq_true, ite_false]
      have hk' : i1 = key := Std.IScalar.eq_of_val_eq (by simpa using hk)
      obtain ⟨e, he⟩ := lib_table_match i.val hil
      have hea : e.1 = arc w i0 m := by
        refine he.arc_eq _ (arc_small hw _ _) (by simpa using hm) ?_
        rw [gb _ _ hkl, ← hi1, hk', hkey]; simp
      have harc : e.1 = (rotN i0 w).take e.1.length := by
        rw [hea, length_arc]; exact arc_take w i0 m (by have := hw.len8; omega)
      step as ⟨i2, hi2⟩
      rw [PW_eq, bind_ok]
      have h3 : (224#usize : Std.Usize).val = 224 := by simp
      by_cases h2 : i2 ≥ 224#usize
      · simp only [h2, ite_true, WP.spec_ok]
        exact ⟨trivial, Added.refl _ _ _ _ _ _⟩
      · simp only [h2, ite_false]
        have h2' : s.nobs.val + 1 < 224 := by
          have : ¬ 224 ≤ i2.val := fun h => h2 (by show (224#usize : Std.Usize).val ≤ i2.val; rw [h3]; exact h)
          have : (1#usize : Std.Usize).val = 1 := by simp
          omega
        step as ⟨i4, hi4⟩
        by_cases h4 : i4 ≥ 224#usize
        · simp only [h4, ite_true, WP.spec_ok]
          exact ⟨trivial, Added.refl _ _ _ _ _ _⟩
        · simp only [h4, ite_false]
          have h4v : i4.val = nn.val + 1 := by
            have : (1#usize : Std.Usize).val = 1 := by simp
            omega
          have h4' : nn.val + 1 < 224 := by
            have : ¬ 224 ≤ i4.val := fun h => h4 (by show (224#usize : Std.Usize).val ≤ i4.val; rw [h3]; exact h)
            omega
          refine WP.spec_bind (lib_row_spec hw hL base i s.nobs i0 hi0 hbase e he hil harc (by omega)) ?_
          rintro ⟨r, s1⟩ hrow
          dsimp only at hrow ⊢
          simp only [Std.uncurry_apply_pair]
          have hres := hrow.res
          have hfr := hrow.frame
          have hn1 : s1.nobs = s.nobs := by rw [hfr]
          have hp1 : s1.pend = s.pend := by rw [hfr]
          have hL1 : LibNode s1 w H T := hL.congr (by
            conv => lhs; rw [hfr]
            rw [hn1, hp1])
          have hrne : r ≠ (-1)#i32 := by
            intro h
            have : r.val = -1 := by rw [h]; rfl
            rcases hres with h' | ⟨h', _⟩ <;> omega
          simp only [hrne, ite_false]
          by_cases hr0 : r = 0#i32
          · simp only [hr0, ite_true]
            have hnew : NewOb w H T (s1.obs.val[s.nobs.val]!) := by
              rcases hres with h' | ⟨_, h'⟩
              · rw [hr0] at h'; simp at h'
              · exact h'
            have htl : t.val < s1.pend.val.length := by rw [hp1]; exact ht
            refine WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec s1.pend t
              (by simp only [alloc.vec.Vec.length]; omega)) ?_
            intro x hx
            obtain ⟨a, back⟩ := x
            have hx1 : a = s1.pend.val[t.val]'htl := hx.1
            have hx2 : back = s1.pend.set t := hx.2
            simp only [Std.uncurry_apply_pair]
            step as ⟨i5, hi5⟩
            have h5 : i5.val = s.nobs.val := by
              rw [hi5, hn1]
              have hmax : IScalar.max .I32 = 2147483647 := by simp [IScalar.max, I32.max, I32.numBits]
              have hc := UScalar.hcast_inBounds_spec .I32 s.nobs (by rw [hmax]; omega)
              unfold lift at hc
              simpa only [WP.spec_ok] using hc
            step as ⟨a1, ha1⟩
            step as ⟨i6, hi6⟩
            step as ⟨i7, hi7⟩
            have h6 : i6.val = s.nobs.val + 1 := by
              have : (1#usize : Std.Usize).val = 1 := by simp
              have e1 : s1.nobs.val = s.nobs.val := by rw [hn1]
              omega
            have h7 : i7.val = i.val + 1 := by
              have : (1#usize : Std.Usize).val = 1 := by simp
              have e1 : s1.nobs.val = s.nobs.val := by rw [hn1]
              omega
            have hv : (back a1).val = s.pend.val.set t.val a1 := by
              rw [hx2, alloc.vec.Vec.set_val_eq, hp1]
            have hrowt : (back a1).val[t.val]! = a1 := by rw [hv]; exact gs_self _ _ _ ht
            have ha : a = s.pend.val[t.val]! := by rw [hx1, ← gb _ _ htl, hp1]
            have hold : ∀ k, k ≠ nn.val → pent (back a1) t.val k = pent s.pend t.val k := by
              intro k hk
              unfold pent; rw [hrowt, ha1, Std.Array.set_val_eq, gs_ne _ _ _ _ hk, ha]
            have hat : pent (back a1) t.val nn.val = s.nobs.val := by
              unfold pent; rw [hrowt, ha1, Std.Array.set_val_eq, gs_self _ _ _ (by simp; omega), h5]
            have one : Added w H T s { s1 with nobs := i6, pend := back a1 } t.val nn.val i4.val := by
              refine ⟨?_, hrow.len, by show (back a1).val.length = _; rw [hv]; simp,
                ⟨by show s.nobs.val ≤ i6.val; omega, by show i6.val ≤ _; omega⟩, ⟨by omega, by omega⟩,
                fun q hq => hrow.other q (by omega), fun r hr => ?_, fun k hk => hold k (by omega),
                fun k hk1 hk2 => ?_⟩
              · show ({ s1 with nobs := i6, pend := back a1 } : Srch) =
                  { s with obs := s1.obs, pend := back a1, nobs := i6 }
                conv => lhs; rw [hfr]
              · show (back a1).val[r]! = _
                rw [hv, gs_ne _ _ _ _ hr]
              · have hk : k = nn.val := by omega
                subst hk
                show (s.nobs.val : Int) ≤ pent (back a1) t.val nn.val ∧ pent (back a1) t.val nn.val < i6.val ∧
                  (pent (back a1) t.val nn.val).toNat < s1.obs.val.length ∧
                  NewOb w H T (s1.obs.val[(pent (back a1) t.val nn.val).toNat]!)
                rw [hat, Int.toNat_natCast]
                exact ⟨le_refl _, by omega, by rw [hrow.len]; omega, hnew⟩
            have hL2 : LibNode { s1 with nobs := i6, pend := back a1 } w H T := hL.congr one.frame
            refine WP.spec_mono (ih i7 (by omega) { s1 with nobs := i6, pend := back a1 } i4 hL2
              (by show t.val < (back a1).val.length; rw [hv]; simpa using ht)
              (by show 224 ≤ s1.obs.val.length; rw [hrow.len]; exact hobs)
              (by show i6.val ≤ 224; omega) (by omega)) ?_
            rintro p ⟨h1, h2⟩
            exact ⟨h1, one.trans h2⟩
          · simp only [hr0, ite_false]
            step as ⟨i5, hi5⟩
            have h5 : i5.val = i.val + 1 := by
              have : (1#usize : Std.Usize).val = 1 := by simp
              have e1 : s1.nobs.val = s.nobs.val := by rw [hn1]
              omega
            have one : Added w H T s s1 t.val nn.val nn.val := by
              refine ⟨by conv => lhs; rw [hfr]
                         rw [hn1, hp1], hrow.len, by rw [hp1], ⟨by rw [hn1], by rw [hn1]; omega⟩,
                ⟨le_refl _, by omega⟩, fun q hq => hrow.other q (by omega), fun r _ => by rw [hp1],
                fun k _ => by rw [hp1], fun k h1 h2 => by omega⟩
            refine WP.spec_mono (ih i5 (by omega) s1 nn hL1 (by rw [hp1]; exact ht)
              (by rw [hrow.len]; exact hobs) (by rw [hn1]; exact hnobs) hnn) ?_
            rintro p ⟨h1, h2⟩
            exact ⟨h1, one.trans h2⟩

/-! ## `upd_lib` -/

/-- invariant of the loop of `upd_lib`: the state, `ok`, `nn`, `code`, `pw`, `m`, `go` -/
structure UpdInv (w : List Nat) (H T : Nat) (s : Srch) (side li : Int) (t nn0 : Nat) (s' : Srch) (ok1 : Bool)
    (nn code pw m : Nat) (go : Bool) : Prop where
  added : Added w H T s s' t nn0 nn
  ok_true : ok1 = true
  m_rng : 1 ≤ m ∧ m ≤ 7
  head : side = 0 → go = true → (2 ≤ m → li ≤ H - 1) ∧ pw = 6 ^ (m - 1) ∧
    (2 ≤ m → -(T : Int) ≤ li - m + 2) ∧ code = codeL (arc w (idx w (li - m + 2)) (m - 1))
  tail : side ≠ 0 → go = true → (2 ≤ m → -(T : Int) ≤ li) ∧ pw = 1 ∧
    (2 ≤ m → li + m - 2 ≤ H - 1) ∧ code = codeL (arc w (idx w li) (m - 1))

set_option maxHeartbeats 1000000 in
/-- **`-lib`, node form.** On the node of a representative word `upd_lib` terminates without error, returns `true`,
and every obligation it adds has a site in the gap. -/
theorem upd_lib_spec {w : List Nat} {H T : Nat} {s : Srch} (hw : LibWord w) (hL : LibNode s w H T)
    (side li : Std.I32) (hli : -60 ≤ li.val ∧ li.val ≤ 60) (t nn : Std.Usize) (ht : t.val < s.pend.val.length)
    (hobs : 224 ≤ s.obs.val.length) (hnobs : s.nobs.val ≤ 224) (hnn : nn.val ≤ 224) :
    u2rs.search.Search.upd_lib s side li t nn ⦃ p =>
      p.1.1 = true ∧ Added w H T s p.2 t.val nn.val p.1.2.val ⦄ := by
  have hgap := hL.gap
  have h50 := hw.lenMax
  have h8 := hw.len8
  unfold u2rs.search.Search.upd_lib
  by_cases hc : s.c.lib = true
  swap
  · simp only [hc, Bool.false_eq_true, ite_false, WP.spec_ok]
    exact ⟨trivial, Added.refl _ _ _ _ _ _⟩
  simp only [hc, ite_true]
  refine WP.spec_bind (Pₘ := fun q : Srch × Bool × Std.Usize =>
    q.2.1 = true ∧ Added w H T s q.1 t.val nn.val q.2.2.val) ?_ ?_
  swap
  · rintro ⟨s1, ok1, nn1⟩ h
    simp only [Std.uncurry_apply_pair, WP.spec_ok]
    exact h
  unfold u2rs.search.Search.upd_lib_loop
  apply loop.spec_decr_nat
    (fun p => 2 * (7 - p.2.2.2.2.2.1.val.toNat) + (if p.2.2.2.2.2.2 then 1 else 0))
    (fun p => ∃ code pw m : Nat, p.2.2.2.1.val = (code : Int) ∧ p.2.2.2.2.1.val = (pw : Int) ∧
      p.2.2.2.2.2.1.val = (m : Int) ∧
      code < 6 ^ (m - 1) ∧ pw ≤ 6 ^ (m - 1) ∧
      UpdInv w H T s side.val li.val t.val nn.val p.1 p.2.1 p.2.2.1.val code pw m p.2.2.2.2.2.2)
  swap
  · refine ⟨0, 1, 1, by simp, by simp, by simp, by simp, by simp, Added.refl _ _ _ _ _ _, rfl, by omega,
      fun _ _ => ⟨by omega, by simp, by omega, by simp [arc, codeL]⟩,
      fun _ _ => ⟨by omega, rfl, by omega, by simp [arc, codeL]⟩⟩
  rintro ⟨s1, ok1, nn1, code, pw, m, go⟩ ⟨cd, p6, mm, hcd, hpw, hmm, hcdlt, hpwle, inv⟩
  simp only at hcd hpw hmm inv ⊢
  have hok := inv.ok_true
  subst hok
  have hm17 := inv.m_rng
  unfold u2rs.search.Search.upd_lib_loop.body
  simp only [ite_true]
  cases go
  · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    exact ⟨trivial, inv.added⟩
  simp only [ite_true]
  by_cases hm6 : m ≤ u2rs.libtab.LIB_MAXM
  swap
  · simp only [hm6, ite_false, WP.spec_ok]
    exact ⟨trivial, inv.added⟩
  simp only [hm6, ite_true]
  have hm6' : mm ≤ 6 := by
    have h1 : m.val ≤ u2rs.libtab.LIB_MAXM.val := hm6
    rw [lib_MAXM] at h1; omega
  have hmm1 := hm17.1
  have hL1 : LibNode s1 w H T := hL.congr inv.added.frame
  have hnt : s1.nt = s.nt := by rw [inv.added.frame]
  have hnh : s1.nh = s.nh := by rw [inv.added.frame]
  have hT := hL1.hT
  have hH := hL1.hH
  have hpow : 6 ^ (mm - 1) ≤ 7776 := by
    have : 6 ^ (mm - 1) ≤ 6 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  -- the next index `j`
  have hj : (if side = 0#i32 then (do let i ← li - m; i + 1#i32) else (do let i ← li + m; i - 1#i32))
      ⦃ j => j.val = if side.val = 0 then li.val - mm + 1 else li.val + mm - 1 ⦄ := by
    have c1 : (1#i32 : Std.I32).val = 1 := by simp
    by_cases hs : side = 0#i32
    · have hs' : side.val = 0 := by rw [hs]; simp
      rw [if_pos hs, if_pos hs']
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      omega
    · have hs' : side.val ≠ 0 := fun h => hs (Std.IScalar.eq_of_val_eq (by rw [h]; simp))
      rw [if_neg hs, if_neg hs']
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      omega
  refine WP.spec_bind hj ?_
  intro j hjv
  step as ⟨i, hi⟩
  have hiv : i.val = -(T : Int) := by rw [hi, hT]
  have stop : ∃ code' pw' m' : Nat, code.val = (code' : Int) ∧ pw.val = (pw' : Int) ∧ m.val = (m' : Int) ∧ code' < 6 ^ (m' - 1) ∧
      pw' ≤ 6 ^ (m' - 1) ∧ UpdInv w H T s side.val li.val t.val nn.val s1 true nn1.val code' pw' m' false :=
    ⟨cd, p6, mm, hcd, hpw, hmm, hcdlt, hpwle, inv.added, rfl, inv.m_rng, fun _ h => by simp at h,
      fun _ h => by simp at h⟩
  by_cases hji : j < i
  · simp only [hji, ite_true, WP.spec_ok]
    exact ⟨stop, by simp⟩
  simp only [hji, ite_false]
  have c1 : (1#i32 : Std.I32).val = 1 := by simp
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = (H : Int) - 1 := by omega
  by_cases hji1 : j > i1
  · simp only [hji1, ite_true, WP.spec_ok]
    exact ⟨stop, by simp⟩
  simp only [hji1, ite_false]
  have hjlo : -(T : Int) ≤ j.val := by
    have : ¬ j.val < i.val := hji
    omega
  have hjhi : j.val ≤ (H : Int) - 1 := by
    have : ¬ i1.val < j.val := hji1
    omega
  refine WP.spec_bind (lt_spec s1 j (by omega)) ?_
  intro x hx
  have hxv : x.val = (dir w (idx w j.val) : Int) := by
    rw [hx]; exact hL1.letters j.val hjlo (by omega)
  have hw0 : 0 < w.length := by omega
  have hd6 : dir w (idx w j.val) < 6 := dir_lt hw.surv.1.2.1 _
  -- the new code and the arc it codes
  obtain ⟨j0, hj0⟩ : ∃ j0 : Int, j0 = if side.val = 0 then j.val else li.val := ⟨_, rfl⟩
  have hj0rng : -(T : Int) ≤ j0 ∧ j0 ≤ (H : Int) - 1 := by
    by_cases hs : side.val = 0
    · rw [if_pos hs] at hj0; omega
    · rw [if_neg hs] at hj0
      rw [if_neg hs] at hjv
      obtain ⟨h1, _, _, _⟩ := inv.tail hs rfl
      by_cases h2 : 2 ≤ mm
      · have := h1 h2; omega
      · have : mm = 1 := by omega
        omega
  have hcodelt : ∀ c' : Nat, c' = codeL (arc w (idx w j0) mm) → c' < 6 ^ mm := by
    intro c' h; rw [h]
    have := codeL_lt (arc w (idx w j0) mm) (arc_small hw _ _)
    rwa [length_arc] at this
  have hstep : (if side = 0#i32 then (do let i2 ← x * pw; let code2 ← code + i2; let pw2 ← pw * 6#i32; ok (code2, pw2))
      else (do let i2 ← code * 6#i32; let code2 ← i2 + x; ok (code2, pw)))
      ⦃ c2 p2 => c2.val = (codeL (arc w (idx w j0) mm) : Int) ∧
        p2.val = if side.val = 0 then ((6 ^ mm : Nat) : Int) else 1 ⦄ := by
    have hsub : mm - 1 + 1 = mm := by omega
    have c6 : (6#i32 : Std.I32).val = 6 := by simp
    by_cases hs : side = 0#i32
    · have hs' : side.val = 0 := by rw [hs]; simp
      obtain ⟨_, hp, _, hcode⟩ := inv.head hs' rfl
      rw [if_pos hs, if_pos hs']
      rw [if_pos hs'] at hjv hj0
      have harc : arc w (idx w j0) mm = dir w (idx w j.val) :: arc w (idx w (li.val - mm + 2)) (mm - 1) := by
        have := arc_cons w (idx w j.val) (mm - 1) (idx_lt w hw0 _)
        rw [hsub] at this
        rw [hj0, this, ← idx_add w hw0 j.val 1]
        congr 2
        congr 1
        omega
      have hcl : codeL (arc w (idx w j0) mm) = dir w (idx w j.val) * 6 ^ (mm - 1) + cd := by
        rw [harc, codeL_cons, length_arc, ← hcode]
      have hmul : (dir w (idx w j.val) : Int) * (p6 : Int) ≤ 5 * 7776 := by
        have h1 : (dir w (idx w j.val) : Int) ≤ 5 := by omega
        have h2 : (p6 : Int) ≤ 7776 := by rw [hp]; exact_mod_cast hpow
        exact Int.mul_le_mul h1 h2 (by omega) (by omega)
      have hmul0 : 0 ≤ (dir w (idx w j.val) : Int) * (p6 : Int) := Int.mul_nonneg (by omega) (by omega)
      have hxp : x.val * pw.val = (dir w (idx w j.val) : Int) * (p6 : Int) := by rw [hxv, hpw]
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = (dir w (idx w j.val) : Int) * (p6 : Int) := by rw [hi2, hxp]
      step as ⟨c2, hc2⟩
      step as ⟨p2, hp2⟩
      try simp only [WP.spec_ok, Std.uncurry_apply_pair]
      refine ⟨?_, ?_⟩
      · rw [hcl, ← hp]
        push_cast
        omega
      · have : (6 : Nat) ^ mm = p6 * 6 := by rw [hp, ← Nat.pow_succ]; congr 1; omega
        rw [this]; push_cast; rw [hp2, hpw]; try rfl
    · have hs' : side.val ≠ 0 := fun h => hs (Std.IScalar.eq_of_val_eq (by rw [h]; simp))
      obtain ⟨_, hp, _, hcode⟩ := inv.tail hs' rfl
      rw [if_neg hs, if_neg hs']
      rw [if_neg hs'] at hjv hj0
      have harc : arc w (idx w j0) mm = arc w (idx w li.val) (mm - 1) ++ [dir w (idx w j.val)] := by
        have := arc_snoc w (idx w li.val) (mm - 1)
        rw [hsub] at this
        rw [hj0, this, ← idx_add w hw0 li.val (mm - 1)]
        congr 3
        congr 1
        omega
      have hcl : codeL (arc w (idx w j0) mm) = cd * 6 + dir w (idx w j.val) := by
        rw [harc, codeL_append, ← hcode]
      have hcd' : cd < 7776 := by omega
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = (cd : Int) * 6 := by rw [hi2, hcd]; try rfl
      step as ⟨c2, hc2⟩
      try simp only [WP.spec_ok, Std.uncurry_apply_pair]
      refine ⟨?_, by rw [hpw, hp]; rfl⟩
      rw [hcl]
      push_cast
      omega
  refine WP.spec_bind hstep ?_
  rintro ⟨c2, p2⟩ ⟨hc2, hp2⟩
  simp only [Std.uncurry_apply_pair]
  have hc2lt := hcodelt _ rfl
  have hpow6 : 6 ^ mm ≤ 46656 := by
    have : 6 ^ mm ≤ 6 ^ 6 := Nat.pow_le_pow_right (by omega) hm6'
    simpa using this
  have c3 : (3#i32 : Std.I32).val = 3 := by simp
  -- the library call
  have hcall : (if m ≥ 3#i32 then (do
        let i2 ← m * 46656#i32
        let key ← i2 + c2
        let base ← if side = 0#i32 then u2rs.search.Search.pp s1 j else u2rs.search.Search.pp s1 li
        let i3 ← u2rs.search.Search.lib_find key
        let ((o, n2), self2) ← u2rs.search.Search.lib_obs_from s1 i3 key base t nn1
        ok (self2, o, n2))
      else ok (s1, true, nn1))
      ⦃ q => q.2.1 = true ∧ Added w H T s q.1 t.val nn.val q.2.2.val ⦄ := by
    by_cases h3 : m ≥ 3#i32
    swap
    · rw [if_neg h3, WP.spec_ok]
      exact ⟨rfl, inv.added⟩
    rw [if_pos h3]
    have h3' : 3 ≤ mm := by
      have : (3#i32 : Std.I32).val ≤ m.val := h3
      omega
    have c46 : (46656#i32 : Std.I32).val = 46656 := by simp
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = (mm : Int) * 46656 := by rw [hi2, hmm]; try rfl
    step as ⟨key, hkey⟩
    have hkeyv : key.val = (mm * 46656 + codeL (arc w (idx w j0) mm) : Nat) := by
      push_cast; omega
    have hbase : (if side = 0#i32 then u2rs.search.Search.pp s1 j else u2rs.search.Search.pp s1 li)
        ⦃ b => b.val = (Pv w (idx w j0) : Int) ⦄ := by
      by_cases hs : side = 0#i32
      · have hs' : side.val = 0 := by rw [hs]; simp
        rw [if_pos hs]
        rw [if_pos hs'] at hj0
        refine WP.spec_mono (pp_spec s1 j (by omega)) ?_
        intro b hb
        rw [hb, hj0]; exact hL1.pos j.val hjlo (by omega)
      · have hs' : side.val ≠ 0 := fun h => hs (Std.IScalar.eq_of_val_eq (by rw [h]; simp))
        rw [if_neg hs]
        rw [if_neg hs'] at hj0
        refine WP.spec_mono (pp_spec s1 li (by omega)) ?_
        intro b hb
        rw [hb, hj0]; exact hL1.pos li.val (by omega) (by omega)
    refine WP.spec_bind hbase ?_
    intro base hb
    refine WP.spec_bind (lib_find_spec key) ?_
    intro i3 _
    have a := inv.added
    have hn := a.nobs_le
    have hn' := a.nn_le
    refine WP.spec_bind (lib_obs_from_spec hw base key t (idx w j0) mm (idx_lt w hw0 _) hb hm6' hkeyv _ i3 rfl s1 nn1
      hL1 (by rw [a.pend_len]; exact ht) (by rw [a.obs_len]; exact hobs) (by omega) (by omega)) ?_
    rintro ⟨⟨o, n2⟩, s2⟩ ⟨ho, had⟩
    simp only [Std.uncurry_apply_pair, WP.spec_ok]
    exact ⟨ho, a.trans had⟩
  refine WP.spec_bind hcall ?_
  rintro ⟨s2, ok2, nn2⟩ ⟨hok2, had2⟩
  simp only [Std.uncurry_apply_pair]
  dsimp only at hok2 had2
  step as ⟨m1, hm1⟩
  have hm1v : m1.val = ((mm + 1 : Nat) : Int) := by push_cast; omega
  have hp2n : p2.val = (if side.val = 0 then 6 ^ mm else 1 : Nat) := by
    rw [hp2]; split <;> simp
  refine ⟨⟨codeL (arc w (idx w j0) mm), if side.val = 0 then 6 ^ mm else 1, mm + 1, hc2, hp2n, hm1v,
    by simpa using hc2lt, ?_, had2, hok2, by omega, fun hs _ => ?_, fun hs _ => ?_⟩, ?_⟩
  · rw [Nat.add_sub_cancel]
    split
    · exact le_refl _
    · exact Nat.one_le_pow _ _ (by omega)
  · rw [if_pos hs] at hjv hj0 ⊢
    refine ⟨fun _ => ?_, rfl, fun _ => by push_cast; omega, ?_⟩
    · by_cases h2 : 2 ≤ mm
      · exact (inv.head hs rfl).1 h2
      · omega
    · rw [Nat.add_sub_cancel, show li.val - ((mm + 1 : Nat) : Int) + 2 = j0 by push_cast; omega]
  · rw [if_neg hs] at hjv hj0 ⊢
    refine ⟨fun _ => by omega, rfl, fun _ => by push_cast; omega, ?_⟩
    rw [Nat.add_sub_cancel, hj0]
  · simp only [if_true]
    omega

/-! ## Soundness of the pending list -/

/-- the sites of a Rust obligation as a list, the form of `L42.St.pend` -/
def siteList (ob : u2rs.search.Ob) : List Nat := (List.range ob.cnt.val).map fun u => (ob.site.val[u]!).val.toNat

theorem siteList_siteOf (ob : u2rs.search.Ob) (h : ObWF ob) : ∀ x ∈ siteList ob, siteOf ob x := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  have hu' := List.mem_range.1 hu
  exact ⟨u, hu', (Int.toNat_of_nonneg (h.site_ok u hu').1).symm⟩

/-- after `upd_lib` the pending list is still the image of a sound L42 pending list: the old L42 obligations `P`
and new ones `Q`, each with a site in the gap (the `pend` clause of `L42.SP.Good`) -/
theorem Added.pendRel {w : List Nat} {H T : Nat} {s s' : Srch} {t nn nn' : Nat} (a : Added w H T s s' t nn nn')
    (P : List (List Nat)) (hP : PendRel s.obs s.pend t nn P) (hold : ∀ k < nn, pent s.pend t k < s.nobs.val)
    (hPg : ∀ ob ∈ P, ∃ x ∈ ob, L42.SP.Gap w H T x) :
    ∃ Q : List (List Nat), PendRel s'.obs s'.pend t nn' (P ++ Q) ∧ (∀ k < nn', pent s'.pend t k < s'.nobs.val) ∧
      ∀ ob ∈ P ++ Q, ∃ x ∈ ob, L42.SP.Gap w H T x := by
  refine ⟨(List.range (nn' - nn)).map
    (fun d => siteList (s'.obs.val[(pent s'.pend t (nn + d)).toNat]!)), ?_, ?_, ?_⟩
  · intro k hk
    by_cases h : k < nn
    · obtain ⟨h0, hl, hwf, ob, hob, hs⟩ := hP k h
      have hlt := hold k h
      have e := a.row_old k h
      rw [e]
      have hl' : (pent s.pend t k).toNat < s'.obs.val.length := by rw [a.obs_len]; exact hl
      have eo : s'.obs.val[(pent s.pend t k).toNat]'hl' = s.obs.val[(pent s.pend t k).toNat]'hl := by
        rw [← gb _ _ hl', ← gb _ _ hl]
        exact a.obs_old _ (by omega)
      exact ⟨h0, hl', by rw [eo]; exact hwf, ob, List.mem_append_left _ hob, by rw [eo]; exact hs⟩
    · obtain ⟨c1, c2, c3, c4⟩ := a.new k (by omega) hk
      rw [gb _ _ c3] at c4
      refine ⟨by omega, c3, c4.1, siteList (s'.obs.val[(pent s'.pend t k).toNat]!), ?_, ?_⟩
      · refine List.mem_append_right _ (List.mem_map.2 ⟨k - nn, List.mem_range.2 (by omega), ?_⟩)
        rw [show nn + (k - nn) = k by omega]
      · rw [gb _ _ c3]; exact siteList_siteOf _ c4.1
  · intro k hk
    by_cases h : k < nn
    · rw [a.row_old k h]
      have := hold k h
      have := a.nobs_le.1
      omega
    · exact (a.new k (by omega) hk).2.1
  · intro ob hob
    rcases List.mem_append.1 hob with h | h
    · exact hPg ob h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      have hd' := List.mem_range.1 hd
      obtain ⟨_, _, _, hn⟩ := a.new (nn + d) (by omega) (by omega)
      obtain ⟨hwf, p, hp1, hp2, u, hu, hue⟩ := hn
      refine ⟨Pv w p, List.mem_map.2 ⟨u, List.mem_range.2 hu, ?_⟩, p, hp1, hp2, rfl⟩
      rw [hue]; simp

end U2rs.Lib

#print axioms U2rs.Lib.upd_lib_spec
