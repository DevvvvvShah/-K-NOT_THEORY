import U2rs.Proofs.Travel.Common
/-! # `-pre1`: `pre1_ok` never cuts the node of a representative word -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP U2rs.Aot

namespace U2rs.Travel

private local instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Array.repeat 3#usize 0#i32, Array.repeat 3#usize 0#u64, Array.repeat 56#usize 0#i32⟩⟩

/-- `v` is a level of axis `q` of the walk of the gap, ends included -/
def GapLevel (w : List Nat) (H T q : Nat) (v : Int) : Prop :=
  ∃ t, H ≤ t ∧ t ≤ w.length - T ∧ crd q (vtx w t) = v

/-- what `pre1_ok` reads of the pending list `li`: the coordinates `c1` of the one-site obligations, and, for
the tau ray obligation, its `y` and `z` coordinates, are levels of the gap -/
structure PreOK (s : Srch) (w : List Nat) (H T : Nat) (li np : Std.Usize) : Prop where
  hli : li.val < s.pend.val.length
  hnp : np.val ≤ 224
  hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val
  hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length
  single : ∀ k < np.val, (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val = 1 →
    ∀ q < 3, GapLevel w H T q ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).c1.val[q]!).val
  ray : ∀ k < np.val, s.c.tauax = true → (s.pend.val[li.val]!).val[k]! = s.rayidx →
    ∀ q < 3, q ≠ 0 → GapLevel w H T q ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).c1.val[q]!).val

theorem widen1_spec (lo hi c : Std.I32) :
    u2rs.search.widen1 lo hi c ⦃ r => r.1.val = min lo.val c.val ∧ r.2.val = max hi.val c.val ⦄ := by
  unfold u2rs.search.widen1
  by_cases h1 : c < lo <;> by_cases h2 : c > hi <;> simp only [h1, h2, ite_true, ite_false, bind_ok, WP.spec_ok] <;>
    exact ⟨by scalar_tac, by scalar_tac⟩

theorem ob_c1_spec (s : Srch) (o q : Std.Usize) (ho : o.val < s.obs.val.length) (hq : q.val < 3) :
    u2rs.search.Search.ob_c1 s o q ⦃ r => r = (s.obs.val[o.val]!).c1.val[q.val]! ⦄ := by
  unfold u2rs.search.Search.ob_c1
  simp only [alloc.vec.Vec.index_slice_index]
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec s.obs o (by simpa [alloc.vec.Vec.length] using ho))
  intro ob hob
  apply WP.spec_mono (Array.index_usize_spec ob.c1 q (by have := ob.c1.property; scalar_tac))
  intro r hr
  have l : ob.c1.val.length = 3 := ob.c1.property
  have e : s.obs.val[o.val]! = ob := by rw [U2rs.gb _ _ ho, hob]
  rw [e, hr, U2rs.gb _ _ (by omega)]

theorem ob_cnt_spec (s : Srch) (o : Std.Usize) (ho : o.val < s.obs.val.length) :
    u2rs.search.Search.ob_cnt s o ⦃ r => r = (s.obs.val[o.val]!).cnt ⦄ := by
  unfold u2rs.search.Search.ob_cnt
  simp only [alloc.vec.Vec.index_slice_index]
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec s.obs o (by simpa [alloc.vec.Vec.length] using ho))
  intro ob hob
  rw [WP.spec_ok, U2rs.gb _ _ ho, hob]

/-- one `widen1` step on axis `j` of the box `(lo, hi)` -/
def BoxOK (w : List Nat) (H T : Nat) (ct : Array Std.I32 3#usize) (lo hi : Array Std.I32 3#usize) : Prop :=
  ∀ q < 3, GapLevel w H T q (lo.val[q]!).val ∧ GapLevel w H T q (hi.val[q]!).val ∧
    (lo.val[q]!).val ≤ (ct.val[q]!).val ∧ (ct.val[q]!).val ≤ (hi.val[q]!).val

theorem widen_axis (w : List Nat) (H T : Nat) (ct lo hi : Array Std.I32 3#usize) (j : Std.Usize) (hj : j.val < 3)
    (c : Std.I32) (hc : GapLevel w H T j.val c.val) (hb : BoxOK w H T ct lo hi) :
    (do
      let a ← Array.index_usize lo j
      let b ← Array.index_usize hi j
      let (x, y) ← u2rs.search.widen1 a b c
      let lo' ← Array.update lo j x
      let hi' ← Array.update hi j y
      ok (lo', hi')) ⦃ r => BoxOK w H T ct r.1 r.2 ⦄ := by
  have ll : lo.val.length = 3 := lo.property
  have lh : hi.val.length = 3 := hi.property
  apply WP.spec_bind (Array.index_usize_spec lo j (by scalar_tac))
  intro a ha
  apply WP.spec_bind (Array.index_usize_spec hi j (by scalar_tac))
  intro b hb'
  apply WP.spec_bind (widen1_spec a b c)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only at hx hy ⊢
  apply WP.spec_bind (Array.update_spec lo j x (by scalar_tac))
  intro lo' hlo'
  apply WP.spec_bind (Array.update_spec hi j y (by scalar_tac))
  intro hi' hhi'
  rw [WP.spec_ok]
  intro q hq
  have hbj := hb j.val hj
  have ea : a = lo.val[j.val]! := by rw [ha, U2rs.gb _ _ (by omega)]
  have eb : b = hi.val[j.val]! := by rw [hb', U2rs.gb _ _ (by omega)]
  dsimp only
  have elo : lo'.val[q]! = if q = j.val then x else lo.val[q]! := by
    rw [hlo', Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
  have ehi : hi'.val[q]! = if q = j.val then y else hi.val[q]! := by
    rw [hhi', Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
  rw [elo, ehi]
  by_cases h : q = j.val
  · subst h
    simp only [ite_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx, ea]
      rcases le_total (lo.val[j.val]!).val c.val with h | h
      · rw [min_eq_left h]; exact hbj.1
      · rw [min_eq_right h]; exact hc
    · rw [hy, eb]
      rcases le_total (hi.val[j.val]!).val c.val with h | h
      · rw [max_eq_right h]; exact hc
      · rw [max_eq_left h]; exact hbj.2.1
    · rw [hx, ea]; exact le_trans (min_le_left _ _) hbj.2.2.1
    · rw [hy, eb]; exact le_trans hbj.2.2.2 (le_max_left _ _)
  · simp only [h, ite_false]
    exact hb q hq

theorem pre1_ok_spec (s : Srch) (w : List Nat) (H T : Nat) (li np : Std.Usize) (hN : TNode s w H T)
    (hp : PreOK s w H T li np)
    (hcdef : s.c.aotc = true → ∀ q < 3, (s.cdef.val[q]!).val ≤ gq w H T q) :
    u2rs.search.Search.pre1_ok s li np ⦃ r => r = true ⦄ := by
  unfold u2rs.search.Search.pre1_ok
  have hhd := hN.hd0
  have htl := hN.tl0
  have hgap := hN.gap
  have h48 := hN.lenMax
  step with Geometry.cx_spec s.hd hhd.1 as ⟨i, hi⟩
  step with Geometry.cy_spec s.hd hhd.1 as ⟨i1, hi1⟩
  step with Geometry.cz_spec s.hd hhd.1 hhd.2 as ⟨i2, hi2⟩
  step with Geometry.cx_spec s.tl htl.1 as ⟨i3, hi3⟩
  step with Geometry.cy_spec s.tl htl.1 as ⟨i4, hi4⟩
  step with Geometry.cz_spec s.tl htl.1 htl.2 as ⟨i5, hi5⟩
  set c0 := Array.make 3#usize [i, i1, i2] with hc0d
  set ct := Array.make 3#usize [i3, i4, i5] with hctd
  have hc0 : ∀ q < 3, (c0.val[q]!).val = crd q (vtx w H) := by
    intro q hq
    rw [← hN.axCoord_Pv (by omega : H ≤ w.length) hq, ← hN.hd_nat]
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
    · simp [c0, Array.make, axCoord, hi]
    · simp [c0, Array.make, axCoord, hi1]
    · simp [c0, Array.make, axCoord, hi2]
  have hct : ∀ q < 3, (ct.val[q]!).val = crd q (vtx w (w.length - T)) := by
    intro q hq
    rw [← hN.axCoord_Pv (by omega : w.length - T ≤ w.length) hq, ← hN.tl_nat]
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
    · simp [ct, Array.make, axCoord, hi3]
    · simp [ct, Array.make, axCoord, hi4]
    · simp [ct, Array.make, axCoord, hi5]
  have binit : BoxOK w H T ct ct ct := by
    intro q hq
    have : GapLevel w H T q (ct.val[q]!).val :=
      ⟨w.length - T, by omega, le_refl _, (hct q hq).symm⟩
    exact ⟨this, this, le_refl _, le_refl _⟩
  -- the first loop: the box of the obligations
  unfold u2rs.search.Search.pre1_ok_loop0
  apply WP.spec_bind (loop.spec_decr_nat (fun p => np.val - p.2.2.val)
      (fun p => p.2.2.val ≤ np.val ∧ BoxOK w H T ct p.1 p.2.1)
      (post := fun r : Array Std.I32 3#usize × Array Std.I32 3#usize => BoxOK w H T ct r.1 r.2)
      _ (ct, ct, 0#usize) ?body ⟨by simp, binit⟩)
  case body =>
    rintro ⟨lo, hi_, a⟩ ⟨ha, hbox⟩
    simp only at ha hbox ⊢
    unfold u2rs.search.Search.pre1_ok_loop0.body
    by_cases hlt : a < np
    · simp only [hlt, ite_true]
      have hk : a.val < np.val := by scalar_tac
      have hli : li.val < s.pend.val.length := hp.hli
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec s.pend li (by simpa [alloc.vec.Vec.length] using hli))
      intro row hrow
      have erow : s.pend.val[li.val]! = row := by rw [U2rs.gb _ _ hli, hrow]
      have lrow : row.val.length = 224 := row.property
      have hnp := hp.hnp
      have hka : a.val < row.val.length := by omega
      apply WP.spec_bind (Array.index_usize_spec row a (by scalar_tac))
      intro oi hoi
      have eoi : (s.pend.val[li.val]!).val[a.val]! = oi := by rw [erow, U2rs.gb _ _ hka, hoi]
      have h0 := hp.hoi0 _ hk
      have h1 := hp.hoi1 _ hk
      have hsg := hp.single _ hk
      have hray := hp.ray _ hk
      rw [eoi] at h0 h1 hsg hray
      apply WP.spec_bind (hcast_usize oi h0)
      intro i26 hi26'
      have hi26 : i26.val = oi.val.toNat := by omega
      have ho : i26.val < s.obs.val.length := by omega
      set ob := s.obs.val[oi.val.toNat]! with hob
      have hob' : s.obs.val[i26.val]! = ob := by rw [hi26]
      have lc : ob.c1.val.length = 3 := ob.c1.property
      have ecnt : ∀ o : Std.Usize, o.val = i26.val → u2rs.search.Search.ob_cnt s o = ok ob.cnt := by
        intro o e
        obtain ⟨r, hr, e'⟩ := wp_spec_to_exists (ob_cnt_spec s o (by omega))
        rw [hr, e', e, hob']
      have ec1 : ∀ (o q : Std.Usize), o.val = i26.val → q.val < 3 →
          u2rs.search.Search.ob_c1 s o q = ok (ob.c1.val[q.val]!) := by
        intro o q e hq
        obtain ⟨r, hr, e'⟩ := wp_spec_to_exists (ob_c1_spec s o q (by omega) hq)
        rw [hr, e', e, hob']
      rw [ecnt i26 rfl, bind_ok]
      set cnt := ob.cnt with hcnt
      refine WP.spec_bind (Pₘ := fun r => r = (s.c.tauax && decide (oi = s.rayidx))) ?_ ?_
      · cases s.c.tauax <;> simp
      intro ray hraye
      refine WP.spec_bind (Pₘ := fun q0 => q0 = if cnt = 1#usize then 0#i32 else if ray = true then 1#i32 else 3#i32)
        ?_ ?_
      · split
        · simp
        · split <;> simp
      intro q0 hq0
      apply WP.spec_bind (hcast_usize oi h0)
      intro i27 hi27'
      have hi27 : i27.val = oi.val.toNat := by omega
      rw [ec1 i27 0#usize (by omega) (by simp), bind_ok]
      set i28 := ob.c1.val[(0#usize).val]! with hi28
      apply WP.spec_bind (hcast_usize oi h0)
      intro i29 hi29'
      have hi29 : i29.val = oi.val.toNat := by omega
      rw [ec1 i29 1#usize (by omega) (by simp), bind_ok]
      set i30 := ob.c1.val[(1#usize).val]! with hi30
      apply WP.spec_bind (hcast_usize oi h0)
      intro i31 hi31'
      have hi31 : i31.val = oi.val.toNat := by omega
      rw [ec1 i31 2#usize (by omega) (by simp), bind_ok]
      set i32 := ob.c1.val[(2#usize).val]! with hi32
      set c1 := Array.make 3#usize [i28, i30, i32] with hc1d
      have hc1 : ∀ q < 3, c1.val[q]! = ob.c1.val[q]! := by
        intro q hq
        rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
        · simp [c1, Array.make, hi28]
        · simp [c1, Array.make, hi30]
        · simp [c1, Array.make, hi32]
      -- the levels read on the axes that are widened
      have hlev : ∀ q : Nat, q < 3 → ∀ k : Std.I32, k.val = (q : Int) → q0 ≤ k → GapLevel w H T q (ob.c1.val[q]!).val := by
        intro q hq k hk hle
        by_cases h1c : cnt = 1#usize
        · exact hsg (show cnt.val = 1 by rw [h1c]; simp) q hq
        · by_cases h2 : ray = true
          · rw [if_neg h1c, if_pos h2] at hq0
            rw [hraye, Bool.and_eq_true, decide_eq_true_eq] at h2
            refine hray h2.1 h2.2 q hq ?_
            have : (1#i32 : Std.I32).val ≤ k.val := by rw [← hq0]; scalar_tac
            have e1 : (1#i32 : Std.I32).val = 1 := rfl
            omega
          · rw [if_neg h1c, if_neg h2] at hq0
            have : (3#i32 : Std.I32).val ≤ k.val := by rw [← hq0]; scalar_tac
            have e1 : (3#i32 : Std.I32).val = 3 := rfl
            omega
      -- the three widenings
      have step3 : ∀ (lo0 hi0 : Array Std.I32 3#usize) (j : Std.Usize) (k : Std.I32), j.val < 3 →
          k.val = (j.val : Int) → BoxOK w H T ct lo0 hi0 →
          (if q0 ≤ k then (do
              let a ← Array.index_usize lo0 j
              let b ← Array.index_usize hi0 j
              let c ← Array.index_usize c1 j
              let (x, y) ← u2rs.search.widen1 a b c
              let lo' ← Array.update lo0 j x
              let hi' ← Array.update hi0 j y
              ok (lo', hi'))
            else ok (lo0, hi0)) ⦃ r => BoxOK w H T ct r.1 r.2 ⦄ := by
        intro lo0 hi0 j k hj hk hb
        split
        · rename_i hle
          have lc1 : c1.val.length = 3 := c1.property
          have e : Array.index_usize c1 j = ok (ob.c1.val[j.val]!) := by
            obtain ⟨r, hr, e'⟩ := wp_spec_to_exists (Array.index_usize_spec c1 j (by scalar_tac))
            rw [hr, e', ← U2rs.gb _ _ (by omega), hc1 _ hj]
          simp only [e, bind_ok]
          exact widen_axis w H T ct lo0 hi0 j hj _ (hlev j.val hj k hk hle) hb
        · simpa using hb
      refine WP.spec_bind (step3 lo hi_ 0#usize 0#i32 (by simp) (by simp) hbox) ?_
      rintro ⟨lo1, hi1'⟩ hb1
      dsimp only at hb1 ⊢
      refine WP.spec_bind (step3 lo1 hi1' 1#usize 1#i32 (by simp) (by simp) hb1) ?_
      rintro ⟨lo2, hi2'⟩ hb2
      dsimp only at hb2 ⊢
      refine WP.spec_bind (step3 lo2 hi2' 2#usize 2#i32 (by simp) (by simp) hb2) ?_
      rintro ⟨lo3, hi3'⟩ hb3
      dsimp only at hb3 ⊢
      apply WP.spec_bind (Std.Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      intro a' ha'
      rw [WP.spec_ok]
      dsimp only
      have h1u : (1#usize).val = 1 := by simp
      exact ⟨⟨by omega, hb3⟩, by omega⟩
    · simp only [hlt, ite_false, WP.spec_ok]
      exact hbox
  rintro ⟨lo, hi_⟩ hbox
  dsimp only at hbox ⊢
  unfold u2rs.search.Search.pre1_ok_loop1
  apply WP.spec_bind (loop.spec_decr_nat (fun p => 3 - p.2.val)
      (fun p => p.2.val ≤ 3 ∧ ∀ j < p.2.val,
        0 ≤ (p.1.val[j]!).val ∧ (p.1.val[j]!).val ≤ (countAxis j w : Int))
      (post := fun r : Array Std.I32 3#usize =>
        ∀ j < 3, 0 ≤ (r.val[j]!).val ∧ (r.val[j]!).val ≤ (countAxis j w : Int))
      _ (Array.repeat 3#usize 0#i32, 0#usize) ?body2 ⟨by simp, fun j hj => by simp at hj⟩)
  case body2 =>
    rintro ⟨l3, q⟩ ⟨hq3, hinv⟩
    simp only at hq3 hinv ⊢
    unfold u2rs.search.Search.pre1_ok_loop1.body
    by_cases hlt : q < 3#usize
    · simp only [hlt, ite_true]
      have hq : q.val < 3 := by scalar_tac
      have lc0 : c0.val.length = 3 := c0.property
      have lct : ct.val.length = 3 := ct.property
      have llo : lo.val.length = 3 := lo.property
      have lhi : hi_.val.length = 3 := hi_.property
      have lcd : s.cdef.val.length = 3 := s.cdef.property
      have lcn : s.cnt.val.length = 3 := s.cnt.property
      have ll3 : l3.val.length = 3 := l3.property
      have get : ∀ (a : Array Std.I32 3#usize), Array.index_usize a q = ok (a.val[q.val]!) := by
        intro a
        have la : a.val.length = 3 := a.property
        obtain ⟨r, hr, e'⟩ := wp_spec_to_exists (Array.index_usize_spec a q (by scalar_tac))
        rw [hr, e', ← U2rs.gb _ _ (by omega)]
      simp only [get, bind_ok]
      have hb := hbox q.val hq
      have bnd : ∀ t, t ≤ w.length → -30 ≤ crd q.val (vtx w t) ∧ crd q.val (vtx w t) ≤ 30 := by
        intro t ht
        have := hN.inB ht
        unfold InB at this
        unfold crd
        split
        · omega
        · split <;> omega
      have gl : ∀ v, GapLevel w H T q.val v → -30 ≤ v ∧ v ≤ 30 := by
        rintro v ⟨t, _, ht, rfl⟩
        exact bnd t (by omega)
      have blo := gl _ hb.1
      have bhi := gl _ hb.2.1
      have bc0 := bnd H (by omega)
      rw [← hc0 q.val hq] at bc0
      have bct := bnd (w.length - T) (by omega)
      rw [← hct q.val hq] at bct
      apply WP.spec_bind (imin_spec _ _)
      intro l hl
      apply WP.spec_bind (imax_spec _ _)
      intro h hh
      apply WP.spec_bind (trav_spec _ _ l h (by omega) (by omega) (by omega) (by omega))
      intro t ht
      have hlv : GapLevel w H T q.val l.val := by
        rw [hl]
        rcases le_total (lo.val[q.val]!).val (c0.val[q.val]!).val with e | e
        · rw [min_eq_left e]; exact hb.1
        · rw [min_eq_right e, hc0 _ hq]; exact ⟨H, le_refl _, by omega, rfl⟩
      have hhv : GapLevel w H T q.val h.val := by
        rw [hh]
        rcases le_total (hi_.val[q.val]!).val (c0.val[q.val]!).val with e | e
        · rw [max_eq_right e, hc0 _ hq]; exact ⟨H, le_refl _, by omega, rfl⟩
        · rw [max_eq_left e]; exact hb.2.1
      have htg : t.val ≤ gq w H T q.val := by
        have key := hN.trav_le_gap hq hlv hhv (by rw [← hc0 _ hq]; omega) (by rw [← hc0 _ hq]; omega)
          (by rw [← hct _ hq]; have := hb.2.2.1; omega) (by rw [← hct _ hq]; have := hb.2.2.2; omega)
        rw [ht, hc0 _ hq, hct _ hq]; exact key
      have ht0 : 0 ≤ t.val := by
        rw [ht]; have := hb.2.2; unfold L42.trav; omega
      refine WP.spec_bind (Pₘ := fun t1 => 0 ≤ t1.val ∧ t1.val ≤ gq w H T q.val) ?_ ?_
      · cases hac : s.c.aotc
        · simpa using ⟨ht0, htg⟩
        · simp only [ite_true]
          split
          · rename_i hc
            have : t.val < (s.cdef.val[q.val]!).val := by scalar_tac
            rw [WP.spec_ok]; exact ⟨by omega, hcdef hac _ hq⟩
          · rw [WP.spec_ok]; exact ⟨ht0, htg⟩
      intro t1 ⟨ht10, ht1g⟩
      have hcnt := hN.hcnt q.val hq
      have hsplit := countAxis_split w (Nat.le_of_lt hgap) q.val
      have hle := countAxis_le q.val w
      have hev := even_axis (w := w) (H := H) (T := T) (q := q.val) hN.surv hgap hq ht1g
      apply WP.spec_bind (IScalar.add_spec (x := s.cnt.val[q.val]!) (y := t1)
        (by unfold gq at ht1g; scalar_tac) (by unfold gq at ht1g; scalar_tac))
      intro i5 hi5'
      apply WP.spec_bind (IScalar.add_spec (x := i5) (y := 1#i32)
        (by unfold gq at ht1g; scalar_tac) (by unfold gq at ht1g; scalar_tac))
      intro i6 hi6'
      simp only [lift, bind_ok]
      apply WP.spec_bind (Array.update_spec l3 q _ (by scalar_tac))
      intro a2 ha2
      apply WP.spec_bind (Std.Usize.add_spec (x := q) (y := 1#usize) (by scalar_tac))
      intro q1 hq1
      rw [WP.spec_ok]
      dsimp only
      have h1u : (1#usize).val = 1 := by simp
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro j hj
      rw [ha2, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
      split
      · rename_i hjq
        subst hjq
        rw [evenUp_eq_and_not_one i5 i6 (by omega) hi6', hi5', hcnt]
        refine ⟨?_, hev⟩
        unfold L42.evenUp; omega
      · exact hinv j (by omega)
    · have hq_eq : q.val = 3 := by scalar_tac
      simp only [hlt, ite_false, WP.spec_ok]
      exact fun j hj => hinv j (by omega)
  intro l31 hl3
  have ll3 : l31.val.length = 3 := l31.property
  have get : ∀ (k : Std.Usize), k.val < 3 → Array.index_usize l31 k = ok (l31.val[k.val]!) := by
    intro k hk
    obtain ⟨r, hr, e'⟩ := wp_spec_to_exists (Array.index_usize_spec l31 k (by scalar_tac))
    rw [hr, e', ← U2rs.gb _ _ (by omega)]
  simp only [get 2#usize (by simp), get 1#usize (by simp), get 0#usize (by simp), bind_ok]
  have h0 := hl3 0 (by omega)
  have h1 := hl3 1 (by omega)
  have h2 := hl3 2 (by omega)
  have c0l := countAxis_le 0 w
  have c1l := countAxis_le 1 w
  have c2l := countAxis_le 2 w
  have acc := sorted_accepts hN.surv h0.2 h1.2 h2.2
  have v0 : (0#usize).val = 0 := by simp
  have v1 : (1#usize).val = 1 := by simp
  have v2 : (2#usize).val = 2 := by simp
  rw [v0, v1, v2]
  apply WP.spec_bind (imax_spec _ _)
  intro y hy
  apply WP.spec_bind (imax_spec _ _)
  intro x hx
  apply WP.spec_bind (IScalar.add_spec (x := x) (y := y) (by scalar_tac) (by scalar_tac))
  intro i2' hi2'
  apply WP.spec_bind (IScalar.add_spec (x := i2') (y := l31.val[2]!) (by scalar_tac) (by scalar_tac))
  intro i3' hi3'
  rw [WP.spec_ok]
  have hn := hN.hn
  unfold accTest at acc
  have : i3'.val ≤ s.c.n.val := by omega
  simpa using (show i3' ≤ s.c.n by scalar_tac)

end U2rs.Travel
