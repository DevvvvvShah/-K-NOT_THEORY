import U2rs.Proofs.Geo
import U2rs.Proofs.Cheap
/-! # (c4) `child_ok` and `count_children` against `headCheap` / `tailCheap`

`child_ok` is the cheap test that `count_children` counts (side rule `-alt 4 -adapt 1`).  It has the same
tests as `step_prune`, but the normal-form test has no guard on `t` (the node has `H + T >= 2` letters) and the start
rule `step_start_ok` is inside `child_geom_ok`.  With `H >= 1` and `T >= 1` the start rule is vacuous, and
`child_ok` equals `headCheap` (side 0) or `tailCheap` with the stored letter `rv d` (side 1). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs

theorem nf_block0 {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N)
    (d : Std.I32) (hd : 0 ≤ d.val ∧ d.val < 6) (hH : 2 ≤ st.H + st.T) (hs : s.nh.val = st.H) :
    (do
      let i ← s.nh - 1#i32
      let i1 ← u2rs.search.Search.lt s i
      let i2 ← lift (i1 ^^^ 1#i32)
      if d = i2 then ok false
      else
        let i3 ← s.nh - 2#i32
        let i4 ← u2rs.search.Search.lt s i3
        let i5 ← lift (i4 ^^^ 1#i32)
        if d = i5 then ok false else ok true) ⦃
    ok1 => ok1 = !(decide (d.val.toNat = L42.rv st.backL[0]!) || decide (d.val.toNat = L42.rv st.backL[1]!)) ⦄ := by
  have hHT := h.hHT
  step as ⟨i, hi⟩
  let* ⟨a, ha, ha6⟩ ← lt_back h i 0 (by omega) (by omega)
  let* ⟨a1, ha1⟩ ← xor1_step a (by omega)
  rcases rv_cases st.backL[0]! with ⟨r0, m0⟩ | ⟨r0, m0⟩ <;> rcases rv_cases st.backL[1]! with ⟨r1, m1⟩ | ⟨r1, m1⟩ <;>
  (by_cases e1 : d = a1
   · rw [if_pos e1]
     step*
     generalize st.backL[0]! = x0 at *
     generalize st.backL[1]! = x1 at *
     have ea : a.val.toNat = x0 := by omega
     clear h
     rw [ea] at ha1
     refine bool_fin _ _ _ ?_ <;> constructor <;> intro hh <;>
       first
       | exact rfl
       | (exact absurd hh (by decide))
       | (exfalso; omega)
       | (have e := congrArg Std.IScalar.val ‹d = a1›; exfalso; omega)
       | (have e := congrArg Std.IScalar.val ‹d = b1›; exfalso; omega)
       | (intro hc; rcases hc with hc | hc
          · exact ‹¬d = a1› (IScalar.eq_of_val_eq (by omega))
          · exact ‹¬d = b1› (IScalar.eq_of_val_eq (by omega)))
   · rw [if_neg e1]
     step as ⟨j, hj⟩
     let* ⟨b, hb, hb6⟩ ← lt_back h j 1 (by omega) (by omega)
     let* ⟨b1, hb1⟩ ← xor1_step b (by omega)
     by_cases e2 : d = b1
     · rw [if_pos e2]
       step*
       generalize st.backL[0]! = x0 at *
       generalize st.backL[1]! = x1 at *
       have ea : a.val.toNat = x0 := by omega
       have eb : b.val.toNat = x1 := by omega
       clear h
       rw [ea] at ha1
       rw [eb] at hb1
       refine bool_fin _ _ _ ?_ <;> constructor <;> intro hh <;>
       first
       | exact rfl
       | (exact absurd hh (by decide))
       | (exfalso; omega)
       | (have e := congrArg Std.IScalar.val ‹d = a1›; exfalso; omega)
       | (have e := congrArg Std.IScalar.val ‹d = b1›; exfalso; omega)
       | (intro hc; rcases hc with hc | hc
          · exact ‹¬d = a1› (IScalar.eq_of_val_eq (by omega))
          · exact ‹¬d = b1› (IScalar.eq_of_val_eq (by omega)))
     · rw [if_neg e2]
       step*
       generalize st.backL[0]! = x0 at *
       generalize st.backL[1]! = x1 at *
       have ea : a.val.toNat = x0 := by omega
       have eb : b.val.toNat = x1 := by omega
       clear h
       rw [ea] at ha1
       rw [eb] at hb1
       refine bool_fin _ _ _ ?_ <;> constructor <;> intro hh <;>
       first
       | exact rfl
       | (exact absurd hh (by decide))
       | (exfalso; omega)
       | (have e := congrArg Std.IScalar.val ‹d = a1›; exfalso; omega)
       | (have e := congrArg Std.IScalar.val ‹d = b1›; exfalso; omega)
       | (intro hc; rcases hc with hc | hc
          · exact ‹¬d = a1› (IScalar.eq_of_val_eq (by omega))
          · exact ‹¬d = b1› (IScalar.eq_of_val_eq (by omega))))

theorem nf_block1 {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N)
    (e : Std.I32) (hd : 0 ≤ e.val ∧ e.val < 6) (hH : 2 ≤ st.H + st.T) (hs : s.nt.val = st.T) :
    (do
      let i ← -. s.nt
      let i1 ← u2rs.search.Search.lt s i
      let i2 ← lift (i1 ^^^ 1#i32)
      if e = i2 then ok false
      else
        let i3 ← i + 1#i32
        let i4 ← u2rs.search.Search.lt s i3
        let i5 ← lift (i4 ^^^ 1#i32)
        if e = i5 then ok false else ok true) ⦃
    ok1 => ok1 = !(decide (e.val.toNat = L42.rv st.fwdL[0]!) || decide (e.val.toNat = L42.rv st.fwdL[1]!)) ⦄ := by
  have hHT := h.hHT
  step as ⟨i, hi⟩
  let* ⟨a, ha, ha6⟩ ← lt_fwd h i 0 (by omega) (by omega)
  let* ⟨a1, ha1⟩ ← xor1_step a (by omega)
  rcases rv_cases st.fwdL[0]! with ⟨r0, m0⟩ | ⟨r0, m0⟩ <;> rcases rv_cases st.fwdL[1]! with ⟨r1, m1⟩ | ⟨r1, m1⟩ <;>
  (by_cases e1 : e = a1
   · rw [if_pos e1]
     step*
     generalize st.fwdL[0]! = x0 at *
     generalize st.fwdL[1]! = x1 at *
     have ea : a.val.toNat = x0 := by omega
     clear h
     rw [ea] at ha1
     refine bool_fin _ _ _ ?_ <;> constructor <;> intro hh <;>
       first
       | exact rfl
       | (exact absurd hh (by decide))
       | (exfalso; omega)
       | (have e := congrArg Std.IScalar.val ‹e = a1›; exfalso; omega)
       | (have e := congrArg Std.IScalar.val ‹e = b1›; exfalso; omega)
       | (intro hc; rcases hc with hc | hc
          · exact ‹¬e = a1› (IScalar.eq_of_val_eq (by omega))
          · exact ‹¬e = b1› (IScalar.eq_of_val_eq (by omega)))
   · rw [if_neg e1]
     step as ⟨j, hj⟩
     let* ⟨b, hb, hb6⟩ ← lt_fwd h j 1 (by omega) (by omega)
     let* ⟨b1, hb1⟩ ← xor1_step b (by omega)
     by_cases e2 : e = b1
     · rw [if_pos e2]
       step*
       generalize st.fwdL[0]! = x0 at *
       generalize st.fwdL[1]! = x1 at *
       have ea : a.val.toNat = x0 := by omega
       have eb : b.val.toNat = x1 := by omega
       clear h
       rw [ea] at ha1
       rw [eb] at hb1
       refine bool_fin _ _ _ ?_ <;> constructor <;> intro hh <;>
       first
       | exact rfl
       | (exact absurd hh (by decide))
       | (exfalso; omega)
       | (have e := congrArg Std.IScalar.val ‹e = a1›; exfalso; omega)
       | (have e := congrArg Std.IScalar.val ‹e = b1›; exfalso; omega)
       | (intro hc; rcases hc with hc | hc
          · exact ‹¬e = a1› (IScalar.eq_of_val_eq (by omega))
          · exact ‹¬e = b1› (IScalar.eq_of_val_eq (by omega)))
     · rw [if_neg e2]
       step*
       generalize st.fwdL[0]! = x0 at *
       generalize st.fwdL[1]! = x1 at *
       have ea : a.val.toNat = x0 := by omega
       have eb : b.val.toNat = x1 := by omega
       clear h
       rw [ea] at ha1
       rw [eb] at hb1
       refine bool_fin _ _ _ ?_ <;> constructor <;> intro hh <;>
       first
       | exact rfl
       | (exact absurd hh (by decide))
       | (exfalso; omega)
       | (have e := congrArg Std.IScalar.val ‹e = a1›; exfalso; omega)
       | (have e := congrArg Std.IScalar.val ‹e = b1›; exfalso; omega)
       | (intro hc; rcases hc with hc | hc
          · exact ‹¬e = a1› (IScalar.eq_of_val_eq (by omega))
          · exact ‹¬e = b1› (IScalar.eq_of_val_eq (by omega))))

theorem axis_rv (d : Nat) : Lean42.Spec.axis (L42.rv d) = Lean42.Spec.axis d := by
  unfold Lean42.Spec.axis L42.rv; split <;> omega

def cheapOf (occ : Array Bool) (N : Nat) (st : L42.St) (side d R : Nat) : Bool :=
  if side = 0 then L42.headCheap occ N st d R else L42.tailCheap occ N st (L42.rv d) R

theorem startOkL_true (st : L42.St) (side e : Nat) (h1 : 1 ≤ st.H) (h2 : 1 ≤ st.T) : startOkL st side e = true := by
  unfold startOkL; split <;> simp <;> omega

theorem child_ok_spec {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N) (hI : Inv s)
    (side d r : Std.I32) (hside : side.val = 0 ∨ side.val = 1) (hd : 0 ≤ d.val ∧ d.val < 6)
    (hr2 : 2 ≤ r.val) (hr : r.val + (st.H + st.T) = N) (hN : N ≤ maxN%) (h1 : 1 ≤ st.H) (h2 : 1 ≤ st.T) :
    u2rs.search.Search.child_ok s side d r
      ⦃ b => b = cheapOf occ N st side.val.toNat d.val.toNat r.val.toNat ⦄ := by
  unfold u2rs.search.Search.child_ok
  have hH := h.hH
  have hT := h.hT
  have hHT := h.hHT
  rcases hside with hs | hs
  · have hs' : side = 0#i32 := by scalar_tac
    subst hs'
    simp only [show (0#i32 = 1#i32) = False by decide, ite_false, ite_true]
    first | simp only [bind_tc_eq, bind_ok] | skip
    refine WP.spec_bind (nf_block0 h d hd (by omega) hH) ?_
    intro ok1 hok1
    have hlen := lside_len h 0
    rw [lside0] at hlen
    have hnf : ok1 = !(decide (d.val.toNat = L42.rv (st.backL.headD 7)) || decide (d.val.toNat = L42.rv (st.backL.getD 1 7))) := by
      rw [hok1, headD7 _ (by omega), getD7_eq _ 1 (by omega)]
    have hn := hI.n_rng
    have hNn : s.c.n.val.toNat = N := by have := h.hN; omega
    have hr1 : r != 1#i32 := by
      have : r ≠ 1#i32 := fun e => by have := congrArg Std.IScalar.val e; simp at this; omega
      simpa using this
    have hc0 := hI.cnt_rng 0 (by simp)
    have hc1 := hI.cnt_rng 1 (by simp)
    have hc2 := hI.cnt_rng 2 (by simp)
    have hx := h.cx; have hy := h.cy; have hz := h.cz
    have e0 : s.cnt.val[0]! = s.cnt.val[0] := gb _ _ (by simp)
    have e1 : s.cnt.val[1]! = s.cnt.val[1] := gb _ _ (by simp)
    have e2 : s.cnt.val[2]! = s.cnt.val[2] := gb _ _ (by simp)
    have hcx : st.c.x ≤ 1000 := by rw [e0] at hx; omega
    have hcy : st.c.y ≤ 1000 := by rw [e1] at hy; omega
    have hcz : st.c.z ≤ 1000 := by rw [e2] at hz; omega
    have hcheap : cheapOf occ N st (0#i32 : Std.I32).val.toNat d.val.toNat r.val.toNat
        = (!(decide (d.val.toNat = L42.rv (st.backL.headD 7)) || decide (d.val.toNat = L42.rv (st.backL.getD 1 7))) &&
          geoL occ st 0 d.val.toNat r.val.toNat &&
          L42.cntOk N (r.val.toNat - 1) (st.c.inc (Lean42.Spec.axis d.val.toNat))) := by
      unfold cheapOf L42.headCheap geoL
      simp [Bool.and_assoc]
    rw [hcheap, ← hnf]
    by_cases hk : ok1 = true
    · rw [if_pos hk, if_pos (by simpa using hr1)]
      refine WP.spec_bind (child_geom_ok_spec h hI 0#i32 d r (Or.inl (by simp)) hd (by omega) hr (by omega)) ?_
      intro ok2 hok2
      have h0 : (0#i32 : Std.I32).val.toNat = 0 := by simp
      rw [h0] at hok2
      have hst := startOkL_true st 0 (eOf 0 d.val.toNat) h1 h2
      rw [hst, Bool.and_true] at hok2
      by_cases hk2 : ok2 = true
      · rw [if_pos hk2]
        refine WP.spec_mono (child_count_ok_spec s d r st.c hd ⟨by omega, by omega⟩ hx hy hz hcx hcy hcz hn) ?_
        intro b hb
        rw [hb, hNn, hk, hok2] at *
        simp_all
      · rw [if_neg hk2]
        have : ok2 = false := by simpa using hk2
        simp [this] at hok2 ⊢
        simp [hk, hok2]
    · rw [if_neg hk]
      have : ok1 = false := by simpa using hk
      simp [this]
  · have hs' : side = 1#i32 := by scalar_tac
    subst hs'
    simp only [show (1#i32 = 0#i32) = False by decide, ite_false, ite_true, bind_ok, bind_tc_ok]
    have hev : (d ^^^ 1#i32).val = (L42.rv d.val.toNat : Int) := xor1_rv d (by omega) (by omega)
    have hrv6 : L42.rv d.val.toNat < 6 := by unfold L42.rv; split <;> omega
    refine WP.spec_bind (nf_block1 h (d ^^^ 1#i32) ⟨by omega, by omega⟩ (by omega) hT) ?_
    intro ok1 hok1
    have hlen := lside_len h 1
    rw [lside1] at hlen
    have hnf : ok1 = !(decide (L42.rv d.val.toNat = L42.rv (st.fwdL.headD 7)) || decide (L42.rv d.val.toNat = L42.rv (st.fwdL.getD 1 7))) := by
      rw [hok1, headD7 _ (by omega), getD7_eq _ 1 (by omega), hev]; simp
    have hn := hI.n_rng
    have hNn : s.c.n.val.toNat = N := by have := h.hN; omega
    have hr1 : r != 1#i32 := by
      have : r ≠ 1#i32 := fun e => by have := congrArg Std.IScalar.val e; simp at this; omega
      simpa using this
    have hc0 := hI.cnt_rng 0 (by simp)
    have hc1 := hI.cnt_rng 1 (by simp)
    have hc2 := hI.cnt_rng 2 (by simp)
    have hx := h.cx; have hy := h.cy; have hz := h.cz
    have e0 : s.cnt.val[0]! = s.cnt.val[0] := gb _ _ (by simp)
    have e1 : s.cnt.val[1]! = s.cnt.val[1] := gb _ _ (by simp)
    have e2 : s.cnt.val[2]! = s.cnt.val[2] := gb _ _ (by simp)
    have hcx : st.c.x ≤ 1000 := by rw [e0] at hx; omega
    have hcy : st.c.y ≤ 1000 := by rw [e1] at hy; omega
    have hcz : st.c.z ≤ 1000 := by rw [e2] at hz; omega
    have hcheap : cheapOf occ N st (1#i32 : Std.I32).val.toNat d.val.toNat r.val.toNat
        = (!(decide (L42.rv d.val.toNat = L42.rv (st.fwdL.headD 7)) || decide (L42.rv d.val.toNat = L42.rv (st.fwdL.getD 1 7))) &&
          geoL occ st 1 d.val.toNat r.val.toNat &&
          L42.cntOk N (r.val.toNat - 1) (st.c.inc (Lean42.Spec.axis d.val.toNat))) := by
      unfold cheapOf L42.tailCheap geoL
      simp [L42.back, rv_rv, axis_rv, mdist_comm, Bool.and_assoc]
    rw [hcheap, ← hnf]
    by_cases hk : ok1 = true
    · rw [if_pos hk, if_pos (by simpa using hr1)]
      refine WP.spec_bind (child_geom_ok_spec h hI 1#i32 d r (Or.inr (by simp)) hd (by omega) hr (by omega)) ?_
      intro ok2 hok2
      have h0 : (1#i32 : Std.I32).val.toNat = 1 := by simp
      rw [h0] at hok2
      have hst := startOkL_true st 1 (eOf 1 d.val.toNat) h1 h2
      rw [hst, Bool.and_true] at hok2
      by_cases hk2 : ok2 = true
      · rw [if_pos hk2]
        refine WP.spec_mono (child_count_ok_spec s d r st.c hd ⟨by omega, by omega⟩ hx hy hz hcx hcy hcz hn) ?_
        intro b hb
        rw [hb, hNn, hk, hok2] at *
        simp_all
      · rw [if_neg hk2]
        have : ok2 = false := by simpa using hk2
        simp [this] at hok2 ⊢
        simp [hk, hok2]
    · rw [if_neg hk]
      have : ok1 = false := by simpa using hk
      simp [this]

/-- The number of children `count_children` counts equals the number of letters `d < 6` for which `child_ok`
holds; for the loop over `d = 0, ..., 5`. -/
theorem count_children_spec {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N) (hI : Inv s)
    (side r : Std.I32) (hside : side.val = 0 ∨ side.val = 1)
    (hr2 : 2 ≤ r.val) (hr : r.val + (st.H + st.T) = N) (hN : N ≤ maxN%) (h1 : 1 ≤ st.H) (h2 : 1 ≤ st.T) :
    u2rs.search.Search.count_children s side r
      ⦃ c => c.val = ((List.range 6).countP fun d => cheapOf occ N st side.val.toNat d r.val.toNat : Nat) ⦄ := by
  unfold u2rs.search.Search.count_children u2rs.search.Search.count_children_loop
  apply loop.spec_decr_nat (fun p => (6 - p.2.val).toNat)
    (fun p => 0 ≤ p.1.val ∧ p.2.val ≤ 6 ∧ 0 ≤ p.2.val ∧
      p.1.val.toNat = (List.range p.2.val.toNat).countP fun d => cheapOf occ N st side.val.toNat d r.val.toNat)
  · rintro ⟨c, d⟩ ⟨hc0, hd6, hd0, hc⟩
    simp only at hc0 hd6 hd0 hc ⊢
    unfold u2rs.search.Search.count_children_loop.body
    by_cases hd : d < 6#i32
    · simp only [hd, ite_true]
      have hd' : d.val < 6 := by scalar_tac
      let* ⟨b, hb⟩ ← child_ok_spec h hI side d r hside ⟨hd0, hd'⟩ hr2 hr hN h1 h2
      have hcb : c.val ≤ 6 := by
        have := List.countP_le_length (p := fun d => cheapOf occ N st side.val.toNat d r.val.toNat) (l := List.range d.val.toNat)
        simp only [List.length_range] at this
        omega
      have hrng : List.range (d.val.toNat + 1) = List.range d.val.toNat ++ [d.val.toNat] := List.range_succ
      have hcc : (List.range (d.val.toNat + 1)).countP (fun d => cheapOf occ N st side.val.toNat d r.val.toNat)
          = (List.range d.val.toNat).countP (fun d => cheapOf occ N st side.val.toNat d r.val.toNat)
            + (if b = true then 1 else 0) := by
        rw [hrng, List.countP_append]
        simp only [List.countP_cons, List.countP_nil, ← hb]
        cases b <;> simp
      by_cases hbt : b = true
      · rw [if_pos hbt]
        step as ⟨c1, hc1⟩
        step as ⟨d1, hd1⟩
        try simp only [WP.spec_ok]
        refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        have : d1.val.toNat = d.val.toNat + 1 := by scalar_tac
        rw [this, hcc, if_pos hbt, ← hc]; scalar_tac
      · rw [if_neg hbt]
        try simp only [bind_ok]
        step as ⟨d1, hd1⟩
        try simp only [WP.spec_ok]
        refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        have : d1.val.toNat = d.val.toNat + 1 := by scalar_tac
        rw [this, hcc, if_neg hbt, ← hc]; simp
    · simp only [hd, ite_false]
      have : d.val = 6 := by scalar_tac
      have h6 : d.val.toNat = 6 := by omega
      rw [h6] at hc
      simp only [WP.spec_ok]
      omega
  · simp

/-- `rv` permutes `0..5`, so counting `tailCheap (rv d)` over `d` is counting `tailCheap e` over `e`. -/
theorem countP_rv (f : Nat → Bool) :
    (List.range 6).countP (fun d => f (L42.rv d)) = (List.range 6).countP f := by
  simp only [List.range_succ, List.range_zero, List.nil_append]
  simp only [List.countP_append, List.countP_cons, List.countP_nil, L42.rv]
  norm_num
  cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> simp

/-- `count_children` returns the counts `c0` (side 0) and `c1` (side 1) used by `chooseSide` in L42. -/
theorem count_children_L42 {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N) (hI : Inv s)
    (side r : Std.I32) (hside : side.val = 0 ∨ side.val = 1)
    (hr2 : 2 ≤ r.val) (hr : r.val + (st.H + st.T) = N) (hN : N ≤ maxN%) (h1 : 1 ≤ st.H) (h2 : 1 ≤ st.T) :
    u2rs.search.Search.count_children s side r
      ⦃ c => c.val = (if side.val = 0
          then (([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ N st d r.val.toNat : Nat) : Int)
          else (([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ N st d r.val.toNat : Nat) : Int)) ⦄ := by
  refine WP.spec_mono (count_children_spec h hI side r hside hr2 hr hN h1 h2) ?_
  intro c hc
  rw [hc]
  rcases hside with hs | hs
  · have h0 : side.val.toNat = 0 := by omega
    rw [h0, if_pos hs]
    simp [cheapOf, List.range_succ]
  · have h0 : side.val.toNat = 1 := by omega
    rw [h0, if_neg (by omega)]
    have := countP_rv (fun e => L42.tailCheap occ N st e r.val.toNat)
    simp only [cheapOf, if_neg (show ¬ (1 = 0) by decide)]
    rw [this]; simp [List.range_succ]

end U2rs
