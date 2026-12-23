import U2rs.Proofs.WalkTables.BvTable
import U2rs.Proofs.WalkTablesPrep.Common

/-! # The helpers of `w_prep_bv`: proofs of the fields of `WPrepBvHelpers`

One lemma per helper, so that `WPrepBvHelpers` can be built without assuming it. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkTables

/-- `z >>> 4` is the division by 16 (it never fails) -/
theorem shr4_val (z r : Std.Usize) (h : z >>> 4#i32 = ok r) : r.val = z.val / 16 := by
  have hs : z >>> 4#i32 ⦃ y => y.val = z.val / 16 ⦄ := by
    have hbits : (4#i32).val.toNat < UScalarTy.Usize.numBits := by
      cases System.Platform.numBits_eq with
      | inl h => simp [UScalarTy.numBits, h]
      | inr h => simp [UScalarTy.numBits, h]
    step*
    all_goals first
      | scalar_tac
      | (try rw [Nat.shiftRight_eq_div_pow]; omega)
      | (cases System.Platform.numBits_eq with
         | inl h => rw [h]; scalar_tac
         | inr h => rw [h]; scalar_tac)
  exact ok_of_spec (P := fun y : Std.Usize => y.val = z.val / 16) hs h

/-- a successful `index_usize` was in range and returns the element -/
theorem idx_ok {α : Type} [Inhabited α] {n : Std.Usize} (a : Array α n) (i : Std.Usize) {x : α}
    (h : Array.index_usize a i = ok x) : i.val < n.val ∧ x = a.val[i.val]! := by
  have hn : a.val.length = n.val := a.property
  unfold Array.index_usize at h
  rw [Std.Array.getElem?_Usize_eq] at h
  by_cases hi : i.val < n.val
  · refine ⟨hi, ?_⟩
    rw [List.getElem?_eq_getElem (show i.val < a.val.length by omega)] at h
    simp only [ok.injEq] at h
    subst h
    exact (U2rs.gb _ _ (by omega)).symm
  · exfalso
    rw [List.getElem?_eq_none (show a.val.length ≤ i.val by omega)] at h
    simp at h

/-- a successful `update` was in range and is `set` -/
theorem upd_ok {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (v : α) {r : Array α n}
    (h : Array.update a i v = ok r) : i.val < n.val ∧ r = a.set i v := by
  have hn : a.val.length = n.val := a.property
  by_cases hi : i.val < n.val
  · refine ⟨hi, ?_⟩
    have hs := Aeneas.Std.Array.update_spec a i v (by show i.val < a.val.length; omega)
    rw [h] at hs
    exact (WP.spec_ok r).mp hs
  · exfalso
    unfold Array.update at h
    rw [Std.Array.getElem?_Usize_eq, List.getElem?_eq_none (show a.val.length ≤ i.val by omega)] at h
    simp at h

/-- a successful `index_mut_usize` was in range; the write-back is `set` -/
theorem idxmut_ok {α : Type} [Inhabited α] {n : Std.Usize} (a : Array α n) (i : Std.Usize) {x : α}
    {fb : α → Array α n} (h : Array.index_mut_usize a i = ok (x, fb)) :
    i.val < n.val ∧ x = a.val[i.val]! ∧ ∀ v, fb v = a.set i v := by
  unfold Array.index_mut_usize at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok h
  replace h := Aeneas.Std.Result.ok_injective h
  rw [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hb, hx⟩ := idx_ok a i hy
  refine ⟨hb, by rw [← h1]; exact hx, fun v => by rw [← h2]⟩

/-- writing one lane of a chunked table leaves every other lane alone -/
theorem set2_get_ne {α : Type} [Inhabited α] {n m : Std.Usize} (w : Array (Array α m) n)
    (i1 i2 : Std.Usize) (v : α) (hi1 : i1.val < n.val) (j : Nat) (hne : ¬ (j / 16 = i1.val ∧ j % 16 = i2.val)) :
    (((w.set i1 ((w.val[i1.val]!).set i2 v)).val[j / 16]!).val[j % 16]!) = (w.val[j / 16]!).val[j % 16]! := by
  have hn : w.val.length = n.val := w.property
  simp only [Std.Array.set_val_eq]
  by_cases hc : j / 16 = i1.val
  · rw [hc, U2rs.gs_self _ _ _ (by omega)]
    simp only [Std.Array.set_val_eq]
    rw [U2rs.gs_ne _ _ _ _ (fun e => hne ⟨hc, e⟩), ← hc]
  · rw [U2rs.gs_ne _ _ _ _ hc]

/-- one padding write (zero lane `i`) leaves every lane `j < i` of the chunked table alone -/
theorem pad_entry (w : Array (Array Std.I16 16#usize) 4#usize) (i i1 : Std.Usize) (hi1 : i1.val = i.val / 16)
    {a : Array Std.I16 16#usize} {bk : Array Std.I16 16#usize → Array (Array Std.I16 16#usize) 4#usize}
    {a1 : Array Std.I16 16#usize}
    (ha : Array.index_mut_usize w i1 = ok (a, bk)) (ha1 : Array.update a (i &&& 15#usize) 0#i16 = ok a1)
    (j : Nat) (hj : j ≠ i.val) :
    ((bk a1).val[j / 16]!).val[j % 16]! = (w.val[j / 16]!).val[j % 16]! := by
  obtain ⟨hb1, hx, hbk⟩ := idxmut_ok w i1 ha
  obtain ⟨hb2, ha1e⟩ := upd_ok a (i &&& 15#usize) 0#i16 ha1
  have hand : (i &&& 15#usize).val = i.val % 16 := usize_and_15_val i
  rw [hbk, ha1e, hx]
  apply set2_get_ne w i1 (i &&& 15#usize) 0#i16 hb1 j
  rintro ⟨h1, h2⟩
  rw [hand] at h2
  omega

theorem set2_get_eq {α : Type} [Inhabited α] {n m : Std.Usize} (w : Array (Array α m) n)
    (i1 i2 : Std.Usize) (v : α) (hi1 : i1.val < n.val) (hi2 : i2.val < m.val) :
    ((w.set i1 ((w.val[i1.val]!).set i2 v)).val[i1.val]!).val[i2.val]! = v := by
  have hn : w.val.length = n.val := w.property
  have hm : (w.val[i1.val]!).val.length = m.val := (w.val[i1.val]!).property
  simp only [Std.Array.set_val_eq]
  rw [U2rs.gs_self _ _ _ (by omega)]
  simp only [Std.Array.set_val_eq]
  exact U2rs.gs_self _ _ _ (by omega)

/-- the lane `prep_pad` writes reads back as zero -/
theorem pad_entry_self (w : Array (Array Std.I16 16#usize) 4#usize) (i i1 : Std.Usize) (hi1 : i1.val = i.val / 16)
    {a : Array Std.I16 16#usize} {bk : Array Std.I16 16#usize → Array (Array Std.I16 16#usize) 4#usize}
    {a1 : Array Std.I16 16#usize}
    (ha : Array.index_mut_usize w i1 = ok (a, bk)) (ha1 : Array.update a (i &&& 15#usize) 0#i16 = ok a1) :
    ((bk a1).val[i.val / 16]!).val[i.val % 16]! = 0#i16 := by
  obtain ⟨hb1, hx, hbk⟩ := idxmut_ok w i1 ha
  obtain ⟨hb2, ha1e⟩ := upd_ok a (i &&& 15#usize) 0#i16 ha1
  have hand : (i &&& 15#usize).val = i.val % 16 := usize_and_15_val i
  rw [hbk, ha1e, hx, ← hi1, ← hand]
  exact set2_get_eq w i1 (i &&& 15#usize) 0#i16 hb1 hb2

/-- **`prep_pad`**: zero-pads the unused lanes and touches nothing below `w_m` -/
theorem prep_pad_spec (s : Srch) (nv mp : Std.Usize) {s1 : Srch}
    (hok : u2rs.gw3.Search.prep_pad { s with gw := { s.gw with w_nv := nv } } s.gw.w_m mp = ok s1) :
    s1 = { s with gw := { s.gw with w_nv := nv, w_x := s1.gw.w_x, w_y := s1.gw.w_y, w_z := s1.gw.w_z } } ∧
    (∀ j < s.gw.w_m.val,
      (s1.gw.w_x.val[j / 16]!).val[j % 16]! = (s.gw.w_x.val[j / 16]!).val[j % 16]! ∧
      (s1.gw.w_y.val[j / 16]!).val[j % 16]! = (s.gw.w_y.val[j / 16]!).val[j % 16]! ∧
      (s1.gw.w_z.val[j / 16]!).val[j % 16]! = (s.gw.w_z.val[j / 16]!).val[j % 16]!) ∧
    (∀ j, s.gw.w_m.val ≤ j → j < mp.val →
      (s1.gw.w_x.val[j / 16]!).val[j % 16]! = 0#i16 ∧ (s1.gw.w_y.val[j / 16]!).val[j % 16]! = 0#i16 ∧
      (s1.gw.w_z.val[j / 16]!).val[j % 16]! = 0#i16) := by
  unfold u2rs.gw3.Search.prep_pad u2rs.gw3.Search.prep_pad_loop at hok
  refine U2rs.WalkTablesPrep.loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.prep_pad_loop.body mp p.1 p.2) (fun p => mp.val - p.2.val)
    (fun p => s.gw.w_m.val ≤ p.2.val ∧
      p.1 = { s with gw := { s.gw with w_nv := nv, w_x := p.1.gw.w_x, w_y := p.1.gw.w_y, w_z := p.1.gw.w_z } } ∧
      (∀ j < s.gw.w_m.val,
        (p.1.gw.w_x.val[j / 16]!).val[j % 16]! = (s.gw.w_x.val[j / 16]!).val[j % 16]! ∧
        (p.1.gw.w_y.val[j / 16]!).val[j % 16]! = (s.gw.w_y.val[j / 16]!).val[j % 16]! ∧
        (p.1.gw.w_z.val[j / 16]!).val[j % 16]! = (s.gw.w_z.val[j / 16]!).val[j % 16]!) ∧
      (∀ j, s.gw.w_m.val ≤ j → j < p.2.val →
        (p.1.gw.w_x.val[j / 16]!).val[j % 16]! = 0#i16 ∧ (p.1.gw.w_y.val[j / 16]!).val[j % 16]! = 0#i16 ∧
        (p.1.gw.w_z.val[j / 16]!).val[j % 16]! = 0#i16))
    (fun r => r = { s with gw := { s.gw with w_nv := nv, w_x := r.gw.w_x, w_y := r.gw.w_y, w_z := r.gw.w_z } } ∧
      (∀ j < s.gw.w_m.val,
        (r.gw.w_x.val[j / 16]!).val[j % 16]! = (s.gw.w_x.val[j / 16]!).val[j % 16]! ∧
        (r.gw.w_y.val[j / 16]!).val[j % 16]! = (s.gw.w_y.val[j / 16]!).val[j % 16]! ∧
        (r.gw.w_z.val[j / 16]!).val[j % 16]! = (s.gw.w_z.val[j / 16]!).val[j % 16]!) ∧
      (∀ j, s.gw.w_m.val ≤ j → j < mp.val →
        (r.gw.w_x.val[j / 16]!).val[j % 16]! = 0#i16 ∧ (r.gw.w_y.val[j / 16]!).val[j % 16]! = 0#i16 ∧
        (r.gw.w_z.val[j / 16]!).val[j % 16]! = 0#i16))
    ?_ ({ s with gw := { s.gw with w_nv := nv } }, s.gw.w_m) s1
    ⟨le_refl _, rfl, fun j _ => ⟨rfl, rfl, rfl⟩, fun j h1 h2 => absurd h2 (by show ¬ j < s.gw.w_m.val; omega)⟩ hok
  rintro ⟨sc, i⟩ cf ⟨hge, hsc, hent, hzero⟩ hbody
  dsimp only at hge hsc hent hzero hbody
  generalize sc.gw.w_x = vx at hsc hent hzero
  generalize sc.gw.w_y = vy at hsc hent hzero
  generalize sc.gw.w_z = vz at hsc hent hzero
  subst hsc
  unfold u2rs.gw3.Search.prep_pad_loop.body at hbody
  by_cases hlt : i < mp
  · simp only [hlt, ite_true] at hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨i1, hi1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨⟨a, bk⟩, ha, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a1, ha1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨⟨a2, bk1⟩, ha2, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a3, ha3, hbody⟩ := bind_eq_ok hbody
    obtain ⟨⟨a4, bk2⟩, ha4, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a5, ha5, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i5, hi5, hbody⟩ := bind_eq_ok hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    have hlt' : i.val < mp.val := hlt
    have hi1v : i1.val = i.val / 16 := shr4_val i i1 hi1
    have hi5v : i5.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize; rw [hi5] at this; exact this.2.1
    refine ⟨⟨?_, rfl, fun j hj => ?_, fun j h1 h2 => ?_⟩, ?_⟩
    · show s.gw.w_m.val ≤ i5.val
      omega
    · have hji : j ≠ i.val := by omega
      have h0 := hent j hj
      exact ⟨by rw [pad_entry _ i i1 hi1v ha ha1 j hji]; exact h0.1,
             by rw [pad_entry _ i i1 hi1v ha2 ha3 j hji]; exact h0.2.1,
             by rw [pad_entry _ i i1 hi1v ha4 ha5 j hji]; exact h0.2.2⟩
    · have h2' : j < i.val + 1 := by
        have : j < i5.val := h2
        omega
      by_cases heq : j = i.val
      · subst heq
        exact ⟨pad_entry_self _ i i1 hi1v ha ha1, pad_entry_self _ i i1 hi1v ha2 ha3,
          pad_entry_self _ i i1 hi1v ha4 ha5⟩
      · have h0 := hzero j h1 (by omega)
        exact ⟨by rw [pad_entry _ i i1 hi1v ha ha1 j heq]; exact h0.1,
               by rw [pad_entry _ i i1 hi1v ha2 ha3 j heq]; exact h0.2.1,
               by rw [pad_entry _ i i1 hi1v ha4 ha5 j heq]; exact h0.2.2⟩
    · show mp.val - i5.val < mp.val - i.val
      omega
  · simp only [hlt, Bool.false_eq_true, ite_false] at hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    have hlt' : ¬ i.val < mp.val := hlt
    exact ⟨rfl, hent, fun j h1 h2 => hzero j h1 (by show j < i.val; omega)⟩

/-- a successful `Vec.index` was in range and returns the element -/
theorem vec_idx {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Std.Usize) {r : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok r) :
    i.val < v.val.length ∧ r = v.val[i.val]! := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  by_cases hi : i.val < v.val.length
  · refine ⟨hi, ?_⟩
    have hsome : v[i.val]? = some (v.val[i.val]'hi) := by
      change v.val[i.val]? = some (v.val[i.val]'hi)
      exact List.getElem?_eq_getElem hi
    rw [hsome] at h
    have h2 := Aeneas.Std.Result.ok_injective h
    rw [← h2]
    exact (U2rs.gb _ _ hi).symm
  · exfalso
    have hnone : v[i.val]? = none := by
      change v.val[i.val]? = none
      exact List.getElem?_eq_none (by omega)
    rw [hnone] at h
    simp at h

theorem hcast_usize_val (k : Std.I32) (h0 : 0 ≤ k.val) :
    (IScalar.hcast UScalarTy.Usize k).val = k.val.toNat := by
  have hs : lift (IScalar.hcast UScalarTy.Usize k) ⦃ r => r.val = k.val.toNat ⦄ := by
    step*; omega
  rw [lift] at hs
  simpa [WP.spec_ok] using hs

/-- a negative `i32` cast to `usize` is out of every real table -/
theorem hcast_usize_neg (a : Std.I32) (h : a.val < 0) : 2 ^ 31 ≤ (IScalar.hcast UScalarTy.Usize a).val := by
  have hb := IScalar.hBounds a
  simp only [IScalarTy.numBits] at hb
  rw [IScalar.hcast_val_eq]
  rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e] <;> omega

theorem u8_and_val (x y : Std.U8) : (x &&& y).val = x.val &&& y.val := by
  show (x &&& y).bv.toNat = x.bv.toNat &&& y.bv.toNat
  rw [UScalar.bv_and, BitVec.toNat_and]

/-- **`free_flag`** -/
theorem free_flag_spec (s : Srch) (hcl : s.cinf.val.length = 131072) (a : Std.I32) {f : Std.I16}
    (h : u2rs.gw3.Search.free_flag s a = ok f) :
    (f = 0#i16 ∨ f = 1#i16) ∧
    (a ≠ s.tl → 0 ≤ a.val ∧ a.val < 131072 ∧
      (f = 1#i16 ↔ ((s.cinf.val[a.val.toNat]!).val &&& 128) = 0)) ∧
    (a = s.tl → f = 0#i16) := by
  unfold u2rs.gw3.Search.free_flag at h
  by_cases hne : a != s.tl
  · have hne' : a ≠ s.tl := bne_iff_ne.mp hne
    simp only [hne, ite_true] at h
    simp only [lift, bind_ok] at h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨hlt, hi1e⟩ := vec_idx s.cinf _ hi1
    have ha0 : 0 ≤ a.val := by
      by_contra hneg
      have := hcast_usize_neg a (by omega)
      omega
    have hcv : (IScalar.hcast UScalarTy.Usize a).val = a.val.toNat := hcast_usize_val a ha0
    have ha1 : a.val < 131072 := by omega
    have hand : (i1 &&& 128#u8).val = i1.val &&& 128 := u8_and_val i1 128#u8
    have hi1v : i1 = s.cinf.val[a.val.toNat]! := by rw [hi1e, hcv]
    by_cases hz : i1 &&& 128#u8 = 0#u8
    · simp only [hz, ite_true] at h
      replace h := Aeneas.Std.Result.ok_injective h
      subst h
      have hz' : (s.cinf.val[a.val.toNat]!).val &&& 128 = 0 := by
        rw [← hi1v, ← hand, hz]; rfl
      exact ⟨Or.inr rfl, fun _ => ⟨ha0, ha1, ⟨fun _ => hz', fun _ => rfl⟩⟩, fun e => absurd e hne'⟩
    · simp only [hz, ite_false] at h
      replace h := Aeneas.Std.Result.ok_injective h
      subst h
      have hz' : ¬ (s.cinf.val[a.val.toNat]!).val &&& 128 = 0 := by
        intro e; apply hz
        apply UScalar.eq_of_val_eq
        rw [hand, hi1v]; exact e
      exact ⟨Or.inl rfl, fun _ => ⟨ha0, ha1, ⟨fun e => absurd e (by decide), fun e => absurd e hz'⟩⟩,
        fun e => absurd e hne'⟩
  · have heq : a = s.tl := by
      by_contra hh; exact hne (bne_iff_ne.mpr hh)
    simp only [hne, Bool.false_eq_true, ite_false] at h
    replace h := Aeneas.Std.Result.ok_injective h
    subst h
    exact ⟨Or.inl rfl, fun e => absurd heq e, fun _ => rfl⟩

theorem rep0 : ∀ c < 4, ∀ l < 16,
    (((Array.repeat 4#usize (Array.repeat 16#usize 0#i16) : Array (Array Std.I16 16#usize) 4#usize).val[c]!).val[l]!)
      = 0#i16 := by
  intro c hc l hl
  have h4 : (4#usize).val = 4 := rfl
  have h16 : (16#usize).val = 16 := rfl
  simp only [Std.Array.repeat_val, h4, h16, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, hc, hl,
    if_true, Option.getD_some]

/-- **`flag_row`**: every lane is 0 or 1, and lane `j < w_m` is the flag of the neighbour of site `j` in direction `u` -/
theorem flag_row_spec (s : Srch) (hcl : s.cinf.val.length = 131072) (u w_m : Std.Usize) (hu : u.val < 6)
    {row : Array (Array Std.I16 16#usize) 4#usize}
    (h : u2rs.gw3.Search.flag_row s u w_m = ok row) :
    (∀ c < 4, ∀ l < 16, (row.val[c]!).val[l]! = 0#i16 ∨ (row.val[c]!).val[l]! = 1#i16) ∧
    ∀ j < w_m.val, j < 64 ∧ ∃ a f, a.val = (s.gw.w_cell.val[j]!).val + U2rs.WalkTablesPrep.stepDelta u.val ∧
      u2rs.gw3.Search.free_flag s a = ok f ∧ (row.val[j / 16]!).val[j % 16]! = f := by
  unfold u2rs.gw3.Search.flag_row u2rs.gw3.Search.flag_row_loop at h
  refine U2rs.WalkTablesPrep.loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.flag_row_loop.body s u w_m p.1 p.2) (fun p => w_m.val - p.2.val)
    (fun p => p.2.val ≤ w_m.val ∧
      (∀ c < 4, ∀ l < 16, (p.1.val[c]!).val[l]! = 0#i16 ∨ (p.1.val[c]!).val[l]! = 1#i16) ∧
      ∀ j < p.2.val, j < 64 ∧ ∃ a f, a.val = (s.gw.w_cell.val[j]!).val + U2rs.WalkTablesPrep.stepDelta u.val ∧
        u2rs.gw3.Search.free_flag s a = ok f ∧ (p.1.val[j / 16]!).val[j % 16]! = f)
    (fun r =>
      (∀ c < 4, ∀ l < 16, (r.val[c]!).val[l]! = 0#i16 ∨ (r.val[c]!).val[l]! = 1#i16) ∧
      ∀ j < w_m.val, j < 64 ∧ ∃ a f, a.val = (s.gw.w_cell.val[j]!).val + U2rs.WalkTablesPrep.stepDelta u.val ∧
        u2rs.gw3.Search.free_flag s a = ok f ∧ (r.val[j / 16]!).val[j % 16]! = f)
    ?_ (Array.repeat 4#usize (Array.repeat 16#usize 0#i16), 0#usize) row
    ⟨Nat.zero_le _, fun c hc l hl => Or.inl (rep0 c hc l hl), fun j hj => absurd hj (Nat.not_lt_zero _)⟩ h
  rintro ⟨rw1, i⟩ cf ⟨hle, hbits, hent⟩ hbody
  dsimp only at hle hbits hent hbody
  unfold u2rs.gw3.Search.flag_row_loop.body at hbody
  by_cases hlt : i < w_m
  · simp only [hlt, ite_true] at hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨i1, hi1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i2, hi2, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a, ha, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i3, hi3, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i4, hi4, hbody⟩ := bind_eq_ok hbody
    obtain ⟨⟨a1, bk⟩, ha1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a2, ha2, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i6, hi6, hbody⟩ := bind_eq_ok hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    have hlt' : i.val < w_m.val := hlt
    have hi4v : i4.val = i.val / 16 := shr4_val i i4 hi4
    have hi6v : i6.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize; rw [hi6] at this; exact this.2.1
    have hand : (i &&& 15#usize).val = i.val % 16 := usize_and_15_val i
    obtain ⟨hib, hi1e⟩ := idx_ok s.gw.w_cell i hi1
    obtain ⟨hub, hi2e⟩ := idx_ok u2rs.cfg.DELTA u hi2
    have hi2v : i2.val = U2rs.WalkTablesPrep.stepDelta u.val := by
      rw [hi2e]; exact U2rs.WalkTablesPrep.cfg_DELTA_val u.val hu
    have hav : a.val = i1.val + i2.val := by
      have := IScalar.add_equiv i1 i2; rw [ha] at this; exact this.2.1
    obtain ⟨hf01, -, -⟩ := free_flag_spec s hcl a hi3
    obtain ⟨hmb, hxe, hbk⟩ := idxmut_ok rw1 i4 ha1
    obtain ⟨hub2, ha2e⟩ := upd_ok a1 (i &&& 15#usize) i3 ha2
    have hrow : ∀ c l : Nat, c < 4 → l < 16 →
        ((bk a2).val[c]!).val[l]! = if c = i.val / 16 ∧ l = i.val % 16 then i3 else (rw1.val[c]!).val[l]! := by
      intro c l hc hl
      rw [hbk, ha2e, hxe]
      by_cases hcl2 : c = i.val / 16 ∧ l = i.val % 16
      · rw [if_pos hcl2]
        obtain ⟨e1, e2⟩ := hcl2
        have e1' : c = i4.val := by rw [hi4v]; exact e1
        have e2' : l = (i &&& 15#usize).val := by rw [hand]; exact e2
        rw [e1', e2']
        exact set2_get_eq rw1 i4 (i &&& 15#usize) i3 hmb (by rw [hand]; show i.val % 16 < 16; omega)
      · rw [if_neg hcl2]
        have := set2_get_ne rw1 i4 (i &&& 15#usize) i3 hmb (c * 16 + l) (by
          rintro ⟨e1, e2⟩
          rw [hi4v] at e1
          rw [hand] at e2
          exact hcl2 ⟨by omega, by omega⟩)
        have e3 : (c * 16 + l) / 16 = c := by omega
        have e4 : (c * 16 + l) % 16 = l := by omega
        rw [e3, e4] at this
        exact this
    refine ⟨⟨by show i6.val ≤ w_m.val; omega, fun c hc l hl => ?_, fun j hj => ?_⟩,
      by show w_m.val - i6.val < w_m.val - i.val; omega⟩
    · rw [hrow c l hc hl]
      split
      · exact hf01
      · exact hbits c hc l hl
    · have hj' : j < i6.val := hj
      have hj64 : j < 64 := by
        by_cases hji : j = i.val
        · rw [hji]; exact hib
        · have := (hent j (by omega)).1; exact this
      refine ⟨hj64, ?_⟩
      by_cases hji : j = i.val
      · refine ⟨a, i3, by rw [hav, hi2v, hi1e, hji], hi3, ?_⟩
        rw [hrow (j / 16) (j % 16) (by omega) (by omega), if_pos ⟨by rw [hji], by rw [hji]⟩]
      · obtain ⟨-, a', f', h1, h2, h3⟩ := hent j (by omega)
        refine ⟨a', f', h1, h2, ?_⟩
        rw [hrow (j / 16) (j % 16) (by omega) (by omega), if_neg (by omega)]
        exact h3
  · simp only [hlt, Bool.false_eq_true, ite_false] at hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    have hlt' : ¬ i.val < w_m.val := hlt
    exact ⟨hbits, fun j hj => hent j (by omega)⟩

theorem mv_toNat (p d : Nat) (hd : d < 6) :
    L42.mv p d = (((p : Int) + U2rs.WalkTablesPrep.stepDelta d).toNat) := by
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [L42.mv, U2rs.WalkTablesPrep.stepDelta] <;> omega

/-- **`prep_flags`** (the `flags` field of `WPrepBvHelpers`) -/
theorem prep_flags_spec (s1 s2 : Srch) (m : Std.Usize) (hcl : s1.cinf.val.length = 131072)
    (hcell : ∀ j < m.val, 0 ≤ (s1.gw.w_cell.val[j]!).val)
    (h : u2rs.gw3.Search.prep_flags s1 m = ok s2) :
    s2 = { s1 with gw := { s1.gw with w_f := s2.gw.w_f } } ∧
    (∀ d < 6, ∀ c < 4, ∀ l < 16,
      (((s2.gw.w_f.val[d]!).val[c]!).val[l]! = 0#i16 ∨ ((s2.gw.w_f.val[d]!).val[c]!).val[l]! = 1#i16)) ∧
    (∀ j < m.val, ∀ d < 6,
      let nb := L42.mv (s1.gw.w_cell.val[j]!).val.toNat d
      ((s1.cinf.val[nb]!).val &&& 128) = 0 → nb ≠ s1.tl.val.toNat →
        (((s2.gw.w_f.val[d]!).val[j / 16]!).val[j % 16]!) = 1#i16) := by
  unfold u2rs.gw3.Search.prep_flags at h
  obtain ⟨r0, h0, h⟩ := bind_eq_ok h
  obtain ⟨r1, h1, h⟩ := bind_eq_ok h
  obtain ⟨r2, h2, h⟩ := bind_eq_ok h
  obtain ⟨r3, h3, h⟩ := bind_eq_ok h
  obtain ⟨r4, h4, h⟩ := bind_eq_ok h
  obtain ⟨r5, h5, h⟩ := bind_eq_ok h
  replace h := Aeneas.Std.Result.ok_injective h
  subst h
  have row : ∀ (u : Std.Usize) (r : Array (Array Std.I16 16#usize) 4#usize), u.val < 6 →
      u2rs.gw3.Search.flag_row s1 u m = ok r →
      (∀ c < 4, ∀ l < 16, (r.val[c]!).val[l]! = 0#i16 ∨ (r.val[c]!).val[l]! = 1#i16) ∧
      ∀ j < m.val, ∀ d, d = u.val → (0 ≤ (s1.gw.w_cell.val[j]!).val) →
        ((s1.cinf.val[L42.mv (s1.gw.w_cell.val[j]!).val.toNat d]!).val &&& 128) = 0 →
        L42.mv (s1.gw.w_cell.val[j]!).val.toNat d ≠ s1.tl.val.toNat →
        (r.val[j / 16]!).val[j % 16]! = 1#i16 := by
    intro u r hu hr
    obtain ⟨hb, hent⟩ := flag_row_spec s1 hcl u m hu hr
    refine ⟨hb, fun j hj d hd hc0 hocc hntl => ?_⟩
    obtain ⟨-, a, f, ha, hf, hrj⟩ := hent j hj
    rw [hrj]
    obtain ⟨-, hne, heq⟩ := free_flag_spec s1 hcl a hf
    have hmv : L42.mv (s1.gw.w_cell.val[j]!).val.toNat d = a.val.toNat := by
      rw [mv_toNat _ d (by omega), ha, hd]
      congr 1
      omega
    by_cases hat : a = s1.tl
    · exfalso
      apply hntl
      rw [hmv, hat]
    · obtain ⟨-, -, hiff⟩ := hne hat
      rw [hiff]
      rw [hmv] at hocc
      exact hocc
  refine ⟨rfl, ?_, ?_⟩
  · intro d hd c hc l hl
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (row 0#usize r0 (by decide) h0).1 c hc l hl
    · exact (row 1#usize r1 (by decide) h1).1 c hc l hl
    · exact (row 2#usize r2 (by decide) h2).1 c hc l hl
    · exact (row 3#usize r3 (by decide) h3).1 c hc l hl
    · exact (row 4#usize r4 (by decide) h4).1 c hc l hl
    · exact (row 5#usize r5 (by decide) h5).1 c hc l hl
  · intro j hj d hd nb hocc hntl
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (row 0#usize r0 (by decide) h0).2 j hj 0 rfl (hcell j hj) hocc hntl
    · exact (row 1#usize r1 (by decide) h1).2 j hj 1 rfl (hcell j hj) hocc hntl
    · exact (row 2#usize r2 (by decide) h2).2 j hj 2 rfl (hcell j hj) hocc hntl
    · exact (row 3#usize r3 (by decide) h3).2 j hj 3 rfl (hcell j hj) hocc hntl
    · exact (row 4#usize r4 (by decide) h4).2 j hj 4 rfl (hcell j hj) hocc hntl
    · exact (row 5#usize r5 (by decide) h5).2 j hj 5 rfl (hcell j hj) hocc hntl

/-- **`w_prep_bv_loop1`** (the `loop1` field of `WPrepBvHelpers`): clears `w_brok[1..full]` -/
theorem prep_bv_loop1_spec (s5 s6 : Srch) (full : Std.Usize)
    (h : u2rs.gw3.Search.w_prep_bv_loop1 s5 full 1#usize = ok s6) :
    s6 = { s5 with gw := { s5.gw with w_brok := s6.gw.w_brok } } ∧
    (∀ rem, 1 ≤ rem → rem ≤ full.val → s6.gw.w_brok.val[rem]! = false) := by
  unfold u2rs.gw3.Search.w_prep_bv_loop1 at h
  refine U2rs.WalkTablesPrep.loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.w_prep_bv_loop1.body full p.1 p.2) (fun p => full.val + 1 - p.2.val)
    (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ full.val + 1 ∧
      p.1 = { s5 with gw := { s5.gw with w_brok := p.1.gw.w_brok } } ∧
      ∀ rem, 1 ≤ rem → rem < p.2.val → p.1.gw.w_brok.val[rem]! = false)
    (fun r => r = { s5 with gw := { s5.gw with w_brok := r.gw.w_brok } } ∧
      ∀ rem, 1 ≤ rem → rem ≤ full.val → r.gw.w_brok.val[rem]! = false)
    ?_ (s5, 1#usize) s6 ⟨le_refl _, by show 1 ≤ full.val + 1; omega, rfl,
      fun rem h1 h2 => absurd h2 (by show ¬ rem < 1; omega)⟩ h
  rintro ⟨sc, rem⟩ cf ⟨hge, hle, hsc, hbrok⟩ hbody
  dsimp only at hge hle hsc hbrok hbody
  generalize sc.gw.w_brok = vb at hsc hbrok
  subst hsc
  unfold u2rs.gw3.Search.w_prep_bv_loop1.body at hbody
  by_cases hrle : rem <= full
  · simp only [hrle, ite_true] at hbody
    obtain ⟨a, ha, hbody⟩ := bind_eq_ok hbody
    obtain ⟨rem1, hrem1, hbody⟩ := bind_eq_ok hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    have hrle' : rem.val ≤ full.val := hrle
    have hrem1v : rem1.val = rem.val + 1 := by
      have := UScalar.add_equiv rem 1#usize; rw [hrem1] at this; exact this.2.1
    obtain ⟨hb, hae⟩ := upd_ok vb rem false ha
    have hn : vb.val.length = 1024 := vb.property
    have hb' : rem.val < 1024 := hb
    refine ⟨⟨by show 1 ≤ rem1.val; omega, by show rem1.val ≤ full.val + 1; omega, rfl, fun r hr1 hr2 => ?_⟩,
      by show full.val + 1 - rem1.val < full.val + 1 - rem.val; omega⟩
    have hr2' : r < rem1.val := hr2
    show a.val[r]! = false
    rw [hae]
    simp only [Std.Array.set_val_eq]
    by_cases hre : r = rem.val
    · rw [hre]; exact U2rs.gs_self _ _ _ (by omega)
    · rw [U2rs.gs_ne _ _ _ _ hre]; exact hbrok r hr1 (by omega)
  · simp only [hrle, Bool.false_eq_true, ite_false] at hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    have hrle' : ¬ rem.val ≤ full.val := hrle
    exact ⟨rfl, fun r h1 h2 => hbrok r h1 (by omega)⟩

/-- a successful `Vec.index_mut` was in range; the write-back is `Vec.set` -/
theorem vec_idxmut {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Std.Usize) {x : α}
    {fb : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, fb)) :
    i.val < v.val.length ∧ ∀ y, fb y = v.set i y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x', hx, h⟩ := bind_eq_ok h
  replace h := Aeneas.Std.Result.ok_injective h
  obtain ⟨_, h2⟩ := Prod.mk.inj h
  refine ⟨?_, fun y => by rw [← h2]⟩
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x' := by
    rw [alloc.vec.Vec.index_slice_index]; exact hx
  exact (vec_idx v i hx').1

/-- **`prep_b0`** (the `prepB0` field of `WPrepBvHelpers`) -/
theorem prep_b0_spec (s3 s4 : Srch) (m : Std.Usize) (hst : ∀ l < m.val, 0 ≤ (s3.gw.w_st.val[l]!).val)
    (h : u2rs.gw3.Search.prep_b0 s3 m = ok s4) :
    s4 = { s3 with gw := { s3.gw with w_bv := s4.gw.w_bv } } ∧
    s4.gw.w_bv.val.length = s3.gw.w_bv.val.length ∧
    (∀ l < m.val,
      0 ≤ (((s4.gw.w_bv.val[0]!).val[l / 16]!).val[l % 16]!).val ∧
      (((s4.gw.w_bv.val[0]!).val[l / 16]!).val[l % 16]!).val ≤ (s3.gw.w_st.val[l]!).val) := by
  unfold u2rs.gw3.Search.prep_b0 at h
  obtain ⟨⟨self1, b01⟩, hl, h⟩ := bind_eq_ok h
  obtain ⟨⟨u, bk⟩, hb, h⟩ := bind_eq_ok h
  have hs4 := Aeneas.Std.Result.ok_injective h
  have hloop : self1 = s3 ∧ ∀ j < m.val, j < 64 ∧
      ((b01.val[j / 16]!).val[j % 16]!).val = min (s3.gw.w_st.val[j]!).val 4000 := by
    unfold u2rs.gw3.Search.prep_b0_loop at hl
    refine U2rs.WalkTablesPrep.loop_ok_decr_nat
      (fun p => u2rs.gw3.Search.prep_b0_loop.body s3 m p.1 p.2) (fun p => m.val - p.2.val)
      (fun p => p.2.val ≤ m.val ∧ ∀ j < p.2.val, j < 64 ∧
        ((p.1.val[j / 16]!).val[j % 16]!).val = min (s3.gw.w_st.val[j]!).val 4000)
      (fun r => r.1 = s3 ∧ ∀ j < m.val, j < 64 ∧
        ((r.2.val[j / 16]!).val[j % 16]!).val = min (s3.gw.w_st.val[j]!).val 4000)
      ?_ (_, 0#usize) (self1, b01) ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hl
    rintro ⟨bb, i⟩ cf ⟨hle, hent⟩ hbody
    dsimp only at hle hent hbody
    unfold u2rs.gw3.Search.prep_b0_loop.body at hbody
    by_cases hlt : i < m
    · simp only [hlt, ite_true] at hbody
      simp only [lift, bind_ok] at hbody
      obtain ⟨sv, hsv, hbody⟩ := bind_eq_ok hbody
      obtain ⟨s1, hs1, hbody⟩ := bind_eq_ok hbody
      obtain ⟨i1, hi1, hbody⟩ := bind_eq_ok hbody
      obtain ⟨⟨a, bk0⟩, ha, hbody⟩ := bind_eq_ok hbody
      obtain ⟨a1, ha1, hbody⟩ := bind_eq_ok hbody
      obtain ⟨i4, hi4, hbody⟩ := bind_eq_ok hbody
      replace hbody := Aeneas.Std.Result.ok_injective hbody
      subst hbody
      have hlt' : i.val < m.val := hlt
      have hi1v : i1.val = i.val / 16 := shr4_val i i1 hi1
      have hi4v : i4.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize; rw [hi4] at this; exact this.2.1
      have hand : (i &&& 15#usize).val = i.val % 16 := usize_and_15_val i
      obtain ⟨hib, hsve⟩ := idx_ok s3.gw.w_st i hsv
      have hnn : 0 ≤ sv.val := by rw [hsve]; exact hst i hlt'
      have hs1v : s1.val = min sv.val 4000 := by
        by_cases hc : sv < 4000#i32
        · simp only [hc, ite_true] at hs1
          replace hs1 := Aeneas.Std.Result.ok_injective hs1
          subst hs1
          have : sv.val < 4000 := hc
          omega
        · simp only [hc, ite_false] at hs1
          replace hs1 := Aeneas.Std.Result.ok_injective hs1
          subst hs1
          have : ¬ sv.val < 4000 := hc
          show (4000#i32).val = _
          have : (4000#i32).val = 4000 := rfl
          omega
      have hcast := i32_cast_i16_val s1 (by omega) (by omega)
      obtain ⟨hmb, hxe, hbk⟩ := idxmut_ok bb i1 ha
      obtain ⟨hub, ha1e⟩ := upd_ok a (i &&& 15#usize) (IScalar.cast .I16 s1) ha1
      have hib' : i.val < 64 := hib
      refine ⟨⟨by show i4.val ≤ m.val; omega, fun j hj => ?_⟩, by show m.val - i4.val < m.val - i.val; omega⟩
      have hj' : j < i4.val := hj
      by_cases hji : j = i.val
      · refine ⟨by omega, ?_⟩
        have key := set2_get_eq bb i1 (i &&& 15#usize) (IScalar.cast .I16 s1) hmb
          (by rw [hand]; show i.val % 16 < 16; omega)
        have e1 : j / 16 = i1.val := by rw [hi1v, hji]
        have e2 : j % 16 = (i &&& 15#usize).val := by rw [hand, hji]
        rw [hbk, ha1e, hxe, e1, e2, key, hcast, hs1v, hsve, hji]
      · have hne : ¬ (j / 16 = i1.val ∧ j % 16 = (i &&& 15#usize).val) := by
          rintro ⟨e1, e2⟩
          rw [hi1v] at e1
          rw [hand] at e2
          omega
        obtain ⟨hj64, hval⟩ := hent j (by omega)
        refine ⟨hj64, ?_⟩
        rw [hbk, ha1e, hxe, set2_get_ne bb i1 (i &&& 15#usize) _ hmb j hne]
        exact hval
    · simp only [hlt, Bool.false_eq_true, ite_false] at hbody
      replace hbody := Aeneas.Std.Result.ok_injective hbody
      subst hbody
      have hlt' : ¬ i.val < m.val := hlt
      exact ⟨rfl, fun j hj => hent j (by omega)⟩
  obtain ⟨hself, hent⟩ := hloop
  subst hself
  obtain ⟨hb0, hbk⟩ := vec_idxmut self1.gw.w_bv 0#usize hb
  subst hs4
  have hbk' : ∀ y, (bk y).val = self1.gw.w_bv.val.set 0 y := fun y => by rw [hbk, alloc.vec.Vec.set_val_eq]; rfl
  refine ⟨rfl, ?_, fun l hl => ?_⟩
  · show (bk b01).val.length = _
    rw [hbk', List.length_set]
  · show 0 ≤ (((bk b01).val[0]!).val[l / 16]!).val[l % 16]!.val ∧ _
    rw [hbk', U2rs.gs_self _ _ _ (by simpa using hb0)]
    have hv := (hent l hl).2
    have hs := hst l hl
    rw [hv]
    exact ⟨le_min hs (by norm_num), min_le_left _ _⟩

end U2rs.WalkTables
