import U2rs.Proofs.WalkTables.BvTable
import U2rs.Proofs.WalkTablesPrep.Common

/-! # The helpers of `w_prep_bv`: proofs of the fields of `WPrepBvHelpers`

One lemma per helper, so that `WPrepBvHelpers` can be built without assuming it. -/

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
    (j : Nat) (hj : j < i.val) :
    ((bk a1).val[j / 16]!).val[j % 16]! = (w.val[j / 16]!).val[j % 16]! := by
  obtain ⟨hb1, hx, hbk⟩ := idxmut_ok w i1 ha
  obtain ⟨hb2, ha1e⟩ := upd_ok a (i &&& 15#usize) 0#i16 ha1
  have hand : (i &&& 15#usize).val = i.val % 16 := usize_and_15_val i
  rw [hbk, ha1e, hx]
  apply set2_get_ne w i1 (i &&& 15#usize) 0#i16 hb1 j
  rintro ⟨h1, h2⟩
  rw [hand] at h2
  omega

/-- **`prep_pad`**: zero-pads the unused lanes and touches nothing below `w_m` -/
theorem prep_pad_spec (s : Srch) (nv mp : Std.Usize) {s1 : Srch}
    (hok : u2rs.gw3.Search.prep_pad { s with gw := { s.gw with w_nv := nv } } s.gw.w_m mp = ok s1) :
    s1 = { s with gw := { s.gw with w_nv := nv, w_x := s1.gw.w_x, w_y := s1.gw.w_y, w_z := s1.gw.w_z } } ∧
    (∀ j < s.gw.w_m.val,
      (s1.gw.w_x.val[j / 16]!).val[j % 16]! = (s.gw.w_x.val[j / 16]!).val[j % 16]! ∧
      (s1.gw.w_y.val[j / 16]!).val[j % 16]! = (s.gw.w_y.val[j / 16]!).val[j % 16]! ∧
      (s1.gw.w_z.val[j / 16]!).val[j % 16]! = (s.gw.w_z.val[j / 16]!).val[j % 16]!) := by
  unfold u2rs.gw3.Search.prep_pad u2rs.gw3.Search.prep_pad_loop at hok
  refine U2rs.WalkTablesPrep.loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.prep_pad_loop.body mp p.1 p.2) (fun p => mp.val - p.2.val)
    (fun p => s.gw.w_m.val ≤ p.2.val ∧
      p.1 = { s with gw := { s.gw with w_nv := nv, w_x := p.1.gw.w_x, w_y := p.1.gw.w_y, w_z := p.1.gw.w_z } } ∧
      ∀ j < s.gw.w_m.val,
        (p.1.gw.w_x.val[j / 16]!).val[j % 16]! = (s.gw.w_x.val[j / 16]!).val[j % 16]! ∧
        (p.1.gw.w_y.val[j / 16]!).val[j % 16]! = (s.gw.w_y.val[j / 16]!).val[j % 16]! ∧
        (p.1.gw.w_z.val[j / 16]!).val[j % 16]! = (s.gw.w_z.val[j / 16]!).val[j % 16]!)
    (fun r => r = { s with gw := { s.gw with w_nv := nv, w_x := r.gw.w_x, w_y := r.gw.w_y, w_z := r.gw.w_z } } ∧
      ∀ j < s.gw.w_m.val,
        (r.gw.w_x.val[j / 16]!).val[j % 16]! = (s.gw.w_x.val[j / 16]!).val[j % 16]! ∧
        (r.gw.w_y.val[j / 16]!).val[j % 16]! = (s.gw.w_y.val[j / 16]!).val[j % 16]! ∧
        (r.gw.w_z.val[j / 16]!).val[j % 16]! = (s.gw.w_z.val[j / 16]!).val[j % 16]!)
    ?_ ({ s with gw := { s.gw with w_nv := nv } }, s.gw.w_m) s1
    ⟨le_refl _, rfl, fun j _ => ⟨rfl, rfl, rfl⟩⟩ hok
  rintro ⟨sc, i⟩ cf ⟨hge, hsc, hent⟩ hbody
  dsimp only at hge hsc hent hbody
  generalize sc.gw.w_x = vx at hsc hent
  generalize sc.gw.w_y = vy at hsc hent
  generalize sc.gw.w_z = vz at hsc hent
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
    refine ⟨⟨?_, rfl, fun j hj => ?_⟩, ?_⟩
    · show s.gw.w_m.val ≤ i5.val
      omega
    · have hji : j < i.val := by omega
      have h0 := hent j hj
      exact ⟨by rw [pad_entry _ i i1 hi1v ha ha1 j hji]; exact h0.1,
             by rw [pad_entry _ i i1 hi1v ha2 ha3 j hji]; exact h0.2.1,
             by rw [pad_entry _ i i1 hi1v ha4 ha5 j hji]; exact h0.2.2⟩
    · show mp.val - i5.val < mp.val - i.val
      omega
  · simp only [hlt, Bool.false_eq_true, ite_false] at hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    exact ⟨rfl, hent⟩

end U2rs.WalkTables
