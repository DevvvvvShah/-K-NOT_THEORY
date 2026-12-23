import U2rs.Proofs.Push

/-! # What `step_push` writes: the letter, the ends `hd`, `tl`, and the letter code

`Push.push_inv` leaves the new letter unnamed and does not mention `hd`, `tl`, `code`. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace U2rs

theorem pp_inv {s : u2rs.search.Search} {k x : Std.I32} (h : u2rs.search.Search.pp s k = ok x) :
    0 ≤ 60 + k.val ∧ (60 + k.val).toNat < 122 ∧ x = s.pb.val[(60 + k.val).toNat]! := by
  unfold u2rs.search.Search.pp at h
  obtain ⟨i, hi, h⟩ := ok_bind_inv h
  obtain ⟨i1, hi1, h⟩ := ok_bind_inv h
  obtain ⟨i2, hi2, h⟩ := ok_bind_inv h
  have v1 := iadd_inv hi1
  rw [OFS_inv hi] at v1
  obtain ⟨l, e⟩ := arr_index_inv h
  have hi2' : IScalar.hcast .Usize i1 = i2 := Aeneas.Std.Result.ok_injective hi2
  subst hi2'
  have hl : s.pb.val.length = 122 := by simp
  obtain ⟨h1, h2⟩ := hcast_idx_inv i1 (by omega)
  rw [h2, v1] at e
  exact ⟨by omega, by omega, e⟩

theorem lt_inv {s : u2rs.search.Search} {k x : Std.I32} (h : u2rs.search.Search.lt s k = ok x) :
    0 ≤ 60 + k.val ∧ (60 + k.val).toNat < 122 ∧ x = s.lb.val[(60 + k.val).toNat]! := by
  unfold u2rs.search.Search.lt at h
  obtain ⟨i, hi, h⟩ := ok_bind_inv h
  obtain ⟨i1, hi1, h⟩ := ok_bind_inv h
  obtain ⟨i2, hi2, h⟩ := ok_bind_inv h
  have v1 := iadd_inv hi1
  rw [OFS_inv hi] at v1
  obtain ⟨l, e⟩ := arr_index_inv h
  have hi2' : IScalar.hcast .Usize i1 = i2 := Aeneas.Std.Result.ok_injective hi2
  subst hi2'
  have hl : s.lb.val.length = 122 := by simp
  obtain ⟨h1, h2⟩ := hcast_idx_inv i1 (by omega)
  rw [h2, v1] at e
  exact ⟨by omega, by omega, e⟩

/-- the parts of the state after `step_push` that `PushInv` leaves out -/
structure PushExtra (s : u2rs.search.Search) (side d t : Std.I32) (s2 : u2rs.search.Search) : Prop where
  lb0 : side = 0#i32 → s2.lb.val = s.lb.val.set (60 + s.nh.val).toNat d
  lb1 : side = 1#i32 → s2.lb.val = s.lb.val.set (60 - (s.nt.val + 1)).toNat (d ^^^ 1#i32)
  hd : s2.hd = s2.pb.val[(60 + s2.nh.val).toNat]!
  tl : s2.tl = s2.pb.val[(60 - s2.nt.val).toNat]!
  code : s2.code = s.code.set (IScalar.hcast .Usize t) d

theorem push_extra (s : u2rs.search.Search) (side d t nx : Std.I32) (au : Std.Usize)
    {sv : u2rs.search.StepSave} {s2 : u2rs.search.Search}
    (h : u2rs.search.Search.step_push s side d t nx au = ok (sv, s2)) : PushExtra s side d t s2 := by
  unfold u2rs.search.Search.step_push at h
  obtain ⟨e, he, h⟩ := ok_bind_inv h
  obtain ⟨ofa, -, h⟩ := ok_bind_inv h
  obtain ⟨ola, -, h⟩ := ok_bind_inv h
  have idxf : ∀ (x : Std.I32) (i : Std.Usize), lift (IScalar.hcast .Usize x) = ok i → i.val < 2147483648 →
      0 ≤ x.val ∧ i.val = x.val.toNat := by
    intro x i hi hlt
    have hi' : IScalar.hcast .Usize x = i := Aeneas.Std.Result.ok_injective hi
    subst hi'
    exact hcast_idx_inv x hlt
  by_cases hs : side = 0#i32
  · have hs1 : ¬ side = 1#i32 := by rw [hs]; decide
    rw [if_neg hs1] at he
    have he := Aeneas.Std.Result.ok_injective he
    subst he
    rw [if_pos hs] at h
    obtain ⟨i, hi, h⟩ := ok_bind_inv h
    obtain ⟨i1, hi1, h⟩ := ok_bind_inv h
    obtain ⟨i2, hi2, h⟩ := ok_bind_inv h
    obtain ⟨p1, hp1, h⟩ := ok_bind_inv h
    obtain ⟨i3, -, h⟩ := ok_bind_inv h
    obtain ⟨i4, -, h⟩ := ok_bind_inv h
    obtain ⟨i5, -, h⟩ := ok_bind_inv h
    obtain ⟨p2, -, h⟩ := ok_bind_inv h
    obtain ⟨li, -, h⟩ := ok_bind_inv h
    obtain ⟨p3, -, h⟩ := ok_bind_inv h
    obtain ⟨i6, -, h⟩ := ok_bind_inv h
    have hOFS := OFS_inv hi
    have v1 := iadd_inv hi1
    have l1 := (arr_index_mut_inv hp1).1
    have q1 := idxf i1 i2 hi2 (lt_trans l1 (by simp))
    have b1 := (arr_index_mut_inv hp1).2.2
    have e1 : i2.val = (60 + s.nh.val).toNat := by rw [q1.2, v1, hOFS]
    by_cases hof : ofa = i6
    all_goals (first | rw [if_pos hof] at h | rw [if_neg hof] at h)
    · obtain ⟨a, -, h⟩ := ok_bind_inv h
      obtain ⟨i7, -, h⟩ := ok_bind_inv h
      obtain ⟨i8, -, h⟩ := ok_bind_inv h
      obtain ⟨a1, -, h⟩ := ok_bind_inv h
      obtain ⟨i9, -, h⟩ := ok_bind_inv h
      obtain ⟨p4, -, h⟩ := ok_bind_inv h
      obtain ⟨i10, -, h⟩ := ok_bind_inv h
      obtain ⟨p5, -, h⟩ := ok_bind_inv h
      obtain ⟨i12, -, h⟩ := ok_bind_inv h
      obtain ⟨i13, hi13, h⟩ := ok_bind_inv h
      obtain ⟨a2, ha2, h⟩ := ok_bind_inv h
      obtain ⟨i14, hi14, h⟩ := ok_bind_inv h
      obtain ⟨i15, hi15, h⟩ := ok_bind_inv h
      obtain ⟨i16, hi16, h⟩ := ok_bind_inv h
      have h' := Aeneas.Std.Result.ok_injective h
      rw [Prod.mk.injEq] at h'
      obtain ⟨-, rfl⟩ := h'
      have hi13' : IScalar.hcast .Usize t = i13 := Aeneas.Std.Result.ok_injective hi13
      subst hi13'
      refine ⟨fun _ => ?_, fun h => absurd h hs1, (pp_inv hi14).2.2, ?_, (arr_update_inv ha2).2⟩
      · simp only [b1, Std.Array.set_val_eq, e1]
      · have := (pp_inv hi16).2.2
        rw [neg_inv hi15] at this
        exact this
    · obtain ⟨i7, -, h⟩ := ok_bind_inv h
      obtain ⟨i8, -, h⟩ := ok_bind_inv h
      obtain ⟨a1, -, h⟩ := ok_bind_inv h
      obtain ⟨i9, -, h⟩ := ok_bind_inv h
      obtain ⟨p4, -, h⟩ := ok_bind_inv h
      obtain ⟨i10, -, h⟩ := ok_bind_inv h
      obtain ⟨p5, -, h⟩ := ok_bind_inv h
      obtain ⟨i12, -, h⟩ := ok_bind_inv h
      obtain ⟨i13, hi13, h⟩ := ok_bind_inv h
      obtain ⟨a2, ha2, h⟩ := ok_bind_inv h
      obtain ⟨i14, hi14, h⟩ := ok_bind_inv h
      obtain ⟨i15, hi15, h⟩ := ok_bind_inv h
      obtain ⟨i16, hi16, h⟩ := ok_bind_inv h
      have h' := Aeneas.Std.Result.ok_injective h
      rw [Prod.mk.injEq] at h'
      obtain ⟨-, rfl⟩ := h'
      have hi13' : IScalar.hcast .Usize t = i13 := Aeneas.Std.Result.ok_injective hi13
      subst hi13'
      refine ⟨fun _ => ?_, fun h => absurd h hs1, (pp_inv hi14).2.2, ?_, (arr_update_inv ha2).2⟩
      · simp only [b1, Std.Array.set_val_eq, e1]
      · have := (pp_inv hi16).2.2
        rw [neg_inv hi15] at this
        exact this
  · rw [if_neg hs] at h
    obtain ⟨i, hi, h⟩ := ok_bind_inv h
    obtain ⟨li, hli, h⟩ := ok_bind_inv h
    obtain ⟨i1, hi1, h⟩ := ok_bind_inv h
    obtain ⟨i2, hi2, h⟩ := ok_bind_inv h
    obtain ⟨i3, hi3, h⟩ := ok_bind_inv h
    obtain ⟨p1, hp1, h⟩ := ok_bind_inv h
    obtain ⟨i4, -, h⟩ := ok_bind_inv h
    obtain ⟨i5, -, h⟩ := ok_bind_inv h
    obtain ⟨p2, -, h⟩ := ok_bind_inv h
    obtain ⟨p3, -, h⟩ := ok_bind_inv h
    obtain ⟨i6, -, h⟩ := ok_bind_inv h
    have vi := iadd_inv hi
    have vli : li.val = -i.val := neg_inv hli
    have hOFS := OFS_inv hi1
    have v2 := iadd_inv hi2
    have l1 := (arr_index_mut_inv hp1).1
    have q1 := idxf i2 i3 hi3 (lt_trans l1 (by simp))
    have b1 := (arr_index_mut_inv hp1).2.2
    have vi' : i.val = s.nt.val + 1 := by rw [vi]; simp
    have e1 : i3.val = (60 - (s.nt.val + 1)).toNat := by rw [q1.2, v2, hOFS, vli, vi']; congr 1
    by_cases hof : ola = i6
    all_goals (first | rw [if_pos hof] at h | rw [if_neg hof] at h)
    · obtain ⟨a, -, h⟩ := ok_bind_inv h
      obtain ⟨i7, -, h⟩ := ok_bind_inv h
      obtain ⟨i8, -, h⟩ := ok_bind_inv h
      obtain ⟨a1, -, h⟩ := ok_bind_inv h
      obtain ⟨i9, -, h⟩ := ok_bind_inv h
      obtain ⟨p4, -, h⟩ := ok_bind_inv h
      obtain ⟨i10, -, h⟩ := ok_bind_inv h
      obtain ⟨p5, -, h⟩ := ok_bind_inv h
      obtain ⟨i12, -, h⟩ := ok_bind_inv h
      obtain ⟨i13, hi13, h⟩ := ok_bind_inv h
      obtain ⟨a2, ha2, h⟩ := ok_bind_inv h
      obtain ⟨i14, hi14, h⟩ := ok_bind_inv h
      obtain ⟨i16, hi16, h⟩ := ok_bind_inv h
      have h' := Aeneas.Std.Result.ok_injective h
      rw [Prod.mk.injEq] at h'
      obtain ⟨-, rfl⟩ := h'
      have hi13' : IScalar.hcast .Usize t = i13 := Aeneas.Std.Result.ok_injective hi13
      subst hi13'
      refine ⟨fun h => absurd h hs, fun h1 => ?_, (pp_inv hi14).2.2, ?_, (arr_update_inv ha2).2⟩
      · rw [if_pos h1] at he
        have he := Aeneas.Std.Result.ok_injective he
        subst he
        simp only [b1, Std.Array.set_val_eq, e1]
      · have := (pp_inv hi16).2.2
        rw [vli] at this
        exact this
    · obtain ⟨i7, -, h⟩ := ok_bind_inv h
      obtain ⟨i8, -, h⟩ := ok_bind_inv h
      obtain ⟨a1, -, h⟩ := ok_bind_inv h
      obtain ⟨i9, -, h⟩ := ok_bind_inv h
      obtain ⟨p4, -, h⟩ := ok_bind_inv h
      obtain ⟨i10, -, h⟩ := ok_bind_inv h
      obtain ⟨p5, -, h⟩ := ok_bind_inv h
      obtain ⟨i12, -, h⟩ := ok_bind_inv h
      obtain ⟨i13, hi13, h⟩ := ok_bind_inv h
      obtain ⟨a2, ha2, h⟩ := ok_bind_inv h
      obtain ⟨i14, hi14, h⟩ := ok_bind_inv h
      obtain ⟨i16, hi16, h⟩ := ok_bind_inv h
      have h' := Aeneas.Std.Result.ok_injective h
      rw [Prod.mk.injEq] at h'
      obtain ⟨-, rfl⟩ := h'
      have hi13' : IScalar.hcast .Usize t = i13 := Aeneas.Std.Result.ok_injective hi13
      subst hi13'
      refine ⟨fun h => absurd h hs, fun h1 => ?_, (pp_inv hi14).2.2, ?_, (arr_update_inv ha2).2⟩
      · rw [if_pos h1] at he
        have he := Aeneas.Std.Result.ok_injective he
        subst he
        simp only [b1, Std.Array.set_val_eq, e1]
      · have := (pp_inv hi16).2.2
        rw [vli] at this
        exact this

end U2rs
