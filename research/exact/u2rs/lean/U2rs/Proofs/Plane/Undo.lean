import U2rs.Proofs.Plane.Closing
import U2rs.Proofs.Refine.FaceWGen
import U2rs.Proofs.Main
set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs.Refine
theorem prime_out_off {s s' : Srch} {side : Std.I32} {au : Std.Usize} {pv : u2rs.search.PrimeSave}
    (hp : s.c.prime = false) (h : u2rs.search.Search.step_prime_out s side au pv = ok s') : s' = s := by
  unfold u2rs.search.Search.step_prime_out at h
  simp only [hp, Bool.false_eq_true, ite_false, bind_ok] at h
  replace h : (if s.c.prime = true then _ else ok s) = ok s' := h
  rw [if_neg (by simp [hp])] at h
  exact (Aeneas.Std.Result.ok_injective h).symm
end U2rs.Refine
namespace U2rs.Plane
open Lean42.Spec L42 L42.SP
/-- x is s up to the six plane fields -/
def PlaneOnly (s x : Srch) : Prop :=
  x = { s with crs := x.crs, cmn := x.cmn, cmx := x.cmx, cdef := x.cdef, badl := x.badl, runm := x.runm }
/-- x with the six plane fields of s -/
def putPlane (s x : Srch) : Srch :=
  { x with crs := s.crs, cmn := s.cmn, cmx := s.cmx, cdef := s.cdef, badl := s.badl, runm := s.runm }

theorem arr_set_bang_self {α} [Inhabited α] {n : Std.Usize} (x : Std.Array α n) (a : Std.Usize)
    (h : a.val < x.val.length) : x.set a (x.val[a.val]!) = x := by
  apply arr_ext_bang
  intro j _
  rw [arr_get_set _ _ _ _ h]
  split
  · rename_i e; rw [e]
  · rfl

theorem usize_succ_inv {b c : Std.Usize} (h : b + 1#usize = ok c) : c.val = b.val + 1 := by
  have e := UScalar.add_equiv b 1#usize
  rw [h] at e
  simp at e
  exact e.2.1

theorem u8_succ_inv {b c : Std.U8} (h : b + 1#u8 = ok c) : c.val = b.val + 1 := by
  have e := UScalar.add_equiv b 1#u8
  rw [h] at e
  simp at e
  exact e.2.1

theorem PlaneOnly.refl (s : Srch) : PlaneOnly s s := rfl

theorem PlaneOnly.trans {a b c : Srch} (h1 : PlaneOnly a b) (h2 : PlaneOnly b c) : PlaneOnly a c := by
  unfold PlaneOnly at *
  exact h2.trans (by rw [h1])

theorem plane_undo_inv {s y : Srch} {a pl : Std.Usize} {smn smx sdef : Std.I32}
    (h : u2rs.search.Search.plane_undo s a smn smx sdef pl = ok y) :
    a.val < 3 ∧ pl.val < 64 ∧ ∃ v : Std.I32, v.val = ((s.crs.val[a.val]!).val[pl.val]!).val - 1 ∧
      y = { s with crs := s.crs.set a ((s.crs.val[a.val]!).set pl v), cmn := s.cmn.set a smn,
                   cmx := s.cmx.set a smx, cdef := s.cdef.set a sdef } := by
  unfold u2rs.search.Search.plane_undo at h
  obtain ⟨a1, h1, h⟩ := ok_bind_inv h
  obtain ⟨i, h2, h⟩ := ok_bind_inv h
  obtain ⟨i1, h3, h⟩ := ok_bind_inv h
  obtain ⟨p, h4, h⟩ := ok_bind_inv h
  obtain ⟨l1, e1⟩ := arr_index_inv h1
  obtain ⟨l2, e2⟩ := arr_index_inv h2
  obtain ⟨-, e4, e5⟩ := arr_index_mut_inv h4
  obtain ⟨a2, back⟩ := p
  dsimp only at h e4 e5
  obtain ⟨a3, h5, h⟩ := ok_bind_inv h
  obtain ⟨a4, h6, h⟩ := ok_bind_inv h
  obtain ⟨a5, h7, h⟩ := ok_bind_inv h
  obtain ⟨a6, h8, h⟩ := ok_bind_inv h
  have h9 := Aeneas.Std.Result.ok_injective h
  have la : a.val < 3 := by simpa using l1
  have lp : pl.val < 64 := by rw [e1] at l2; simpa using l2
  refine ⟨la, lp, i1, ?_, ?_⟩
  · rw [isub_inv h3, e2, e1]; rfl
  · rw [← h9, (arr_update_inv h6).2, (arr_update_inv h7).2, (arr_update_inv h8).2, e5,
      (arr_update_inv h5).2, e4]

theorem plane_step_inv {s : Srch} {a : Std.Usize} {d from_ smn smx sdef : Std.I32} {pl : Std.Usize} {s1 : Srch}
    (h : u2rs.search.Search.plane_step s a d from_ = ok ((smn, smx, sdef, pl), s1)) :
    a.val < 3 ∧ pl.val < 64 ∧ smn = s.cmn.val[a.val]! ∧ smx = s.cmx.val[a.val]! ∧ sdef = s.cdef.val[a.val]! ∧
    ∃ v lo hi de : Std.I32, v.val = ((s.crs.val[a.val]!).val[pl.val]!).val + 1 ∧
      s1 = { s with crs := s.crs.set a ((s.crs.val[a.val]!).set pl v), cmn := s.cmn.set a lo,
                    cmx := s.cmx.set a hi, cdef := s.cdef.set a de } := by
  unfold u2rs.search.Search.plane_step at h
  simp only [lift, bind_ok] at h
  obtain ⟨c, -, h⟩ := ok_bind_inv h
  obtain ⟨i2, -, h⟩ := ok_bind_inv h
  obtain ⟨c2, -, h⟩ := ok_bind_inv h
  obtain ⟨i3, -, h⟩ := ok_bind_inv h
  obtain ⟨i4, -, h⟩ := ok_bind_inv h
  obtain ⟨mn, h1, h⟩ := ok_bind_inv h
  obtain ⟨mx, h2, h⟩ := ok_bind_inv h
  obtain ⟨df, h3, h⟩ := ok_bind_inv h
  obtain ⟨a1, h4, h⟩ := ok_bind_inv h
  obtain ⟨i5, h5, h⟩ := ok_bind_inv h
  obtain ⟨i6, h6, h⟩ := ok_bind_inv h
  obtain ⟨p, h7, h⟩ := ok_bind_inv h
  obtain ⟨a2, back⟩ := p
  obtain ⟨-, e70, e71⟩ := arr_index_mut_inv h7
  dsimp only at h e70 e71
  obtain ⟨q, h8, h⟩ := ok_bind_inv h
  obtain ⟨u, back1⟩ := q
  obtain ⟨-, -, e81⟩ := arr_index_mut_inv h8
  dsimp only at h e81
  obtain ⟨l1, e1⟩ := arr_index_inv h1
  obtain ⟨-, e2⟩ := arr_index_inv h2
  obtain ⟨-, e3⟩ := arr_index_inv h3
  obtain ⟨-, e4⟩ := arr_index_inv h4
  obtain ⟨l5, e5⟩ := arr_index_inv h5
  have la : a.val < 3 := by simpa using l1
  have lp : (IScalar.hcast .Usize i4).val < 64 := by rw [e4] at l5; simpa using l5
  have hv : i6.val = ((s.crs.val[a.val]!).val[(IScalar.hcast .Usize i4).val]!).val + 1 := by
    rw [iadd_inv h6, e5, e4]; rfl
  have l3 : ∀ x : Std.Array Std.I32 3#usize, a.val < x.val.length := fun x => by simp; omega
  have erow : back (back1 i6) = s.crs.set a ((s.crs.val[a.val]!).set (IScalar.hcast .Usize i4) i6) := by
    rw [e71, e81, e70]
  have key : ∀ (lo hi de : Std.I32),
      ((mn, mx, df, IScalar.hcast .Usize i4),
        ({ s with crs := back (back1 i6), cmn := s.cmn.set a lo, cmx := s.cmx.set a hi,
                  cdef := s.cdef.set a de } : Srch)) = ((smn, smx, sdef, pl), s1) →
      a.val < 3 ∧ pl.val < 64 ∧ smn = s.cmn.val[a.val]! ∧ smx = s.cmx.val[a.val]! ∧
      sdef = s.cdef.val[a.val]! ∧
      ∃ v lo hi de : Std.I32, v.val = ((s.crs.val[a.val]!).val[pl.val]!).val + 1 ∧
        s1 = { s with crs := s.crs.set a ((s.crs.val[a.val]!).set pl v), cmn := s.cmn.set a lo,
                      cmx := s.cmx.set a hi, cdef := s.cdef.set a de } := by
    intro lo hi de e
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, e⟩ := e
    exact ⟨la, lp, e1, e2, e3, i6, lo, hi, de, hv, by rw [← e, erow]⟩
  have kmn : s.cmn.set a (s.cmn.val[a.val]!) = s.cmn := arr_set_bang_self _ _ (l3 _)
  have kmx : s.cmx.set a (s.cmx.val[a.val]!) = s.cmx := arr_set_bang_self _ _ (l3 _)
  split at h
  · obtain ⟨q2, h9, h⟩ := ok_bind_inv h
    obtain ⟨u2, back2⟩ := q2
    obtain ⟨-, -, e91⟩ := arr_index_mut_inv h9
    dsimp only at h e91
    split at h
    · obtain ⟨a3, h10, h⟩ := ok_bind_inv h
      obtain ⟨i7, -, h⟩ := ok_bind_inv h
      obtain ⟨a7, h11, h⟩ := ok_bind_inv h
      have h12 := Aeneas.Std.Result.ok_injective h
      rw [e91, (arr_update_inv h10).2, (arr_update_inv h11).2] at h12
      exact key _ _ _ h12
    · obtain ⟨i7, -, h⟩ := ok_bind_inv h
      obtain ⟨a7, h11, h⟩ := ok_bind_inv h
      have h12 := Aeneas.Std.Result.ok_injective h
      rw [e91, (arr_update_inv h11).2] at h12
      refine key c2 (s.cmx.val[a.val]!) i7 ?_
      rw [kmx]; exact h12
  · split at h
    · obtain ⟨a3, h10, h⟩ := ok_bind_inv h
      obtain ⟨i7, -, h⟩ := ok_bind_inv h
      obtain ⟨a7, h11, h⟩ := ok_bind_inv h
      have h12 := Aeneas.Std.Result.ok_injective h
      rw [(arr_update_inv h10).2, (arr_update_inv h11).2] at h12
      refine key (s.cmn.val[a.val]!) c2 i7 ?_
      rw [kmn]; exact h12
    · obtain ⟨i7, -, h⟩ := ok_bind_inv h
      obtain ⟨a7, h11, h⟩ := ok_bind_inv h
      have h12 := Aeneas.Std.Result.ok_injective h
      rw [(arr_update_inv h11).2] at h12
      refine key (s.cmn.val[a.val]!) (s.cmx.val[a.val]!) i7 ?_
      rw [kmn, kmx]; exact h12

theorem stair_step_inv {s s1 : Srch} {sd a : Std.Usize} {d from_ : Std.I32} {sv : u2rs.search.StairSave}
    (h : u2rs.search.Search.stair_step s sd a d from_ = ok (sv, s1)) :
    sd.val < 2 ∧ a.val < 3 ∧
    s1 = { s with cdef := s1.cdef, badl := s1.badl, runm := s1.runm } ∧
    (∀ j, j < 3 → sv.rm.val[j]! = (s.runm.val[sd.val]!).val[j]!) ∧
    (∀ j, j < 3 → sv.cd.val[j]! = s.cdef.val[j]!) ∧
    s1.cdef.val[a.val]! = s.cdef.val[a.val]! ∧
    (∀ j, j < 3 → -1 ≤ (sv.lev.val[j]!).val ∧ (sv.lev.val[j]!).val < 64) ∧
    (∀ j, j < 3 → ∀ i, i < 64 → ((s1.badl.val[j]!).val[i]!).val =
      badN s j i + (if (i : Int) = (sv.lev.val[j]!).val then 1 else 0)) ∧
    (∀ sd', sd' < 2 → sd' ≠ sd.val → s1.runm.val[sd']! = s.runm.val[sd']!) := by
  unfold u2rs.search.Search.stair_step at h
  obtain ⟨⟨s0, rm, cd⟩, h0, h⟩ := ok_bind_inv h
  try simp only [Std.uncurry_apply_pair] at h
  obtain ⟨p, hm, h⟩ := ok_bind_inv h
  obtain ⟨a6, back⟩ := p
  obtain ⟨lsd, e60, e61⟩ := arr_index_mut_inv hm
  dsimp only at h e60 e61
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨a7, h7, h⟩ := ok_bind_inv h
  obtain ⟨la', e7⟩ := arr_update_inv h7
  obtain ⟨⟨a9, a10, a11, a12⟩, hloop, hfin⟩ := ok_bind_inv h
  have hsd : sd.val < 2 := by
    have e : ∀ x : Std.Array (Std.Array Std.I32 3#usize) 2#usize, x.val.length = 2 := fun x => by simp
    have := lsd; rwa [e] at this
  have hs := stair_loop0_spec s sd hsd
  rw [h0, WP.spec_ok] at hs
  obtain ⟨es, hrm, hcd⟩ := hs
  dsimp only at es hrm hcd
  subst es
  have ha : a.val < 3 := by
    have := la'; rw [e60] at this; simpa using this
  have e8 : back a7 = s0.runm.set sd ((s0.runm.val[sd.val]!).set a 0#i32) := by
    rw [e61, e7, e60]
  have h9 := Aeneas.Std.Result.ok_injective hfin
  rw [Prod.mk.injEq] at h9
  obtain ⟨rfl, rfl⟩ := h9
  have hsdl : sd.val < s0.runm.val.length := by simp; omega
  -- the second loop
  let Inv : (Std.Array Std.I32 3#usize) × (Std.Array (Std.Array Std.U8 64#usize) 3#usize) ×
      (Std.Array (Std.Array Std.I32 3#usize) 2#usize) × (Std.Array Std.I32 3#usize) × Std.Usize → Prop :=
    fun p => p.2.2.2.2.val ≤ 3 ∧
      (∀ sd', sd' < 2 → sd' ≠ sd.val → p.2.2.1.val[sd']! = s0.runm.val[sd']!) ∧
      p.1.val[a.val]! = s0.cdef.val[a.val]! ∧
      (∀ j, j < 3 → p.2.2.2.2.val ≤ j → (p.2.2.2.1.val[j]!).val = -1) ∧
      (∀ j, j < 3 → -1 ≤ (p.2.2.2.1.val[j]!).val ∧ (p.2.2.2.1.val[j]!).val < 64) ∧
      (∀ j, j < 3 → ∀ i, i < 64 → ((p.2.1.val[j]!).val[i]!).val =
        badN s0 j i + (if (i : Int) = (p.2.2.2.1.val[j]!).val then 1 else 0))
  let Post : (Std.Array Std.I32 3#usize) × (Std.Array (Std.Array Std.U8 64#usize) 3#usize) ×
      (Std.Array (Std.Array Std.I32 3#usize) 2#usize) × (Std.Array Std.I32 3#usize) → Prop :=
    fun q => (∀ sd', sd' < 2 → sd' ≠ sd.val → q.2.2.1.val[sd']! = s0.runm.val[sd']!) ∧
      q.1.val[a.val]! = s0.cdef.val[a.val]! ∧
      (∀ j, j < 3 → -1 ≤ (q.2.2.2.val[j]!).val ∧ (q.2.2.2.val[j]!).val < 64) ∧
      (∀ j, j < 3 → ∀ i, i < 64 → ((q.2.1.val[j]!).val[i]!).val =
        badN s0 j i + (if (i : Int) = (q.2.2.2.val[j]!).val then 1 else 0))
  have hm1 : ∀ j : Nat, j < 3 → ((Array.repeat 3#usize (-1)#i32).val[j]!).val = -1 := by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  have hpost : Post (a9, a10, a11, a12) := by
    unfold u2rs.search.Search.stair_step_loop1 at hloop
    refine U2rs.Main.loop_ok_inv _ Inv Post ?_ _ _ ?_ hloop
    swap
    · refine ⟨by simp, ?_, rfl, ?_, ?_, ?_⟩
      · intro sd' h1 h2
        dsimp only
        rw [e8, arr_get_set _ _ _ _ hsdl, if_neg h2]
      · intro j hj _; exact hm1 j hj
      · intro j hj; dsimp only; rw [hm1 j hj]; omega
      · intro j hj i hi
        dsimp only
        rw [hm1 j hj, if_neg (by omega), Nat.add_zero]; rfl
    rintro ⟨cdf, bdl, rn, lev, b⟩ cf ⟨k1, k2, k3, k4, k5, k6⟩ hb
    dsimp only at k1 k2 k3 k4 k5 k6 hb
    unfold u2rs.search.Search.stair_step_loop1.body at hb
    split at hb
    swap
    · rw [← Aeneas.Std.Result.ok_injective hb]
      exact ⟨k2, k3, k5, k6⟩
    rename_i hlt
    have hb3 : b.val < 3 := by scalar_tac
    obtain ⟨⟨q1, q2, q3, q4⟩, hin, hb⟩ := ok_bind_inv hb
    obtain ⟨b', hb', hb⟩ := ok_bind_inv hb
    have eb := usize_succ_inv hb'
    rw [← Aeneas.Std.Result.ok_injective hb]
    have hQ : (∀ sd', sd' < 2 → sd' ≠ sd.val → q3.val[sd']! = s0.runm.val[sd']!) ∧
        q1.val[a.val]! = s0.cdef.val[a.val]! ∧
        (∀ j, j < 3 → b.val + 1 ≤ j → (q4.val[j]!).val = -1) ∧
        (∀ j, j < 3 → -1 ≤ (q4.val[j]!).val ∧ (q4.val[j]!).val < 64) ∧
        (∀ j, j < 3 → ∀ i, i < 64 → ((q2.val[j]!).val[i]!).val =
          badN s0 j i + (if (i : Int) = (q4.val[j]!).val then 1 else 0)) := by
      have k4' : ∀ j, j < 3 → b.val + 1 ≤ j → (lev.val[j]!).val = -1 := fun j hj h => k4 j hj (by omega)
      have same : (cdf, bdl, rn, lev) = (q1, q2, q3, q4) →
          (∀ sd', sd' < 2 → sd' ≠ sd.val → q3.val[sd']! = s0.runm.val[sd']!) ∧
          q1.val[a.val]! = s0.cdef.val[a.val]! ∧
          (∀ j, j < 3 → b.val + 1 ≤ j → (q4.val[j]!).val = -1) ∧
          (∀ j, j < 3 → -1 ≤ (q4.val[j]!).val ∧ (q4.val[j]!).val < 64) ∧
          (∀ j, j < 3 → ∀ i, i < 64 → ((q2.val[j]!).val[i]!).val =
            badN s0 j i + (if (i : Int) = (q4.val[j]!).val then 1 else 0)) := by
        intro e
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        exact ⟨k2, k3, k4', k5, k6⟩
      split at hin
      swap
      · exact same (Aeneas.Std.Result.ok_injective hin)
      rename_i hne
      have hba : b.val ≠ a.val := fun h => by
        have : b = a := UScalar.eq_of_val_eq h
        simp [this] at hne
      obtain ⟨a26, -, hin⟩ := ok_bind_inv hin
      obtain ⟨old, -, hin⟩ := ok_bind_inv hin
      obtain ⟨i11, -, hin⟩ := ok_bind_inv hin
      simp only [lift, bind_ok] at hin
      obtain ⟨p, hm, hin⟩ := ok_bind_inv hin
      obtain ⟨a27, bk⟩ := p
      obtain ⟨-, e270, e271⟩ := arr_index_mut_inv hm
      try dsimp only at hin e270 e271
      obtain ⟨q, hm', hin⟩ := ok_bind_inv hin
      obtain ⟨uu, bk1⟩ := q
      try dsimp only at hin
      obtain ⟨-, -, e281⟩ := arr_index_mut_inv hm'
      dsimp only at e281
      have hrun : ∀ (nw : Std.I32) (sd' : Nat), sd' < 2 → sd' ≠ sd.val →
          (bk (bk1 nw)).val[sd']! = s0.runm.val[sd']! := by
        intro nw sd' h1 h2
        have l : sd.val < rn.val.length := by simp; omega
        rw [e271, arr_get_set _ _ _ _ l, if_neg h2]
        exact k2 sd' h1 h2
      have onlyrun : ∀ nw : Std.I32, (cdf, bdl, bk (bk1 nw), lev) = (q1, q2, q3, q4) →
          (∀ sd', sd' < 2 → sd' ≠ sd.val → q3.val[sd']! = s0.runm.val[sd']!) ∧
          q1.val[a.val]! = s0.cdef.val[a.val]! ∧
          (∀ j, j < 3 → b.val + 1 ≤ j → (q4.val[j]!).val = -1) ∧
          (∀ j, j < 3 → -1 ≤ (q4.val[j]!).val ∧ (q4.val[j]!).val < 64) ∧
          (∀ j, j < 3 → ∀ i, i < 64 → ((q2.val[j]!).val[i]!).val =
            badN s0 j i + (if (i : Int) = (q4.val[j]!).val then 1 else 0)) := by
        intro nw e
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        exact ⟨hrun nw, k3, k4', k5, k6⟩
      obtain ⟨b3, -, hin⟩ := ok_bind_inv hin
      split at hin
      · exact onlyrun _ (Aeneas.Std.Result.ok_injective hin)
      obtain ⟨b4, -, hin⟩ := ok_bind_inv hin
      split at hin
      swap
      · exact onlyrun _ (Aeneas.Std.Result.ok_injective hin)
      obtain ⟨i13, -, hin⟩ := ok_bind_inv hin
      obtain ⟨c1, -, hin⟩ := ok_bind_inv hin
      obtain ⟨a28, hi28, hin⟩ := ok_bind_inv hin
      obtain ⟨i15, hi15, hin⟩ := ok_bind_inv hin
      obtain ⟨i16, hi16, hin⟩ := ok_bind_inv hin
      obtain ⟨p2, hm2, hin⟩ := ok_bind_inv hin
      obtain ⟨a29, bk2⟩ := p2
      obtain ⟨lb, e290, e291⟩ := arr_index_mut_inv hm2
      dsimp only at hin e290 e291
      obtain ⟨a30, h30, hin⟩ := ok_bind_inv hin
      obtain ⟨a31, h31, hin⟩ := ok_bind_inv hin
      obtain ⟨i17, -, hin⟩ := ok_bind_inv hin
      obtain ⟨a35, h35, hin⟩ := ok_bind_inv hin
      have e := Aeneas.Std.Result.ok_injective hin
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      obtain ⟨-, e28⟩ := arr_index_inv hi28
      obtain ⟨l15, e15⟩ := arr_index_inv hi15
      obtain ⟨-, e30⟩ := arr_update_inv h30
      obtain ⟨-, e31⟩ := arr_update_inv h31
      obtain ⟨-, e35⟩ := arr_update_inv h35
      have h64 : (IScalar.hcast .Usize c1).val < 64 := by rw [e28] at l15; simpa using l15
      obtain ⟨c10, c11⟩ := hcast_idx_inv c1 (by omega)
      have hc64 : c1.val < 64 := by omega
      have lbl : b.val < lev.val.length := by simp; omega
      have lbc : b.val < cdf.val.length := by simp; omega
      have hlb : (lev.val[b.val]!).val = -1 := k4 b.val hb3 (by omega)
      refine ⟨hrun _, ?_, ?_, ?_, ?_⟩
      · rw [e35, arr_get_set _ _ _ _ lbc, if_neg (Ne.symm hba)]
        exact k3
      · intro j hj hle
        rw [e31, arr_get_set _ _ _ _ lbl, if_neg (by omega)]
        exact k4' j hj hle
      · intro j hj
        rw [e31, arr_get_set _ _ _ _ lbl]
        split
        · omega
        · exact k5 j hj
      · intro j hj i hi
        rw [e31, arr_get_set _ _ _ _ lbl, e291, arr_get_set _ _ _ _ lb]
        by_cases hjb : j = b.val
        swap
        · rw [if_neg hjb, if_neg hjb]; exact k6 j hj i hi
        rw [if_pos hjb, if_pos hjb, e30, arr_get_set _ _ _ _ (by rw [e290]; simpa using h64), hjb]
        have hb64 : ∀ i, i < 64 → ((bdl.val[b.val]!).val[i]!).val = badN s0 b.val i := by
          intro i hi
          have := k6 b.val hb3 i hi
          rwa [hlb, if_neg (by omega), Nat.add_zero] at this
        by_cases hic : i = (IScalar.hcast .Usize c1).val
        · rw [if_pos hic, if_pos (by omega), u8_succ_inv hi16, e15, e28, hb64 _ h64, hic]
        · rw [if_neg hic, if_neg (by omega), e290, Nat.add_zero]
          exact hb64 i hi
    obtain ⟨r1, r2, r3, r4, r5⟩ := hQ
    exact ⟨by dsimp only; omega, r1, r2, fun j hj h => r3 j hj (by dsimp only at h; omega), r4, r5⟩
  obtain ⟨p1, p2, p3, p4⟩ := hpost
  exact ⟨hsd, ha, rfl, hrm, hcd, p2, p3, p4, p1⟩

/-- the check that `stair_step_inv` is what `stair_undo_spec` needs -/
theorem stair_undo_of_step {s s1 t y : Srch} {sd a : Std.Usize} {d from_ : Std.I32} {sv : u2rs.search.StairSave}
    (h : u2rs.search.Search.stair_step s sd a d from_ = ok (sv, s1))
    (e1 : t.cdef = s1.cdef) (e2 : t.badl = s1.badl) (e3 : t.runm = s1.runm)
    (hy : u2rs.search.Search.stair_undo t sd a sv = ok y) :
    y = { t with cdef := s.cdef, badl := s.badl, runm := s.runm } := by
  obtain ⟨h1, h2, -, hrm, hcd, hca, hlev, hbad, hrun⟩ := stair_step_inv h
  have := stair_undo_spec s t sd a h1 h2 sv s.cdef hrm (fun j hj _ => hcd j hj) (by rw [e1]; exact hca) hlev
    (by rw [e2]; exact hbad) (by rw [e3]; exact hrun)
  rw [hy, WP.spec_ok] at this
  exact this

theorem plane_undo_of_step {s s1 t y : Srch} {a : Std.Usize} {d from_ smn smx sdef : Std.I32} {pl : Std.Usize}
    (h : u2rs.search.Search.plane_step s a d from_ = ok ((smn, smx, sdef, pl), s1))
    (e1 : t.crs = s1.crs) (e2 : t.cmn = s1.cmn) (e3 : t.cmx = s1.cmx)
    (e4 : ∀ j, j < 3 → j ≠ a.val → t.cdef.val[j]! = s.cdef.val[j]!)
    (hy : u2rs.search.Search.plane_undo t a smn smx sdef pl = ok y) :
    y = { t with crs := s.crs, cmn := s.cmn, cmx := s.cmx, cdef := s.cdef } := by
  obtain ⟨ha, hpl, rfl, rfl, rfl, v, lo, hi, de, hv, e⟩ := plane_step_inv h
  obtain ⟨-, -, v', hv', rfl⟩ := plane_undo_inv hy
  have la : ∀ {α : Type} (x : Std.Array α 3#usize), a.val < x.val.length := by intro α x; simp; omega
  have c1 : t.crs = s.crs.set a ((s.crs.val[a.val]!).set pl v) := by rw [e1, e]
  have c2 : t.cmn = s.cmn.set a lo := by rw [e2, e]
  have c3 : t.cmx = s.cmx.set a hi := by rw [e3, e]
  have row : t.crs.val[a.val]! = (s.crs.val[a.val]!).set pl v := by
    rw [c1, arr_get_set _ _ _ _ (la _), if_pos rfl]
  have ev : v' = (s.crs.val[a.val]!).val[pl.val]! := by
    apply IScalar.eq_of_val_eq
    rw [hv', row, arr_get_set _ _ _ _ (by simp; omega), if_pos rfl, hv]; omega
  have k1 : t.crs.set a ((t.crs.val[a.val]!).set pl v') = s.crs := by
    apply arr_ext_bang; intro j hj
    rw [arr_get_set _ _ _ _ (la _)]
    split
    · rename_i hja; subst hja
      rw [row, ev]
      apply arr_ext_bang; intro i hi
      rw [arr_get_set _ _ _ _ (by simp; omega), arr_get_set _ _ _ _ (by simp; omega)]
      split
      · rename_i h; rw [h]
      · rfl
    · rename_i hja; rw [c1, arr_get_set _ _ _ _ (la _), if_neg hja]
  have k2 : t.cmn.set a s.cmn.val[a.val]! = s.cmn := by
    apply arr_ext_bang; intro j hj
    rw [arr_get_set _ _ _ _ (la _), c2, arr_get_set _ _ _ _ (la _)]; split
    · rename_i h; rw [h]
    · rfl
  have k3 : t.cmx.set a s.cmx.val[a.val]! = s.cmx := by
    apply arr_ext_bang; intro j hj
    rw [arr_get_set _ _ _ _ (la _), c3, arr_get_set _ _ _ _ (la _)]; split
    · rename_i h; rw [h]
    · rfl
  have k4 : t.cdef.set a s.cdef.val[a.val]! = s.cdef := by
    apply arr_ext_bang; intro j hj
    rw [arr_get_set _ _ _ _ (la _)]; split
    · rename_i h; rw [h]
    · rename_i h; exact e4 j (by simpa using hj) h
  rw [k1, k2, k3, k4]

theorem prime_in_inv {s s1 : Srch} {side d from_ r : Std.I32} {au : Std.Usize} {pv : u2rs.search.PrimeSave}
    (h : u2rs.search.Search.step_prime_in s side d au from_ r = ok (pv, s1)) :
    PlaneOnly s s1 ∧ (pv.ok = false → s1 = s) ∧
    (pv.ok = true → ∀ x y : Srch, x.c = s.c → SameStair s1 x →
      u2rs.search.Search.step_prime_out x side au pv = ok y → y = putPlane s x) := by
  unfold u2rs.search.Search.step_prime_in at h
  by_cases hp : s.c.prime = true
  swap
  · rw [if_neg hp] at h
    have h' := Aeneas.Std.Result.ok_injective h
    rw [Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    refine ⟨rfl, fun _ => rfl, fun _ x y hc hx hy => ?_⟩
    rw [Refine.prime_out_off (by rw [hc]; simpa using hp) hy]
    obtain ⟨⟨a, b, c, d⟩, e, f⟩ := hx
    unfold putPlane; rw [← a, ← b, ← c, ← d, ← e, ← f]
  rw [if_pos hp] at h
  obtain ⟨⟨⟨smn, smx, sdef, pl⟩, s0⟩, h0, h⟩ := ok_bind_inv h
  try simp only [Std.uncurry_apply_pair] at h
  have P0 : PlaneOnly s s0 ∧ s0.badl = s.badl ∧ s0.runm = s.runm := by
    obtain ⟨-, -, -, -, -, v, lo, hi, de, -, e⟩ := plane_step_inv h0
    rw [e]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨p0, p0b, p0r⟩ := P0
  have hc0 : s0.c = s.c := by rw [p0]
  have hcd : ∀ j, j < 3 → j ≠ au.val → s0.cdef.val[j]! = s.cdef.val[j]! := by
    obtain ⟨ha, -, -, -, -, v, lo, hi, de, -, e⟩ := plane_step_inv h0
    intro j _ hj
    have l : au.val < s.cdef.val.length := by simp; omega
    rw [e]
    dsimp only
    rw [arr_get_set _ _ _ _ l, if_neg hj]
  obtain ⟨⟨s2, ss⟩, h2, h⟩ := ok_bind_inv h
  try simp only [Std.uncurry_apply_pair] at h
  obtain ⟨i4, -, h⟩ := ok_bind_inv h
  obtain ⟨i5, -, h⟩ := ok_bind_inv h
  obtain ⟨i6, -, h⟩ := ok_bind_inv h
  obtain ⟨i7, -, h⟩ := ok_bind_inv h
  obtain ⟨i8, -, h⟩ := ok_bind_inv h
  obtain ⟨i9, -, h⟩ := ok_bind_inv h
  by_cases hst : s.c.stair = true
  · rw [hc0, if_pos hst] at h2
    simp only [lift, bind_ok] at h2
    obtain ⟨⟨ss1, s3⟩, h3, h2⟩ := ok_bind_inv h2
    have e2 := Aeneas.Std.Result.ok_injective h2
    rw [Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    obtain ⟨-, -, fr, -⟩ := stair_step_inv h3
    have po : PlaneOnly s0 s3 := by
      generalize s3.cdef = x1 at fr
      generalize s3.badl = x2 at fr
      generalize s3.runm = x3 at fr
      rw [fr]; rfl
    have q1 : s3.crs = s0.crs ∧ s3.cmn = s0.cmn ∧ s3.cmx = s0.cmx := by
      generalize s3.cdef = x1 at fr
      generalize s3.badl = x2 at fr
      generalize s3.runm = x3 at fr
      rw [fr]; exact ⟨rfl, rfl, rfl⟩
    have po3 : PlaneOnly s s3 := p0.trans po
    have hc3 : s3.c = s.c := by rw [po3]
    have undo : ∀ x y z : Srch, SameStair s3 x →
        u2rs.search.Search.stair_undo x (IScalar.hcast .Usize side) au ss1 = ok y →
        u2rs.search.Search.plane_undo y au smn smx sdef pl = ok z → z = putPlane s x := by
      intro x y z hx hy hz
      have ey := stair_undo_of_step h3 hx.cdef hx.badl hx.runm hy
      have c1 : y.crs = s0.crs := by rw [ey]; exact hx.crs.trans q1.1
      have c2 : y.cmn = s0.cmn := by rw [ey]; exact hx.cmn.trans q1.2.1
      have c3 : y.cmx = s0.cmx := by rw [ey]; exact hx.cmx.trans q1.2.2
      have c4 : ∀ j, j < 3 → j ≠ au.val → y.cdef.val[j]! = s.cdef.val[j]! := by
        intro j hj hne; rw [ey]; exact hcd j hj hne
      rw [plane_undo_of_step h0 c1 c2 c3 c4 hz, ey]
      unfold putPlane
      rw [← p0b, ← p0r]
    have hs2 : SameStair s3 s3 := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    split at h
    · rw [hc3, if_pos hst] at h
      simp only [lift, bind_ok] at h
      obtain ⟨s4, h4, h⟩ := ok_bind_inv h
      obtain ⟨s5, h5, h⟩ := ok_bind_inv h
      have e := Aeneas.Std.Result.ok_injective h
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have es : s5 = s := by
        rw [undo s3 s4 s5 hs2 h4 h5]
        unfold putPlane
        rw [po3]
      subst s5
      exact ⟨rfl, fun _ => rfl, fun h => by simp at h⟩
    · have e := Aeneas.Std.Result.ok_injective h
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨po3, fun h => by simp at h, fun _ x y hc hx hy => ?_⟩
      unfold u2rs.search.Search.step_prime_out at hy
      have hxp : x.c.prime = true := by rw [hc]; exact hp
      have hxs : x.c.stair = true := by rw [hc]; exact hst
      simp only [hxp, hxs, ite_true, lift, bind_ok] at hy
      obtain ⟨⟨y1, sv1⟩, hy1, hy⟩ := ok_bind_inv hy
      obtain ⟨y2, hy2, hy1⟩ := ok_bind_inv hy1
      have e := Aeneas.Std.Result.ok_injective hy1
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      try simp only [Std.uncurry_apply_pair] at hy
      have hyc : y2.c.prime = true := by
        rw [stair_undo_of_step h3 hx.cdef hx.badl hx.runm hy2]; exact hxp
      rw [if_pos hyc] at hy
      exact undo x y2 y hx hy2 hy
  · rw [hc0, if_neg hst] at h2
    have e2 := Aeneas.Std.Result.ok_injective h2
    rw [Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    have undo : ∀ x z : Srch, SameStair s0 x →
        u2rs.search.Search.plane_undo x au smn smx sdef pl = ok z → z = putPlane s x := by
      intro x z hx hz
      have c4 : ∀ j, j < 3 → j ≠ au.val → x.cdef.val[j]! = s.cdef.val[j]! := by
        intro j hj hne; rw [hx.cdef]; exact hcd j hj hne
      rw [plane_undo_of_step h0 hx.crs hx.cmn hx.cmx c4 hz]
      unfold putPlane
      rw [← p0b, ← p0r, ← hx.badl, ← hx.runm]
    have hs0 : SameStair s0 s0 := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    have hst0 : ¬ s0.c.stair = true := by rw [hc0]; exact hst
    split at h
    · try rw [if_neg hst0] at h
      simp only [bind_ok] at h
      obtain ⟨s5, h5, h⟩ := ok_bind_inv h
      have e := Aeneas.Std.Result.ok_injective h
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have es : s5 = s := by
        rw [undo s0 s5 hs0 h5]
        unfold putPlane
        rw [p0]
      subst s5
      exact ⟨rfl, fun _ => rfl, fun h => by simp at h⟩
    · have e := Aeneas.Std.Result.ok_injective h
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨p0, fun h => by simp at h, fun _ x y hc hx hy => ?_⟩
      unfold u2rs.search.Search.step_prime_out at hy
      have hxp : x.c.prime = true := by rw [hc]; exact hp
      have hxs : ¬ x.c.stair = true := by rw [hc]; exact hst
      simp only [hxp, ite_true] at hy
      rw [if_neg hxs] at hy
      simp only [bind_ok, Std.uncurry_apply_pair] at hy
      replace hy : (if x.c.prime = true then u2rs.search.Search.plane_undo x au smn smx sdef pl else ok x) = ok y := hy
      rw [if_pos hxp] at hy
      exact undo x y hx hy

theorem plane_undo_frame {s s' : Srch} {a pl : Std.Usize} {x y z : Std.I32}
    (h : u2rs.search.Search.plane_undo s a x y z pl = ok s') : PlaneOnly s s' := by
  obtain ⟨-, -, _, -, rfl⟩ := plane_undo_inv h; rfl

/-- `step_prime_out` writes only the plane fields, from any state -/
theorem prime_out_frame {s s' : Srch} {side : Std.I32} {au : Std.Usize} {pv : u2rs.search.PrimeSave}
    (h : u2rs.search.Search.step_prime_out s side au pv = ok s') : PlaneOnly s s' := by
  have su : ∀ (x y : Srch) (sd a : Std.Usize) (sv : u2rs.search.StairSave),
      u2rs.search.Search.stair_undo x sd a sv = ok y → PlaneOnly x y := by
    intro x y sd a sv hy
    unfold u2rs.search.Search.stair_undo u2rs.search.Search.stair_undo_loop at hy
    refine U2rs.Main.loop_ok_inv _ (fun p => PlaneOnly x p.1) (fun z => PlaneOnly x z) ?_ _ _
      (PlaneOnly.refl x) hy
    rintro ⟨u, b⟩ cf hI hb
    dsimp only at hI hb
    unfold u2rs.search.Search.stair_undo_loop.body at hb
    split at hb
    swap
    · rw [← Aeneas.Std.Result.ok_injective hb]; exact hI
    obtain ⟨i, -, hb⟩ := ok_bind_inv hb
    obtain ⟨p, -, hb⟩ := ok_bind_inv hb
    obtain ⟨a1, bk⟩ := p
    try simp only [Std.uncurry_apply_pair] at hb
    obtain ⟨a2, -, hb⟩ := ok_bind_inv hb
    obtain ⟨i1, -, hb⟩ := ok_bind_inv hb
    obtain ⟨a3, -, hb⟩ := ok_bind_inv hb
    obtain ⟨a4, -, hb⟩ := ok_bind_inv hb
    obtain ⟨b1, -, hb⟩ := ok_bind_inv hb
    rw [← Aeneas.Std.Result.ok_injective hb]
    exact hI.trans rfl
  unfold u2rs.search.Search.step_prime_out at h
  obtain ⟨⟨s1, sv1⟩, h1, h⟩ := ok_bind_inv h
  have p1 : PlaneOnly s s1 := by
    split at h1
    · split at h1
      · simp only [lift, bind_ok] at h1
        obtain ⟨s2, h2, h1⟩ := ok_bind_inv h1
        have e := Aeneas.Std.Result.ok_injective h1
        rw [Prod.mk.injEq] at e
        obtain ⟨rfl, -⟩ := e
        exact su _ _ _ _ _ h2
      · have e := Aeneas.Std.Result.ok_injective h1
        rw [Prod.mk.injEq] at e
        obtain ⟨rfl, -⟩ := e
        exact PlaneOnly.refl s
    · have e := Aeneas.Std.Result.ok_injective h1
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact PlaneOnly.refl s
  try simp only [Std.uncurry_apply_pair] at h
  split at h
  · exact p1.trans (plane_undo_frame h)
  · rw [← Aeneas.Std.Result.ok_injective h]; exact p1

theorem face_frame_any {s : Srch} {side r : Std.I32} {x} (h : u2rs.search.Search.step_face s side r = ok x) :
    ∃ nlo nhi cdef, x.2 = { s with nlo := nlo, nhi := nhi, cdef := cdef } ∧ (x.1.2 = false → cdef = s.cdef) := by
  have fc : ∀ (kn dir : Std.I32) (o2 ch : Bool) (s1 : Srch),
      u2rs.search.Search.face_check s kn dir = ok ((o2, ch), s1) →
      s1 = { s with nlo := s1.nlo, nhi := s1.nhi } := by
    intro kn dir o2 ch s1 hfc
    have hH : U2rs.FaceW.H s s1 := (U2rs.FaceW.face_check_k (U2rs.FaceW.cl_H s) s kn dir (U2rs.FaceW.H.refl s) _ hfc).2
    unfold U2rs.FaceW.H at hH
    simp only [Prod.mk.injEq] at hH
    cases s; cases s1; simp_all
  have same : ∀ (o ch : Bool) (s1 : Srch), s1 = { s with nlo := s1.nlo, nhi := s1.nhi } →
      ok ((o, ch), s1) = ok x →
      ∃ nlo nhi cdef, x.2 = { s with nlo := nlo, nhi := nhi, cdef := cdef } ∧ (x.1.2 = false → cdef = s.cdef) := by
    intro o ch s1 e1 hx
    rw [← Aeneas.Std.Result.ok_injective hx]
    exact ⟨s1.nlo, s1.nhi, s.cdef, e1, fun _ => rfl⟩
  have new : ∀ (o : Bool) (s1 : Srch) (cdef : Std.Array Std.I32 3#usize),
      s1 = { s with nlo := s1.nlo, nhi := s1.nhi } → ok ((o, true), ({ s1 with cdef := cdef } : Srch)) = ok x →
      ∃ nlo nhi cdef, x.2 = { s with nlo := nlo, nhi := nhi, cdef := cdef } ∧ (x.1.2 = false → cdef = s.cdef) := by
    intro o s1 cdef e1 hx
    rw [← Aeneas.Std.Result.ok_injective hx]
    refine ⟨s1.nlo, s1.nhi, cdef, ?_, fun h => by simp at h⟩
    show ({ s1 with cdef := cdef } : Srch) = _
    generalize s1.nlo = lo at e1
    generalize s1.nhi = hi at e1
    subst e1; rfl
  unfold u2rs.search.Search.step_face at h
  split at h
  · obtain ⟨kn, -, h⟩ := ok_bind_inv h
    obtain ⟨dir, -, h⟩ := ok_bind_inv h
    obtain ⟨⟨⟨o2, ch⟩, s1⟩, hfc, h⟩ := ok_bind_inv h
    have e1 := fc _ _ _ _ _ hfc
    try simp only [Std.uncurry_apply_pair] at h
    split at h
    swap
    · exact same _ _ _ e1 h
    split at h
    swap
    · exact same _ _ _ e1 h
    split at h
    swap
    · exact same _ _ _ e1 h
    rename_i hch _
    subst hch
    obtain ⟨a, -, h⟩ := ok_bind_inv h
    obtain ⟨i, -, h⟩ := ok_bind_inv h
    obtain ⟨i1, -, h⟩ := ok_bind_inv h
    obtain ⟨i2, -, h⟩ := ok_bind_inv h
    obtain ⟨i3, -, h⟩ := ok_bind_inv h
    obtain ⟨i4, -, h⟩ := ok_bind_inv h
    obtain ⟨i5, -, h⟩ := ok_bind_inv h
    split at h
    · exact new _ _ _ e1 h
    · exact new _ _ _ e1 h
  · split at h
    swap
    · exact same _ _ s (by cases s; rfl) h
    obtain ⟨kn, -, h⟩ := ok_bind_inv h
    obtain ⟨dir, -, h⟩ := ok_bind_inv h
    obtain ⟨⟨⟨o2, ch⟩, s1⟩, hfc, h⟩ := ok_bind_inv h
    have e1 := fc _ _ _ _ _ hfc
    try simp only [Std.uncurry_apply_pair] at h
    split at h
    swap
    · exact same _ _ _ e1 h
    split at h
    swap
    · exact same _ _ _ e1 h
    split at h
    swap
    · exact same _ _ _ e1 h
    rename_i hch _
    subst hch
    obtain ⟨a, -, h⟩ := ok_bind_inv h
    obtain ⟨i, -, h⟩ := ok_bind_inv h
    obtain ⟨i1, -, h⟩ := ok_bind_inv h
    obtain ⟨i2, -, h⟩ := ok_bind_inv h
    obtain ⟨i3, -, h⟩ := ok_bind_inv h
    obtain ⟨i4, -, h⟩ := ok_bind_inv h
    obtain ⟨i5, -, h⟩ := ok_bind_inv h
    split at h
    · exact new _ _ _ e1 h
    · exact new _ _ _ e1 h

/-- the fields that a returned subtree keeps, on top of `Main.DfsRestore` -/
structure PlaneKeep (s s' : Srch) : Prop where
  crs : s'.crs = s.crs
  cmn : s'.cmn = s.cmn
  cmx : s'.cmx = s.cmx
  badl : s'.badl = s.badl
  runm : s'.runm = s.runm

theorem restore_put {s s1 s5 : Srch} (h1 : PlaneOnly s s1) (h : Main.DfsRestore s1 s5) :
    Main.DfsRestore s (putPlane s s5) := by
  unfold PlaneOnly at h1
  generalize s1.crs = a1 at h1
  generalize s1.cmn = a2 at h1
  generalize s1.cmx = a3 at h1
  generalize s1.cdef = a4 at h1
  generalize s1.badl = a5 at h1
  generalize s1.runm = a6 at h1
  subst h1
  exact { h with cdef := rfl }

/-- all that `leaf` keeps besides `DfsRestore` -/
def LeafKeep (s s' : Srch) : Prop :=
  (s'.gw, s'.collected, s'.code, s'.tst, s'.crs, s'.cmn, s'.cmx, s'.badl, s'.runm) =
    (s.gw, s.collected, s.code, s.tst, s.crs, s.cmn, s.cmx, s.badl, s.runm)

set_option maxHeartbeats 4000000 in
/-- `leaf` for every value of `-tau` -/
theorem leaf_keeps_any (s : Srch) (c : Std.I32) {s' : Srch} (hok : u2rs.search.Search.leaf s c = ok s') :
    Main.DfsRestore s s' ∧ LeafKeep s s' := by
  let G (e : Result Srch) : Prop := ∀ y, e = ok y → Main.DfsRestore s y ∧ LeafKeep s y
  have gbind : ∀ {α : Type} (x : Result α) (f : α → Result Srch), (∀ a, x = ok a → G (f a)) → G (Aeneas.Std.bind x f) := by
    intro α x f hf y hy
    obtain ⟨a, hx, ha⟩ := Main.bind_eq_ok hy
    exact hf a hx y ha
  have gite : ∀ (c : Prop) [Decidable c] (a b : Result Srch), G a → G b → G (if c then a else b) := by
    intro c _ a b ha hb; split <;> assumption
  have R : ∀ (st : u2rs.search.Stats) (red : u2rs.reducer.Reducer) (d : Std.Array Std.I32 57#usize) (p : Std.Array Std.I32 58#usize)
      (o : alloc.vec.Vec (alloc.vec.Vec Std.U8)), (∀ v ∈ s.out.val, v ∈ o.val) →
      G (ok { s with st := st, red := red, dirs := d, pos := p, out := o }) := by
    intro st red d p o ho y hy
    rw [← Aeneas.Std.Result.ok_injective hy]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, ho⟩, rfl⟩
  have key : G (u2rs.search.Search.leaf s c) := by
    unfold u2rs.search.Search.leaf
    simp only [lift, bind_ok]
    repeat' (first
      | exact R _ _ _ _ _ (fun _ h => h)
      | exact R _ _ _ _ _ (fun v h => by rw [Main.push_ok_val (by assumption)]; exact List.mem_append_left _ h)
      | (with_reducible refine gite _ _ _ ?_ ?_)
      | (with_reducible refine gbind _ _ (fun _ _ => ?_))
      | (simp only [Std.uncurry_apply_pair, Std.uncurry]))
  exact key s' hok
theorem leaf_plane {s s' : Srch} {c : Std.I32} (h : u2rs.search.Search.leaf s c = ok s') : PlaneKeep s s' := by
  have k := (leaf_keeps_any s c h).2
  unfold LeafKeep at k
  simp only [Prod.mk.injEq] at k
  obtain ⟨-, -, -, -, a, b, c, d, e⟩ := k
  exact ⟨a, b, c, d, e⟩

theorem leaf_gw_code {s s' : Srch} {c : Std.I32} (h : u2rs.search.Search.leaf s c = ok s') :
    (s'.gw, s'.collected, s'.code, s'.tst) = (s.gw, s.collected, s.code, s.tst) := by
  have k := (leaf_keeps_any s c h).2
  unfold LeafKeep at k
  simp only [Prod.mk.injEq] at k
  obtain ⟨a, b, c, d, -⟩ := k
  rw [a, b, c, d]

theorem closing_keeps {s s' : Srch} (h : u2rs.search.Search.closing s = ok s') :
    Main.DfsRestore s s' ∧ (s'.gw, s'.collected, s'.code, s'.tst) = (s.gw, s.collected, s.code, s.tst) ∧ PlaneKeep s s' := by
  let Q (y : Srch) : Prop :=
    Main.DfsRestore s y ∧ (y.gw, y.collected, y.code, y.tst) = (s.gw, s.collected, s.code, s.tst) ∧ PlaneKeep s y
  let G (e : Result Srch) : Prop := ∀ y, e = ok y → Q y
  have gbind : ∀ {α : Type} (x : Result α) (f : α → Result Srch), (∀ a, G (f a)) → G (Aeneas.Std.bind x f) := by
    intro α x f hf y hy
    obtain ⟨a, _, ha⟩ := Main.bind_eq_ok hy
    exact hf a y ha
  have gite : ∀ (c : Prop) [Decidable c] (a b : Result Srch), G a → G b → G (if c then a else b) := by
    intro c _ a b ha hb; split <;> assumption
  have gok : G (ok s) := by
    intro y hy
    rw [← Aeneas.Std.Result.ok_injective hy]
    exact ⟨Main.DfsRestore.refl s, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h0 : ∀ n : Std.U64, Main.DfsRestore s { s with st := { s.st with nodes := n } } := fun n =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
     fun _ _ _ => rfl, fun _ h => h⟩
  have key : G (u2rs.search.Search.closing s) := by
    unfold u2rs.search.Search.closing
    by_cases hp : s.c.prime = true
    · have finish : ∀ (n : Std.U64) (a : Std.Usize) (d from_ smn smx sdef : Std.I32) (pl : Std.Usize) (s1 : Srch),
          u2rs.search.Search.plane_step { s with st := { s.st with nodes := n } } a d from_ = ok ((smn, smx, sdef, pl), s1) →
          ∀ t y : Srch, Main.DfsRestore s1 t → (t.gw, t.collected, t.code, t.tst) = (s.gw, s.collected, s.code, s.tst) →
            PlaneKeep s1 t → u2rs.search.Search.plane_undo t a smn smx sdef pl = ok y → Q y := by
        intro n a d from_ smn smx sdef pl s1 h1 t y hr hg hk hu
        obtain ⟨ha, -, -, -, -, v, lo, hi, de, -, e1⟩ := plane_step_inv h1
        have po : PlaneOnly { s with st := { s.st with nodes := n } } s1 := by rw [e1]; rfl
        have bad1 : s1.badl = s.badl ∧ s1.runm = s.runm := by rw [e1]; exact ⟨rfl, rfl⟩
        have c4 : ∀ j, j < 3 → j ≠ a.val →
            t.cdef.val[j]! = ({ s with st := { s.st with nodes := n } } : Srch).cdef.val[j]! := by
          intro j _ hj
          have l : a.val < s.cdef.val.length := by simp; omega
          rw [hr.cdef, e1]
          dsimp only
          rw [arr_get_set _ _ _ _ l, if_neg hj]
        have ey := plane_undo_of_step h1 hk.crs hk.cmn hk.cmx c4 hu
        have eb : t.badl = s.badl := hk.badl.trans bad1.1
        have er : t.runm = s.runm := hk.runm.trans bad1.2
        have ey' : y = putPlane { s with st := { s.st with nodes := n } } t := by
          rw [ey]; unfold putPlane; dsimp only; rw [← eb, ← er]
        refine ⟨?_, ?_, ?_⟩
        · rw [ey']; exact (h0 n).trans (restore_put po hr)
        · rw [ey']; exact hg
        · rw [ey']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have gplane : ∀ (n : Std.U64) (a : Std.Usize) (d from_ : Std.I32)
          (f : (Std.I32 × Std.I32 × Std.I32 × Std.Usize) × Srch → Result Srch),
          (∀ smn smx sdef pl s1,
            u2rs.search.Search.plane_step { s with st := { s.st with nodes := n } } a d from_ = ok ((smn, smx, sdef, pl), s1) →
            G (f ((smn, smx, sdef, pl), s1))) →
          G (Aeneas.Std.bind (u2rs.search.Search.plane_step { s with st := { s.st with nodes := n } } a d from_) f) := by
        intro n a d from_ f hf y hy
        obtain ⟨⟨⟨smn, smx, sdef, pl⟩, s1⟩, h1, hy⟩ := Main.bind_eq_ok hy
        exact hf smn smx sdef pl s1 h1 y hy
      have gund : ∀ (n : Std.U64) (a : Std.Usize) (d from_ smn smx sdef : Std.I32) (pl : Std.Usize) (s1 : Srch),
          u2rs.search.Search.plane_step { s with st := { s.st with nodes := n } } a d from_ = ok ((smn, smx, sdef, pl), s1) →
          G (u2rs.search.Search.plane_undo s1 a smn smx sdef pl) := by
        intro n a d from_ smn smx sdef pl s1 h1 y hu
        have gw1 : (s1.gw, s1.collected, s1.code, s1.tst) = (s.gw, s.collected, s.code, s.tst) := by
          obtain ⟨-, -, -, -, -, v, lo, hi, de, -, e1⟩ := plane_step_inv h1
          rw [e1]
        exact finish _ _ _ _ _ _ _ _ _ h1 s1 y (Main.DfsRestore.refl s1) gw1 ⟨rfl, rfl, rfl, rfl, rfl⟩ hu
      have gleafp : ∀ (n : Std.U64) (a : Std.Usize) (d from_ smn smx sdef : Std.I32) (pl : Std.Usize) (s1 : Srch),
          u2rs.search.Search.plane_step { s with st := { s.st with nodes := n } } a d from_ = ok ((smn, smx, sdef, pl), s1) →
          ∀ c : Std.I32, G (Aeneas.Std.bind (u2rs.search.Search.leaf s1 c) fun s2 =>
            if s2.c.prime = true then u2rs.search.Search.plane_undo s2 a smn smx sdef pl else ok s2) := by
        intro n a d from_ smn smx sdef pl s1 h1 c y hy
        obtain ⟨s2, hl, hy⟩ := Main.bind_eq_ok hy
        have E : s1.c = s.c ∧ (s1.gw, s1.collected, s1.code, s1.tst) = (s.gw, s.collected, s.code, s.tst) := by
          obtain ⟨-, -, -, -, -, v, lo, hi, de, -, e1⟩ := plane_step_inv h1
          rw [e1]; exact ⟨rfl, rfl⟩
        have lk := (leaf_keeps_any s1 c hl).1
        have hp2 : s2.c.prime = true := by rw [lk.c, E.1]; exact hp
        rw [if_pos hp2] at hy
        exact finish _ _ _ _ _ _ _ _ _ h1 s2 y lk ((leaf_gw_code hl).trans E.2) (leaf_plane hl) hy
      simp only [hp, ite_true, lift, bind_ok]
      repeat' (first
        | with_reducible exact gok
        | (refine gplane _ _ _ _ _ (fun _ _ _ _ _ h1 => ?_); try simp only [Std.uncurry_apply_pair, Std.uncurry])
        | with_reducible exact gund _ _ _ _ _ _ _ _ _ (by assumption)
        | with_reducible exact gleafp _ _ _ _ _ _ _ _ _ (by assumption) _
        | (with_reducible refine gite _ _ _ ?_ ?_)
        | (with_reducible refine gbind _ _ (fun _ => ?_)))
    · have gleaf : ∀ (n : Std.U64) (c : Std.I32) (k : Srch → Result Srch),
          G (Aeneas.Std.bind (u2rs.search.Search.leaf { s with st := { s.st with nodes := n } } c) fun s1 =>
            if s1.c.prime = true then k s1 else ok s1) := by
        intro n c k y hy
        obtain ⟨a, ha, hy⟩ := Main.bind_eq_ok hy
        have lk := (leaf_keeps_any { s with st := { s.st with nodes := n } } c ha).1
        have lg := leaf_gw_code ha
        have lp := leaf_plane ha
        have hac : a.c = s.c := lk.c
        rw [if_neg (by rw [hac]; exact hp)] at hy
        rw [← Aeneas.Std.Result.ok_injective hy]
        exact ⟨(h0 n).trans lk, lg, ⟨lp.crs, lp.cmn, lp.cmx, lp.badl, lp.runm⟩⟩
      have hp' : s.c.prime = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ite_false, lift, bind_ok]
      repeat' (with_reducible (first
        | exact gok
        | exact gleaf _ _ _
        | (refine gite _ _ _ ?_ ?_)
        | (refine gbind _ _ (fun _ => ?_))))
  exact key s' h

end U2rs.Plane

namespace U2rs.Plane

theorem PlaneKeep.refl (s : Srch) : PlaneKeep s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem PlaneKeep.trans {a b c : Srch} (h1 : PlaneKeep a b) (h2 : PlaneKeep b c) : PlaneKeep a c :=
  ⟨h2.crs.trans h1.crs, h2.cmn.trans h1.cmn, h2.cmx.trans h1.cmx, h2.badl.trans h1.badl, h2.runm.trans h1.runm⟩

end U2rs.Plane
