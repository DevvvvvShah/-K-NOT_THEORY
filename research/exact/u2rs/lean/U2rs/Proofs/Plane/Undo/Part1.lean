import U2rs.Proofs.Plane.Closing
import U2rs.Proofs.Refine.FaceWGen
import U2rs.Proofs.Main

/-! Part 1 of 3 of `U2rs.Proofs.Plane.Undo` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs
namespace Refine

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

end Plane
end U2rs
