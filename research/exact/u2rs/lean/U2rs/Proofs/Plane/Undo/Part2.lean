import U2rs.Proofs.Plane.Closing
import U2rs.Proofs.Refine.FaceWGen
import U2rs.Proofs.Main
import U2rs.Proofs.Plane.Undo.Part1

/-! Part 2 of 3 of `U2rs.Proofs.Plane.Undo` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs
namespace Plane
open Lean42.Spec L42 L42.SP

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

end Plane
end U2rs
