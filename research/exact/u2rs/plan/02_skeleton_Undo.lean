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

theorem plane_undo_inv {s y : Srch} {a pl : Std.Usize} {smn smx sdef : Std.I32}
    (h : u2rs.search.Search.plane_undo s a smn smx sdef pl = ok y) :
    a.val < 3 ∧ pl.val < 64 ∧ ∃ v : Std.I32, v.val = ((s.crs.val[a.val]!).val[pl.val]!).val - 1 ∧
      y = { s with crs := s.crs.set a ((s.crs.val[a.val]!).set pl v), cmn := s.cmn.set a smn,
                   cmx := s.cmx.set a smx, cdef := s.cdef.set a sdef } := by sorry

theorem plane_step_inv {s : Srch} {a : Std.Usize} {d from_ smn smx sdef : Std.I32} {pl : Std.Usize} {s1 : Srch}
    (h : u2rs.search.Search.plane_step s a d from_ = ok ((smn, smx, sdef, pl), s1)) :
    a.val < 3 ∧ pl.val < 64 ∧ smn = s.cmn.val[a.val]! ∧ smx = s.cmx.val[a.val]! ∧ sdef = s.cdef.val[a.val]! ∧
    ∃ v lo hi de : Std.I32, v.val = ((s.crs.val[a.val]!).val[pl.val]!).val + 1 ∧
      s1 = { s with crs := s.crs.set a ((s.crs.val[a.val]!).set pl v), cmn := s.cmn.set a lo,
                    cmx := s.cmx.set a hi, cdef := s.cdef.set a de } := by sorry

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
    (∀ sd', sd' < 2 → sd' ≠ sd.val → s1.runm.val[sd']! = s.runm.val[sd']!) := by sorry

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
    ∀ x y : Srch, x.c = s.c → SameStair s1 x →
      u2rs.search.Search.step_prime_out x side au pv = ok y → y = putPlane s x := by
  unfold u2rs.search.Search.step_prime_in at h
  by_cases hp : s.c.prime = true
  swap
  · rw [if_neg hp] at h
    have h' := Aeneas.Std.Result.ok_injective h
    rw [Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    refine ⟨rfl, fun _ => rfl, fun x y hc hx hy => ?_⟩
    rw [Refine.prime_out_off (by rw [hc]; simpa using hp) hy]
    obtain ⟨⟨a, b, c, d⟩, e, f⟩ := hx
    unfold putPlane; rw [← a, ← b, ← c, ← d, ← e, ← f]
  rw [if_pos hp] at h
  obtain ⟨⟨⟨smn, smx, sdef, pl⟩, s0⟩, h0, h⟩ := ok_bind_inv h
  sorry

/-- `step_prime_out` writes only the plane fields, from any state -/
theorem prime_out_frame {s s' : Srch} {side : Std.I32} {au : Std.Usize} {pv : u2rs.search.PrimeSave}
    (h : u2rs.search.Search.step_prime_out s side au pv = ok s') : PlaneOnly s s' := by sorry

theorem plane_undo_frame {s s' : Srch} {a pl : Std.Usize} {x y z : Std.I32}
    (h : u2rs.search.Search.plane_undo s a x y z pl = ok s') : PlaneOnly s s' := by
  obtain ⟨-, -, _, -, rfl⟩ := plane_undo_inv h; rfl

theorem face_frame_any {s : Srch} {side r : Std.I32} {x} (h : u2rs.search.Search.step_face s side r = ok x) :
    ∃ nlo nhi cdef, x.2 = { s with nlo := nlo, nhi := nhi, cdef := cdef } ∧ (x.1.2 = false → cdef = s.cdef) := by sorry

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

theorem leaf_plane {s s' : Srch} {c : Std.I32} (htau : s.c.tau.val = 0)
    (h : u2rs.search.Search.leaf s c = ok s') : PlaneKeep s s' := by sorry

theorem closing_keeps {s s' : Srch} (htau : s.c.tau.val = 0) (h : u2rs.search.Search.closing s = ok s') :
    Main.DfsRestore s s' ∧ (s'.gw, s'.collected, s'.code) = (s.gw, s.collected, s.code) ∧ PlaneKeep s s' := by sorry

end U2rs.Plane
