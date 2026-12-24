import U2rs.Proofs.Plane.Closing
import U2rs.Proofs.Refine.FaceWGen
import U2rs.Proofs.Main
import U2rs.Proofs.Plane.Undo.Part2

/-! Part 3 of 3 of `U2rs.Proofs.Plane.Undo` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs
namespace Plane
open Lean42.Spec L42 L42.SP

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

end Plane
end U2rs
