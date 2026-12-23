import U2rs.Proofs.Refine.OblKeep
import U2rs.Proofs.Main
/-! # `upd_tau` and `leaf` with `-tau 1`: what they keep, from any state -/
set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs.Tau
open U2rs U2rs.Main U2rs.Refine

/-- `s` with the fields that `upd_tau` may write (besides `obs`, `pend`, `nobs`) taken from `x` -/
def tauPut (s x : Srch) : Srch :=
  { s with tst := x.tst, tk := x.tk, st := x.st, rayidx := x.rayidx, zr4 := x.zr4, nhi := x.nhi, cdef := x.cdef }

/-- `tau_dec` writes only `tk`, from any state -/
theorem tau_dec_frame {s s' : Srch} {d : Std.I32} (h : u2rs.search.Search.tau_dec s = ok (d, s')) :
    s' = { s with tk := s'.tk } := by sorry

/-- **the frame of `upd_tau` with `-tau 1`, from any state** -/
theorem upd_tau_frame {s s' : Srch} {t nn : Std.Usize} {r1 : Std.I32} {b : Bool × Std.Usize} (ht : s.c.tau = 1#i32)
    (h : u2rs.search.Search.upd_tau s t r1 nn = ok (b, s')) :
    s' = { tauPut s s' with obs := s'.obs, pend := s'.pend, nobs := s'.nobs } ∧
    1 ≤ t.val ∧ t.val < 58 ∧ (∀ j : Nat, j ≠ t.val → s'.tst.val[j]! = s.tst.val[j]!) ∧
    ((s'.zr4 = s.zr4 ∧ s'.cdef = s.cdef ∧ (s'.tst.val[t.val]! = s.tst.val[t.val - 1]! ∨ s'.tst.val[t.val]! = 0#i32)) ∨
     (s'.zr4 = 1#i32 ∧ s'.tst.val[t.val]! = 0#i32 ∧ s.tst.val[t.val - 1]! = (-1)#i32)) := by sorry

theorem upd_tau_obl {n0 : Nat} {s0 x y : Srch} {t nn : Std.Usize} {r1 : Std.I32} {b : Bool × Std.Usize}
    (h : OblKeep n0 t.val s0 x) (hh : u2rs.search.Search.upd_tau x t r1 nn = ok (b, y)) : OblKeep n0 t.val s0 y := by sorry

/-- `zr4` is set only when row `j` of the tau state is decided -/
def TstAt (s : Srch) (j : Nat) : Prop := s.zr4 ≠ 0#i32 → s.tst.val[j]! ≠ (-1)#i32

/-- what `tests_frame` and the recursion need: the invariant goes from row t - 1 to row t, and `cdef` changes only if `zr4` does -/
theorem tstAt_step {s s' : Srch} {t nn : Std.Usize} {r1 : Std.I32} {b : Bool × Std.Usize} (ht : s.c.tau = 1#i32)
    (hp : TstAt s (t.val - 1)) (h : u2rs.search.Search.upd_tau s t r1 nn = ok (b, s')) :
    TstAt s' t.val ∧ (s'.zr4 = s.zr4 → s'.cdef = s.cdef) := by
  obtain ⟨-, -, -, -, hc⟩ := upd_tau_frame ht h
  have z : (0#i32 : Std.I32) ≠ (-1)#i32 := by decide
  rcases hc with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · refine ⟨fun hz => ?_, fun _ => e2⟩
    rw [e1] at hz
    rcases e3 with e3 | e3 <;> rw [e3]
    · exact hp hz
    · exact z
  · refine ⟨fun _ => by rw [e2]; exact z, fun hz => ?_⟩
    exfalso
    refine hp ?_ e3
    rw [← hz, e1]; decide

/-- all that `leaf` keeps besides `DfsRestore` -/
def LeafKeep (s s' : Srch) : Prop :=
  (s'.gw, s'.collected, s'.code, s'.tst, s'.crs, s'.cmn, s'.cmx, s'.badl, s'.runm) =
    (s.gw, s.collected, s.code, s.tst, s.crs, s.cmn, s.cmx, s.badl, s.runm)

set_option maxHeartbeats 4000000 in
/-- `leaf` for every value of `-tau` -/
theorem leaf_keeps_any (s : Srch) (c : Std.I32) {s' : Srch} (hok : u2rs.search.Search.leaf s c = ok s') :
    DfsRestore s s' ∧ LeafKeep s s' := by
  let G (e : Result Srch) : Prop := ∀ y, e = ok y → DfsRestore s y ∧ LeafKeep s y
  have gbind : ∀ {α : Type} (x : Result α) (f : α → Result Srch), (∀ a, x = ok a → G (f a)) → G (Aeneas.Std.bind x f) := by
    intro α x f hf y hy
    obtain ⟨a, hx, ha⟩ := bind_eq_ok hy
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
      | exact R _ _ _ _ _ (fun v h => by rw [push_ok_val (by assumption)]; exact List.mem_append_left _ h)
      | (with_reducible refine gite _ _ _ ?_ ?_)
      | (with_reducible refine gbind _ _ (fun _ _ => ?_))
      | (simp only [Std.uncurry_apply_pair, Std.uncurry]))
  exact key s' hok
end U2rs.Tau
