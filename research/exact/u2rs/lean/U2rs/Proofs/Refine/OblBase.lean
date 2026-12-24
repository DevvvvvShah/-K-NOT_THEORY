import U2rs.Proofs.Main
/-! # `OblKeep`: what a test of a step keeps of the obligation tables

Kept low in the import graph: `Tau/Frame` needs it, and `Tau/Ray` (which `Refine/Enter` imports) is below
`Refine/OblKeep`. -/
set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Refine
open U2rs U2rs.Main

/-- the obligations below `n0` and the rows of `pend` other than `t` are those of `s0` -/
structure OblKeep (n0 t : Nat) (s0 x : Srch) : Prop where
  obs_len : x.obs.val.length = s0.obs.val.length
  obs_old : ∀ o < n0, x.obs.val[o]? = s0.obs.val[o]?
  nobs : n0 ≤ x.nobs.val
  pend_len : x.pend.val.length = s0.pend.val.length
  pend_old : ∀ j, j ≠ t → x.pend.val[j]? = s0.pend.val[j]?

/-- a table that differs from `v` at `oi` only -/
def At {α : Type} (v v' : alloc.vec.Vec α) (oi : Nat) : Prop :=
  v'.val.length = v.val.length ∧ ∀ o, o ≠ oi → v'.val[o]? = v.val[o]?

theorem At.refl {α : Type} (v : alloc.vec.Vec α) (oi : Nat) : At v v oi := ⟨rfl, fun _ _ => rfl⟩

theorem At.set {α : Type} {v v' : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : At v v' i.val) : At v (v'.set i x) i.val := by
  refine ⟨by rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact h.1, fun o ho => ?_⟩
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (fun e => ho e.symm)]; exact h.2 o ho

instance instInhabitedObKeep : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Std.Array.repeat 3#usize 0#i32, Std.Array.repeat 3#usize 0#u64, Std.Array.repeat 56#usize 0#i32⟩⟩

theorem mut_eq {α : Type} [Inhabited α] {v : alloc.vec.Vec α} {i : Std.Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) : ∀ z, p.2 z = v.set i z := by
  intro z; exact congrFun (vec_index_mut_inv h).2.2 z

end U2rs.Refine
