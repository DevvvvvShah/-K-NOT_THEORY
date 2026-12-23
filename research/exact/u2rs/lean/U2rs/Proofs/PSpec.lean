import U2rs.Proofs.Push
/-! # Partial-correctness specs

`PSpec m Q`: every run of `m` that returns satisfies `Q`. Used where a primitive fails on a full table
(`obs`, a row of `pend`), so that no room hypothesis is needed for runs that return. -/

open Aeneas Aeneas.Std Result

namespace U2rs

def PSpec {α : Type} (m : Result α) (Q : α → Prop) : Prop := ∀ r, m = Result.ok r → Q r

theorem PSpec.ok {α : Type} {x : α} {Q : α → Prop} (h : Q x) : PSpec (Result.ok x) Q :=
  fun r e => by rw [← Aeneas.Std.Result.ok_injective e]; exact h

theorem PSpec.bind {α β : Type} {m : Result α} {f : α → Result β} {Q : β → Prop}
    (h : ∀ v, m = Result.ok v → PSpec (f v) Q) : PSpec (Aeneas.Std.bind m f) Q := by
  intro r e
  obtain ⟨v, hv, hf⟩ := U2rs.ok_bind_inv e
  exact h v hv r hf

theorem PSpec.bind_spec {α β : Type} {m : Result α} {f : α → Result β} {P : α → Prop} {Q : β → Prop}
    (hm : m ⦃ x => P x ⦄) (h : ∀ v, P v → PSpec (f v) Q) : PSpec (Aeneas.Std.bind m f) Q := by
  refine PSpec.bind (fun v hv => h v ?_)
  rw [hv, WP.spec_ok] at hm
  exact hm

theorem PSpec.of_spec {α : Type} {m : Result α} {Q : α → Prop} (h : m ⦃ Q ⦄) : PSpec m Q := by
  intro r e
  rw [e, WP.spec_ok] at h
  exact h

theorem PSpec.mono {α : Type} {m : Result α} {P Q : α → Prop} (h : PSpec m P) (h' : ∀ x, P x → Q x) :
    PSpec m Q := fun r e => h' r (h r e)

/-- the partial rule of loops, with a measure -/
theorem PSpec.loop {α β : Type} (μ : α → Nat) (inv : α → Prop) (post : β → Prop)
    (body : α → Result (ControlFlow α β))
    (h : ∀ x, inv x → PSpec (body x) (fun r => match r with
      | .done y => post y
      | .cont x' => inv x' ∧ μ x' < μ x)) :
    ∀ x, inv x → PSpec (Aeneas.Std.loop body x) post := by
  intro x
  induction hn : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hx r e
    rw [Aeneas.Std.loop] at e
    obtain ⟨c, hb, hf⟩ := U2rs.ok_bind_inv e
    have hc := h x hx c hb
    cases c with
    | done y =>
      have : r = y := (Aeneas.Std.Result.ok_injective hf).symm
      rw [this]; exact hc
    | cont x' => exact ih (μ x') (hn ▸ hc.2) x' rfl hc.1 r hf

/-- an `index_mut` of a vector that returns was in range -/
theorem vec_index_mut_lt {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize}
    {x : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x) :
    i.val < v.val.length := by
  by_contra hc
  have hn : v.val[i.val]? = none := List.getElem?_eq_none (by omega)
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize alloc.vec.Vec.index_usize at h
  simp [hn] at h

/-- an `Array.update` that returns was in range -/
theorem array_update_inv {α : Type} {n : Std.Usize} {a b : Std.Array α n} {i : Std.Usize} {x : α}
    (h : Std.Array.update a i x = Result.ok b) : i.val < a.val.length := by
  by_contra hc
  have hn : a.val[i.val]? = none := List.getElem?_eq_none (by omega)
  unfold Std.Array.update at h
  simp [hn] at h

end U2rs
