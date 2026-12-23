/-
  Lean42.SortedPos -- positions in a strictly sorted list.  Step M2b of TOPHYP_PLAN.md.

  In a list that is sorted by a strict order, the elements before position `i` are exactly the elements
  smaller than the element at `i`.  This is what lets the arc of a point of the diagram be computed either by
  counting the under-passages before it in the walk (`nUnd`, ColSem.lean) or by counting the under-passages that
  are smaller in the order on positions (`Len52.arcAt`).
-/
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort

namespace Lean42

variable {α : Type}

theorem filter_split (lt : α → α → Prop) [DecidableRel lt] (hirr : ∀ a, ¬ lt a a)
    (hasymm : ∀ a b, lt a b → ¬ lt b a) (A B : List α) (a : α) (hs : (A ++ a :: B).Pairwise lt) :
    (A ++ a :: B).filter (fun q => decide (lt q a)) = A := by
  rw [List.pairwise_append, List.pairwise_cons] at hs
  obtain ⟨_, ⟨hafter, _⟩, hcross⟩ := hs
  rw [List.filter_append, List.filter_cons]
  have h1 : A.filter (fun q => decide (lt q a)) = A := by
    rw [List.filter_eq_self]
    intro q hq
    exact decide_eq_true (hcross q hq a (by simp))
  have h2 : B.filter (fun q => decide (lt q a)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro q hq
    simpa using hasymm _ _ (hafter q hq)
  rw [h1, h2]
  simp [hirr]

theorem take_eq_filter_lt (lt : α → α → Prop) [DecidableRel lt] (hirr : ∀ a, ¬ lt a a)
    (hasymm : ∀ a b, lt a b → ¬ lt b a) (L : List α) (hs : L.Pairwise lt) (i : ℕ) (hi : i < L.length) :
    L.take i = L.filter (fun q => decide (lt q L[i])) := by
  have hdec : L = L.take i ++ L[i] :: L.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i L]
    rw [List.drop_eq_getElem_cons hi]
  have h := filter_split lt hirr hasymm (L.take i) (L.drop (i + 1)) L[i] (hdec ▸ hs)
  rw [← h]
  exact (congrArg (fun M => M.filter (fun q => decide (lt q L[i]))) hdec).symm

/-! ## `mergeSort` only looks at the comparisons between elements of the list -/

theorem merge_congr (le le' : α → α → Bool) :
    ∀ (xs ys : List α), (∀ a ∈ xs, ∀ b ∈ ys, le a b = le' a b) → List.merge xs ys le = List.merge xs ys le'
  | [], ys, _ => by simp [List.merge]
  | x :: xs, [], _ => by simp [List.merge]
  | x :: xs, y :: ys, h => by
    simp only [List.merge]
    have hxy : le x y = le' x y := h x (by simp) y (by simp)
    rw [hxy]
    split
    · congr 1
      exact merge_congr le le' xs (y :: ys) fun a ha b hb => h a (by simp [ha]) b hb
    · congr 1
      exact merge_congr le le' (x :: xs) ys fun a ha b hb => h a ha b (by simp [hb])
termination_by xs ys => xs.length + ys.length

theorem mergeSort_congr (le le' : α → α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, ∀ b ∈ l, le a b = le' a b) → List.mergeSort l le = List.mergeSort l le'
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: xs, h => by
    rw [List.mergeSort, List.mergeSort]
    have hl : ∀ x ∈ (List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).1.1, x ∈ a :: b :: xs := by
      intro x hx
      rw [List.MergeSort.Internal.splitInTwo_fst] at hx
      exact List.mem_of_mem_take hx
    have hr : ∀ x ∈ (List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).2.1, x ∈ a :: b :: xs := by
      intro x hx
      rw [List.MergeSort.Internal.splitInTwo_snd] at hx
      exact List.mem_of_mem_drop hx
    have h1 := mergeSort_congr le le' (List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).1.1
      (fun x hx y hy => h x (hl x hx) y (hl y hy))
    have h2 := mergeSort_congr le le' (List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).2.1
      (fun x hx y hy => h x (hr x hx) y (hr y hy))
    rw [h1, h2]
    apply merge_congr
    intro x hx y hy
    exact h x (hl x (by simpa using hx)) y (hr y (by simpa using hy))
termination_by l => l.length
decreasing_by
  all_goals first
    | (simp [List.MergeSort.Internal.splitInTwo_fst]; omega)
    | (simp [List.MergeSort.Internal.splitInTwo_snd]; omega)

/-- sorting by a comparator that agrees with a linear order with distinct keys on the elements of the list
    gives a list that is strictly increasing in the key -/
theorem mergeSort_pairwise_lt {β : Type} [LinearOrder β] (key : α → β) (l : List α)
    (hnd : (l.map key).Nodup) (le : α → α → Bool)
    (hle : ∀ a ∈ l, ∀ b ∈ l, le a b = decide (key a ≤ key b)) :
    (List.mergeSort l le).Pairwise (fun a b => key a < key b) := by
  have h1 : List.mergeSort l le = List.mergeSort l (fun a b => decide (key a ≤ key b)) :=
    mergeSort_congr _ _ l hle
  rw [h1]
  have hs : (List.mergeSort l (fun a b => decide (key a ≤ key b))).Pairwise (fun a b => key a ≤ key b) := by
    have := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
      (fun a b c hab hbc => by simp at hab hbc ⊢; exact hab.trans hbc)
      (fun a b => by simp; exact le_total _ _) l
    simpa using this
  have hperm := List.mergeSort_perm l (fun a b => decide (key a ≤ key b))
  have hnd' : ((List.mergeSort l (fun a b => decide (key a ≤ key b))).map key).Nodup :=
    (hperm.map key).nodup_iff.2 hnd
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnd'
  refine (hs.and hnd').imp ?_
  intro a b ⟨h1, h2⟩
  exact lt_of_le_of_ne h1 h2

end Lean42
