/- The composed-move table of the Rust kernel (`-lib`): a decidable check of one entry, and its soundness.
   An entry is an arc `a` (letters) and a list `S` of cells relative to the first vertex of the arc.  The claim:
   a shortest polygon in normal form that contains the arc visits a cell of `S`. -/
import L42.Reduce

namespace Lean42.Spec

def zsum (v : List Nat) : Int := ((verts v).map (·.z)).sum
def ysum (v : List Nat) : Int := ((verts v).map (·.y)).sum

/-- a cell that is empty whenever no cell of `S` is a vertex, for the current arc `v` of original arc `a` -/
def freeCell (a : List Nat) (S : List V3) (v : List Nat) (q : V3) : Bool :=
  decide (q ∉ verts v) && (decide (q ∈ verts a) || decide (q ∈ S))

/-- letters i .. i+k+1 of `v` are a curtain (k = 1: a U-turn) whose cells are all empty -/
def curtainAt (a : List Nat) (S : List V3) (v : List Nat) (i k : Nat) : Bool :=
  decide (1 ≤ k) && decide (i + k + 2 ≤ v.length) &&
  ((List.range k).all fun t => decide (axis (dir v (i + t + 1)) ≠ axis (dir v i))) &&
  decide (dir v (i + k + 1) = rev (dir v i)) &&
  ((List.range (k - 1)).all fun t => freeCell a S v (vtx v (i + t + 2) - unit (dir v i)))

def curtainHit (a : List Nat) (S : List V3) (v : List Nat) : Bool :=
  (List.range v.length).any fun i => (List.range v.length).any fun k => curtainAt a S v i k

def psiLower (a v : List Nat) : Bool :=
  decide (zsum v < zsum a) || (decide (zsum v = zsum a) && decide (ysum v < ysum a))

def flipOK (a : List Nat) (S : List V3) (v : List Nat) (i : Nat) : Bool :=
  decide (1 ≤ i) && decide (i < v.length) && decide (axis (dir v (i - 1)) ≠ axis (dir v i)) &&
  freeCell a S v (vtx v (i - 1) + unit (dir v i))

/-- at most `fuel` flips inside the arc reach a curtain or a smaller potential -/
def libGood (a : List Nat) (S : List V3) : Nat → List Nat → Bool
  | 0, v => curtainHit a S v || psiLower a v
  | fuel + 1, v => curtainHit a S v || psiLower a v ||
      (List.range v.length).any fun i => flipOK a S v i && libGood a S fuel (swapAt v i)

def libEntryOk (a : List Nat) (S : List V3) : Bool := libGood a S 2 a

/-! ## Soundness -/

theorem verts_length' (w : List Nat) : (verts w).length = w.length + 1 := by
  unfold verts
  have h : ∀ (u : V3) (w : List Nat), (vertsFrom u w).length = w.length + 1 := by
    intro u w; induction w generalizing u with
    | nil => rfl
    | cons d ds ih => simp [vertsFrom, ih]
  exact h 0 w

theorem mem_verts_iff (v : List Nat) (q : V3) : q ∈ verts v ↔ ∃ j, j ≤ v.length ∧ vtx v j = q := by
  unfold vtx
  constructor
  · intro h
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
    rw [verts_length'] at hj
    exact ⟨j, by omega, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [verts_length']; omega)]; exact e⟩
  · rintro ⟨j, hj, rfl⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [verts_length']; omega)]
    exact List.getElem_mem _

/-- the vertices of a prefix -/
theorem vtx_prefix (v r : List Nat) (j : Nat) (hj : j ≤ v.length) : vtx (v ++ r) j = vtx v j := by
  induction j with
  | zero => have h0 : ∀ w : List Nat, vtx w 0 = 0 := fun w => by cases w <;> rfl
            rw [h0, h0]
  | succ j ih =>
    have d : dir (v ++ r) j = dir v j := by
      simp [dir, List.getD_eq_getElem?_getD, List.getElem?_append_left (show j < v.length by omega)]
    rw [vtx_succ (v ++ r) j (by simp; omega), vtx_succ v j (by omega), ih (by omega), d]

end Lean42.Spec
