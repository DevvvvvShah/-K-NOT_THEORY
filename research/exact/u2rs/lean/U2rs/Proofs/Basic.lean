import U2rs.Funs
/-! # Basic facts used by all proofs: constants, list helpers, casts, `pp` and `lt` -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs

/-- `l[i]!` is `l[i]` when `i` is in range. -/
theorem gb {α} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) : l[i]! = l[i] := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem gs_self {α} [Inhabited α] (l : List α) (i : Nat) (x : α) (h : i < l.length) :
    (l.set i x)[i]! = x := by
  rw [gb _ _ (by simp; omega)]; simp

theorem gs_ne {α} [Inhabited α] (l : List α) (i j : Nat) (x : α) (h : j ≠ i) :
    (l.set i x)[j]! = l[j]! := by
  by_cases hj : j < l.length
  · rw [gb _ _ (by simp; omega), gb _ _ hj]; simp [List.getElem_set_ne (Ne.symm h)]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem list_ext_bang {α} [Inhabited α] {l1 l2 : List α} (hl : l1.length = l2.length)
    (h : ∀ j, j < l1.length → l1[j]! = l2[j]!) : l1 = l2 :=
  List.ext_getElem hl (fun j h1 h2 => by have := h j h1; rwa [gb _ _ h1, gb _ _ h2] at this)

theorem list_set_self {α} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) :
    l.set i l[i]! = l := by
  rw [gb _ _ h]; simp

@[step] theorem OFS_spec : u2rs.search.OFS ⦃ r => r.val = 60 ⦄ := by
  unfold u2rs.search.OFS u2rs.cfg.MAXN
  step*

@[step] theorem NONE_spec : u2rs.cfg.NONE ⦃ r => r.val = 1048576 ⦄ := by
  unfold u2rs.cfg.NONE; step*

@[step] theorem ORG_spec : u2rs.cfg.ORG ⦃ r => r.val = 14368 ⦄ := by
  unfold u2rs.cfg.ORG; step*

@[step] theorem NS_spec : u2rs.cfg.NS ⦃ r => r.val = 131072 ⦄ := by
  unfold u2rs.cfg.NS; step*

/-- the cast `i32 -> usize` of a non-negative number keeps its value -/
@[step] theorem hcast_usize (x : Std.I32) (h : 0 ≤ x.val) :
    lift (IScalar.hcast .Usize x) ⦃ y => y.val = x.val ⦄ :=
  IScalar.hcast_inBounds_spec .Usize x ⟨h, by scalar_tac⟩

/-- `pp k`: the position at index `k` of the head (`k >= 0`) or tail (`k <= 0`) array `pb`. -/
@[step] theorem pp_spec (s : u2rs.search.Search) (k : Std.I32) (h : -60 ≤ k.val ∧ k.val < 62) :
    u2rs.search.Search.pp s k ⦃ r => r = s.pb.val[(60 + k.val).toNat]! ⦄ := by
  unfold u2rs.search.Search.pp
  step*
  have h2 : i2.val = (60 + k.val).toNat := by omega
  subst r_post
  have hl : (60 + k.val).toNat < s.pb.val.length := by simp; omega
  simp [h2, List.getElem?_eq_getElem hl]

/-- `lt k`: the letter at index `k` of `lb`. -/
@[step] theorem lt_spec (s : u2rs.search.Search) (k : Std.I32) (h : -60 ≤ k.val ∧ k.val < 62) :
    u2rs.search.Search.lt s k ⦃ r => r = s.lb.val[(60 + k.val).toNat]! ⦄ := by
  unfold u2rs.search.Search.lt
  step*
  have h2 : i2.val = (60 + k.val).toNat := by omega
  subst r_post
  have hl : (60 + k.val).toNat < s.lb.val.length := by simp; omega
  simp [h2, List.getElem?_eq_getElem hl]

end U2rs
