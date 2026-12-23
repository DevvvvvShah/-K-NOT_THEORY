import L42.Search
/-! # The tree of L42's `dfs`: children as a set, occupancy restored

Pure statements about the verified search `L42.dfs` (Search.lean). No Rust here.

* `stepOpt` and `dfsStep` copy one child of `dfs` (the body of the fold lambda). `dfs_succ` unfolds
  `dfs (f+1)` into the fold over letters.
* `dfs_occ`: every call returns the occupancy array it was given. A child sets one cell and clears it again;
  the cell was free when the step was accepted, so the array comes back.
* `dfs_out_append`: `dfs` only prepends words to `out`, so the output of a call with accumulator `acc` is the
  output with an empty accumulator followed by `acc.out`.
* `mem_fold`, `mem_perm`: the words of a node are the union of the words of its children, and the order of
  the letters does not change the union. Rust tries the tail letters in the order 1,0,3,2,5,4 (PROOF_PLAN
  finding 2); `mem_perm` shows this order gives the same set. -/

set_option maxRecDepth 20000

namespace L42

namespace TreeL42

/-- the empty accumulator: no words, no counters -/
def emptyAcc : Acc := { nodes := 0, out := [] }

@[simp] theorem emptyAcc_out : emptyAcc.out = [] := rfl

/-- one child of a node: `headStep` (side 0) or `tailStep` (side 1), with the fuel of `dfs` -/
@[inline] def stepOpt (cfg : Cfg) (side fuel : Nat) (occ : Array Bool) (s : St) (d : Nat) : Option St :=
  if side == 0 then headStep occ cfg.N s d (fuel + 1) cfg.plane cfg.aotp cfg.face
  else tailStep occ cfg.N s d (fuel + 1) cfg.plane cfg.aotp cfg.face

/-- the recursive call of a child, with the gateway test of the walk search (the body of `dfsStep`) -/
def childRes (cfg : Cfg) (fuel : Nat) (occ1 : Array Bool) (s' : St) (acc : Acc) : Array Bool × Acc :=
  if cfg.gwLo ≤ fuel && fuel ≤ cfg.gwHi then
    let g := gwOk occ1 s' fuel cfg.gwLim
    let acc := { acc with gwCalls := acc.gwCalls + 1, gwStates := acc.gwStates + g.2,
                          gwDead := acc.gwDead + (if g.1 then 0 else 1) }
    if !g.1 then (occ1, acc) else dfs cfg fuel occ1 s' acc
  else dfs cfg fuel occ1 s' acc

/-- one letter `d` of the fold in `dfs`: the body of the `foldl` lambda, copied from `dfs` -/
def dfsStep (cfg : Cfg) (side fuel : Nat) (s : St) (sa : Array Bool × Acc) (d : Nat) : Array Bool × Acc :=
  let occ := sa.1
  let acc := sa.2
  match stepOpt cfg side fuel occ s d with
  | none => (occ, acc)
  | some s' =>
    let nx := if side == 0 then s'.hdE else s'.tlE
    let acc := { acc with nodes := acc.nodes + 1 }
    if s'.H + s'.T == cfg.split && key s' % cfg.M != cfg.r then (occ, acc)
    else
      let occ1 := occ.set! nx true
      let res := childRes cfg fuel occ1 s' acc
      (res.1.set! nx false, res.2)

/-- `dfs` at fuel f + 1: the leaf test when f = 0, else the fold over the six letters -/
theorem dfs_succ (cfg : Cfg) (f : Nat) (occ : Array Bool) (s : St) (acc : Acc) :
    dfs cfg (f + 1) occ s acc =
      if f == 0 then (occ, closeLeaf occ s acc)
      else
        let side := chooseSide occ cfg.N s (f + 1)
        if side == 2 then (occ, acc)
        else [0, 1, 2, 3, 4, 5].foldl (dfsStep cfg side f s) (occ, acc) := by
  rw [dfs]
  rfl

/-! ## The step: an accepted step puts a free cell at its new end -/

theorem headStep_some {occ : Array Bool} {N : Nat} {s s' : St} {d R : Nat} {pln ap fc : Bool}
    (h : headStep occ N s d R pln ap fc = some s') :
    occ.getD (mv s.hdE d) false = false ∧ s'.hdE = mv s.hdE d := by
  have hc : headCheap occ N s d R = true := by
    cases hc0 : headCheap occ N s d R
    · have h0 : headStep occ N s d R pln ap fc = none := by
        unfold headStep; simp [hc0]
      rw [h0] at h; cases h
    · rfl
  have ho : occ.getD (mv s.hdE d) false = false := by
    simp only [headCheap, Bool.and_eq_true, Bool.not_eq_true', occAt] at hc
    simpa using hc.1.1.1.2
  refine ⟨ho, ?_⟩
  unfold headStep at h
  dsimp only at h
  split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try (cases h)
  all_goals (simp_all [St.hdE])

theorem tailStep_some {occ : Array Bool} {N : Nat} {s s' : St} {d R : Nat} {pln ap fc : Bool}
    (h : tailStep occ N s d R pln ap fc = some s') :
    occ.getD (back s.tlE d) false = false ∧ s'.tlE = back s.tlE d := by
  have hc : tailCheap occ N s d R = true := by
    cases hc0 : tailCheap occ N s d R
    · have h0 : tailStep occ N s d R pln ap fc = none := by
        unfold tailStep; simp [hc0]
      rw [h0] at h; cases h
    · rfl
  have ho : occ.getD (back s.tlE d) false = false := by
    simp only [tailCheap, Bool.and_eq_true, Bool.not_eq_true', occAt] at hc
    simpa using hc.1.1.1.2
  refine ⟨ho, ?_⟩
  unfold tailStep at h
  dsimp only at h
  split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try (cases h)
  all_goals (simp_all [St.tlE])

theorem stepOpt_some {cfg : Cfg} {side fuel : Nat} {occ : Array Bool} {s s' : St} {d : Nat}
    (h : stepOpt cfg side fuel occ s d = some s') :
    occ.getD (if side == 0 then s'.hdE else s'.tlE) false = false := by
  unfold stepOpt at h
  by_cases hs : side == 0
  · rw [if_pos hs] at h
    rw [if_pos hs, (headStep_some h).2]
    exact (headStep_some h).1
  · rw [if_neg hs] at h
    rw [if_neg hs, (tailStep_some h).2]
    exact (tailStep_some h).1

theorem set_set_restore (occ : Array Bool) (nx : Nat) (h : occ.getD nx false = false) :
    (occ.set! nx true).set! nx false = occ := by
  rw [Array.set!_eq_setIfInBounds, Array.set!_eq_setIfInBounds]
  apply Array.ext
  · simp
  · intro i h1 h2
    have hi : i < occ.size := by simpa using h1
    rw [Array.getElem_setIfInBounds (by simpa using hi)]
    by_cases hx : nx = i
    · subst hx
      simp only [ite_true] at *
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] at h
      simpa using h.symm
    · rw [Array.getElem_setIfInBounds (by simpa using hi)]
      simp [hx]

/-! ## Occupancy is restored -/

theorem childRes_fst (cfg : Cfg) (f : Nat) (ih : ∀ (occ : Array Bool) (s : St) (acc : Acc), (dfs cfg f occ s acc).1 = occ)
    (occ1 : Array Bool) (s' : St) (acc : Acc) : (childRes cfg f occ1 s' acc).1 = occ1 := by
  unfold childRes
  dsimp only
  split
  · split
    · rfl
    · exact ih _ _ _
  · exact ih _ _ _

theorem dfsStep_fst (cfg : Cfg) (side f : Nat) (s : St)
    (ih : ∀ (occ : Array Bool) (s : St) (acc : Acc), (dfs cfg f occ s acc).1 = occ)
    (y : Array Bool × Acc) (d : Nat) : (dfsStep cfg side f s y d).1 = y.1 := by
  unfold dfsStep
  dsimp only
  cases hs : stepOpt cfg side f y.1 s d with
  | none => simp
  | some s' =>
    dsimp only
    have hocc := stepOpt_some hs
    split
    · rfl
    · dsimp only
      rw [childRes_fst cfg f ih, set_set_restore _ _ hocc]

theorem foldl_fst (cfg : Cfg) (side f : Nat) (s : St)
    (ih : ∀ (occ : Array Bool) (s : St) (acc : Acc), (dfs cfg f occ s acc).1 = occ) :
    ∀ (L : List Nat) (x : Array Bool × Acc), (L.foldl (dfsStep cfg side f s) x).1 = x.1 := by
  intro L
  induction L with
  | nil => intro x; rfl
  | cons d L ihL =>
    intro x
    rw [List.foldl_cons, ihL, dfsStep_fst cfg side f s ih x d]

theorem dfs_occ (cfg : Cfg) : ∀ (f : Nat) (occ : Array Bool) (s : St) (acc : Acc),
    (dfs cfg f occ s acc).1 = occ := by
  intro f
  induction f with
  | zero => intro occ s acc; rw [dfs]
  | succ f ih =>
    intro occ s acc
    rw [dfs_succ]
    dsimp only
    split
    · rfl
    · split
      · rfl
      · rw [foldl_fst cfg _ f s ih]

/-! ## Output: `dfs` only prepends words -/

theorem closeLeaf_out (occ : Array Bool) (s : St) (acc : Acc) :
    (closeLeaf occ s acc).out = (closeLeaf occ s emptyAcc).out ++ acc.out := by
  unfold closeLeaf
  dsimp only
  split
  · simp [emptyAcc]
  · split
    · simp [emptyAcc]
    · simp [emptyAcc]

theorem childRes_out (cfg : Cfg) (f : Nat)
    (ih : ∀ (occ : Array Bool) (s : St) (acc : Acc), (dfs cfg f occ s acc).2.out = (dfs cfg f occ s emptyAcc).2.out ++ acc.out)
    (occ1 : Array Bool) (s' : St) (acc : Acc) :
    (childRes cfg f occ1 s' acc).2.out = (childRes cfg f occ1 s' emptyAcc).2.out ++ acc.out := by
  unfold childRes
  dsimp only
  split
  · split
    · simp
    · conv => lhs; rw [ih]
      conv => rhs; rw [ih]
      simp
  · exact ih _ _ _

theorem dfsStep_out (cfg : Cfg) (side f : Nat) (s : St)
    (ih : ∀ (occ : Array Bool) (s : St) (acc : Acc), (dfs cfg f occ s acc).2.out = (dfs cfg f occ s emptyAcc).2.out ++ acc.out)
    (occ : Array Bool) (acc : Acc) (d : Nat) :
    (dfsStep cfg side f s (occ, acc) d).2.out = (dfsStep cfg side f s (occ, emptyAcc) d).2.out ++ acc.out := by
  unfold dfsStep
  dsimp only
  cases hs : stepOpt cfg side f occ s d with
  | none => simp
  | some s' =>
    dsimp only
    split
    · simp
    · dsimp only
      conv => lhs; rw [childRes_out cfg f ih]
      conv => rhs; rw [childRes_out cfg f ih]
      simp

theorem fold_out (cfg : Cfg) (side f : Nat) (s : St)
    (ih : ∀ (occ : Array Bool) (s : St) (acc : Acc), (dfs cfg f occ s acc).2.out = (dfs cfg f occ s emptyAcc).2.out ++ acc.out)
    (ihF : ∀ (occ : Array Bool) (s : St) (acc : Acc), (dfs cfg f occ s acc).1 = occ) :
    ∀ (L : List Nat) (occ : Array Bool) (acc : Acc),
      (L.foldl (dfsStep cfg side f s) (occ, acc)).2.out =
        (L.foldl (dfsStep cfg side f s) (occ, emptyAcc)).2.out ++ acc.out := by
  intro L
  induction L with
  | nil => intro occ acc; simp
  | cons d L ihL =>
    intro occ acc
    rw [List.foldl_cons, List.foldl_cons]
    have hy1 := dfsStep_fst cfg side f s ihF (occ, acc) d
    have hy := dfsStep_out cfg side f s ih occ acc d
    have hz1 := dfsStep_fst cfg side f s ihF (occ, emptyAcc) d
    generalize hY : dfsStep cfg side f s (occ, acc) d = y at hy1 hy ⊢
    generalize hZ : dfsStep cfg side f s (occ, emptyAcc) d = z at hz1 hy ⊢
    obtain ⟨o1, a1⟩ := y
    obtain ⟨o2, a2⟩ := z
    simp only at hy1 hz1 hy ⊢
    rw [ihL o1 a1, ihL o2 a2, hy1, hz1, hy]
    simp [List.append_assoc]

/-- `dfs` only prepends: the output with accumulator `acc` is the output from an empty accumulator, then `acc.out` -/
theorem dfs_out_append (cfg : Cfg) : ∀ (f : Nat) (occ : Array Bool) (s : St) (acc : Acc),
    (dfs cfg f occ s acc).2.out = (dfs cfg f occ s emptyAcc).2.out ++ acc.out := by
  intro f
  induction f with
  | zero => intro occ s acc; simp [dfs]
  | succ f ih =>
    intro occ s acc
    rw [dfs_succ, dfs_succ]
    dsimp only
    split
    · exact closeLeaf_out _ _ _
    · split
      · simp
      · rw [fold_out cfg _ f s ih (dfs_occ cfg f)]

/-- membership in the output of the fold over a list of letters (the letters are the children of one node) -/
theorem mem_fold (cfg : Cfg) (side f : Nat) (s : St)
    (ih : ∀ (occ : Array Bool) (s : St) (acc : Acc), (dfs cfg f occ s acc).2.out = (dfs cfg f occ s emptyAcc).2.out ++ acc.out)
    (ihF : ∀ (occ : Array Bool) (s : St) (acc : Acc), (dfs cfg f occ s acc).1 = occ) :
    ∀ (L : List Nat) (o : Array Bool) (a : Acc) (w : List Nat),
      w ∈ (L.foldl (dfsStep cfg side f s) (o, a)).2.out ↔
        w ∈ a.out ∨ ∃ d ∈ L, w ∈ (dfsStep cfg side f s (o, emptyAcc) d).2.out := by
  intro L
  induction L with
  | nil => intro o a w; simp
  | cons d L ihL =>
    intro o a w
    rw [List.foldl_cons]
    have hy1 := dfsStep_fst cfg side f s ihF (o, a) d
    have hy := dfsStep_out cfg side f s ih o a d
    generalize dfsStep cfg side f s (o, a) d = y at hy1 hy ⊢
    obtain ⟨o1, a1⟩ := y
    simp only at hy1 hy
    subst hy1
    rw [ihL]
    rw [hy]
    simp only [List.mem_append, List.mem_cons, exists_eq_or_imp]
    simp only [or_comm, or_assoc]

/-- the children of a node as a set: the order of the letters does not matter -/
theorem mem_perm (cfg : Cfg) (side f : Nat) (s : St)
    (ih : ∀ (occ : Array Bool) (s : St) (acc : Acc), (dfs cfg f occ s acc).2.out = (dfs cfg f occ s emptyAcc).2.out ++ acc.out)
    (ihF : ∀ (occ : Array Bool) (s : St) (acc : Acc), (dfs cfg f occ s acc).1 = occ)
    (L1 L2 : List Nat) (hp : L1.Perm L2) (o : Array Bool) (a : Acc) (w : List Nat) :
    w ∈ (L1.foldl (dfsStep cfg side f s) (o, a)).2.out ↔ w ∈ (L2.foldl (dfsStep cfg side f s) (o, a)).2.out := by
  rw [mem_fold cfg side f s ih ihF L1, mem_fold cfg side f s ih ihF L2]
  simp only [hp.mem_iff]

/-- Rust's tail order 1, 0, 3, 2, 5, 4 gives the same children as the order 0 .. 5 of L42 -/
theorem mem_rust_order (cfg : Cfg) (side f : Nat) (s : St)
    (ih : ∀ (occ : Array Bool) (s : St) (acc : Acc), (dfs cfg f occ s acc).2.out = (dfs cfg f occ s emptyAcc).2.out ++ acc.out)
    (ihF : ∀ (occ : Array Bool) (s : St) (acc : Acc), (dfs cfg f occ s acc).1 = occ)
    (o : Array Bool) (a : Acc) (w : List Nat) :
    w ∈ ([1, 0, 3, 2, 5, 4].foldl (dfsStep cfg side f s) (o, a)).2.out ↔
      w ∈ ([0, 1, 2, 3, 4, 5].foldl (dfsStep cfg side f s) (o, a)).2.out :=
  mem_perm cfg side f s ih ihF _ _ (by decide) o a w

/-- the node: for `fuel = f + 1 >= 2` with a side (not dead), the output is `acc.out` or a child's output -/
theorem dfs_children (cfg : Cfg) (f : Nat) (occ : Array Bool) (s : St) (acc : Acc) (w : List Nat)
    (hf : f ≠ 0) (hside : chooseSide occ cfg.N s (f + 1) ≠ 2) :
    w ∈ (dfs cfg (f + 1) occ s acc).2.out ↔
      w ∈ acc.out ∨ ∃ d ∈ [0, 1, 2, 3, 4, 5],
        w ∈ (dfsStep cfg (chooseSide occ cfg.N s (f + 1)) f s (occ, emptyAcc) d).2.out := by
  have hf' : (f == 0) = false := by simpa using hf
  have hs' : (chooseSide occ cfg.N s (f + 1) == 2) = false := by simpa using hside
  rw [dfs_succ]
  dsimp only
  rw [hf', hs']
  simp only [Bool.false_eq_true, ite_false]
  rw [mem_fold cfg _ f s (dfs_out_append cfg f) (dfs_occ cfg f)]


/-! ## No output word starts with `u` (letter 4)

Idea. A word `w` is output by `closeLeaf` only if `leafOk` holds. `leafOk` checks DMON4, `dir 0 < rv (dir (n-1))`.
If `dir 0 = 4` (the letter `u`), it forces `dir (n-1) = 4`. The closing relation says that the vertex `v_{n-1}` plus
`w_{n-1}` is the origin, so `v_{n-1} = ORG - 4096`, which lies below the origin (z = -1). DMON3 (in `leafOk`) says
`v_{n-1}` is allowed. Contradiction. The state invariant `TInv` gives the closing relation at each leaf. -/

/-- the invariant of a search state: lengths, the origin at the ends of both lists, letters below 6, and the
    last tail pair `(v, e)` with `mv v e = ORG` (the first tail step, kept by every later tail step) -/
def TInv (s : St) : Prop :=
  s.hp.length = s.H + 1 ∧ s.tp.length = s.T + 1 ∧ s.hd.length = s.H ∧ s.td.length = s.T ∧
  s.hp.getLast? = some ORG ∧ s.tp.getLast? = some ORG ∧
  (∀ d ∈ s.hd, d < 6) ∧ (∀ d ∈ s.td, d < 6) ∧
  (1 ≤ s.T → ∃ X Y v e, s.tp = X ++ [v, ORG] ∧ s.td = Y ++ [e] ∧ mv v e = ORG)

theorem six_cases (c : Nat) (hc : c < 6) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega

theorem mv_ORG_ne (c : Nat) (hc : c < 6) : mv ORG c ≠ ORG := by
  rcases six_cases c hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mv, ORG]

theorem back_ORG (e : Nat) (he : e < 6) : mv (back ORG e) e = ORG := by
  rcases six_cases e he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [back, rv, mv, ORG]

theorem cons_getLast (a : Nat) (l : List Nat) (h : l ≠ []) : (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs => simp [List.getLast?_cons]

/-- the head step, with the fields it changes -/
theorem headStep_spec {occ : Array Bool} {N : Nat} {s s' : St} {d R : Nat} {pln ap fc : Bool}
    (h : headStep occ N s d R pln ap fc = some s') :
    occ.getD (mv s.hdE d) false = false ∧ s'.H = s.H + 1 ∧ s'.T = s.T ∧ s'.hp = mv s.hdE d :: s.hp ∧
      s'.hd = d :: s.hd ∧ s'.tp = s.tp ∧ s'.td = s.td ∧ allowed (mv s.hdE d) = true := by
  have hc : headCheap occ N s d R = true := by
    cases hc0 : headCheap occ N s d R
    · have h0 : headStep occ N s d R pln ap fc = none := by
        unfold headStep; simp [hc0]
      rw [h0] at h; cases h
    · rfl
  have ho : occ.getD (mv s.hdE d) false = false := by
    simp only [headCheap, Bool.and_eq_true, Bool.not_eq_true', occAt] at hc
    simpa using hc.1.1.1.2
  have ha : allowed (mv s.hdE d) = true := by
    simp only [headCheap, Bool.and_eq_true, Bool.not_eq_true', occAt] at hc
    exact hc.1.1.2
  refine ⟨ho, ?_⟩
  unfold headStep at h
  dsimp only at h
  split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try (cases h)
  all_goals (simp_all [St.hdE])

theorem tailStep_spec {occ : Array Bool} {N : Nat} {s s' : St} {d R : Nat} {pln ap fc : Bool}
    (h : tailStep occ N s d R pln ap fc = some s') :
    occ.getD (back s.tlE d) false = false ∧ s'.H = s.H ∧ s'.T = s.T + 1 ∧ s'.hp = s.hp ∧
      s'.hd = s.hd ∧ s'.tp = back s.tlE d :: s.tp ∧ s'.td = d :: s.td ∧ allowed (back s.tlE d) = true := by
  have hc : tailCheap occ N s d R = true := by
    cases hc0 : tailCheap occ N s d R
    · have h0 : tailStep occ N s d R pln ap fc = none := by
        unfold tailStep; simp [hc0]
      rw [h0] at h; cases h
    · rfl
  have ho : occ.getD (back s.tlE d) false = false := by
    simp only [tailCheap, Bool.and_eq_true, Bool.not_eq_true', occAt] at hc
    simpa using hc.1.1.1.2
  have ha : allowed (back s.tlE d) = true := by
    simp only [tailCheap, Bool.and_eq_true, Bool.not_eq_true', occAt] at hc
    exact hc.1.1.2
  refine ⟨ho, ?_⟩
  unfold tailStep at h
  dsimp only at h
  split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try (cases h)
  all_goals (simp_all [St.tlE])

theorem inv_headStep {occ : Array Bool} {N : Nat} {s s' : St} {d R : Nat} {pln ap fc : Bool}
    (hI : TInv s) (hd6 : d < 6) (h : headStep occ N s d R pln ap fc = some s') : TInv s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hI
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := headStep_spec h
  unfold TInv
  simp only [h1, h2, h3, h4, h5, h6]
  refine ⟨?_, a2, ?_, a4, ?_, a6, ?_, a8, a9⟩
  · simp [a1]
  · simp [a3]
  · have hne : s.hp ≠ [] := by
      intro e; rw [e] at a1; simp at a1
    rw [cons_getLast _ _ hne]; exact a5
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hd6
    · exact a7 x hx

theorem inv_tailStep {occ : Array Bool} {N : Nat} {s s' : St} {d R : Nat} {pln ap fc : Bool}
    (hI : TInv s) (hd6 : d < 6) (h : tailStep occ N s d R pln ap fc = some s') : TInv s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hI
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := tailStep_spec h
  unfold TInv
  simp only [h1, h2, h3, h4, h5, h6]
  have hne : s.tp ≠ [] := by
    intro e; rw [e] at a2; simp at a2
  refine ⟨a1, ?_, a3, ?_, a5, ?_, a7, ?_, ?_⟩
  · simp [a2]
  · simp [a4]
  · rw [cons_getLast _ _ hne]; exact a6
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hd6
    · exact a8 x hx
  · intro _
    rcases Nat.eq_zero_or_pos s.T with hT | hT
    · have htp : s.tp = [ORG] := by
        obtain ⟨x, hx⟩ : ∃ x, s.tp = [x] := List.length_eq_one_iff.mp (by omega)
        rw [hx] at a6
        simp at a6
        rw [hx, a6]
      have htd : s.td = [] := List.eq_nil_of_length_eq_zero (by omega)
      have htl : s.tlE = ORG := by simp [St.tlE, htp]
      refine ⟨[], [], back s.tlE d, d, ?_, ?_, ?_⟩
      · simp [htp, htl]
      · simp [htd]
      · rw [htl]; exact back_ORG d hd6
    · obtain ⟨X, Y, v, e, hX, hY, hve⟩ := a9 hT
      exact ⟨back s.tlE d :: X, d :: Y, v, e, by rw [hX]; simp, by rw [hY]; simp, hve⟩

theorem stepOpt_TInv {cfg : Cfg} {side fuel : Nat} {occ : Array Bool} {s s' : St} {d : Nat}
    (hI : TInv s) (hd6 : d < 6) (h : stepOpt cfg side fuel occ s d = some s') : TInv s' := by
  unfold stepOpt at h
  by_cases hsd : side == 0
  · rw [if_pos hsd] at h
    exact inv_headStep hI hd6 h
  · rw [if_neg hsd] at h
    exact inv_tailStep hI hd6 h


theorem allowed_eq (p : Nat) (hp : p < NS) : allowed p = allowedB p := by
  unfold allowed allowedTab
  rw [Array.getD_eq_getD_getElem?]
  simp [hp]

theorem allowed_lt (p : Nat) (h : allowed p = true) : p < NS := by
  rcases Nat.lt_or_ge p NS with hlt | hge
  · exact hlt
  · exfalso
    unfold allowed allowedTab at h
    rw [Array.getD_eq_getD_getElem?] at h
    have hn : (Array.ofFn (n := NS) fun i => allowedB i.val)[p]? = none := by
      rw [Array.getElem?_eq_none]
      simp [hge]
    rw [hn] at h
    simp at h

theorem allowed_ge (p : Nat) (h : allowed p = true) : 12288 ≤ p := by
  have hlt := allowed_lt p h
  rw [allowed_eq p hlt] at h
  unfold allowedB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  unfold cz at h
  omega

theorem allowed_ORG_down : allowed (ORG - 4096) = false := by
  rw [allowed_eq _ (by decide)]
  decide

/-- the closing letter `c` (from `hdE` to `tlE`) makes the walk closed: the word `w` and the vertices `pos`
    satisfy the closing relation `mv v_{n-1} w_{n-1} = ORG` at the last index -/
theorem close_props (s : St) (hI : TInv s) (c : Nat) (hc6 : c < 6) (hc : mv s.hdE c = s.tlE) :
    2 ≤ (s.hd.reverse ++ c :: s.td).length ∧
    (s.hp.reverse ++ s.tp.dropLast).toArray.size = (s.hd.reverse ++ c :: s.td).length ∧
    (∀ d ∈ s.hd.reverse ++ c :: s.td, d < 6) ∧
    mv ((s.hp.reverse ++ s.tp.dropLast).toArray.toList.getLast?.getD 0)
       ((s.hd.reverse ++ c :: s.td).getLast?.getD 0) = ORG := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hI
  have hlw : (s.hd.reverse ++ c :: s.td).length = s.H + 1 + s.T := by
    simp only [List.length_append, List.length_reverse, List.length_cons, a3, a4]; omega
  have hlp : (s.hp.reverse ++ s.tp.dropLast).length = s.H + 1 + s.T := by
    simp only [List.length_append, List.length_reverse, List.length_dropLast, a1, a2]; omega
  have hsz : (s.hp.reverse ++ s.tp.dropLast).toArray.size = (s.hd.reverse ++ c :: s.td).length := by
    rw [List.size_toArray, hlp, hlw]
  have hl6 : ∀ d ∈ s.hd.reverse ++ c :: s.td, d < 6 := by
    intro d hd
    simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hd
    rcases hd with hd | rfl | hd
    · exact a7 d hd
    · exact hc6
    · exact a8 d hd
  have hne : s.hp ≠ [] := by
    intro e; rw [e] at a1; simp at a1
  have h2 : 2 ≤ (s.hd.reverse ++ c :: s.td).length := by
    rw [hlw]
    rcases Nat.eq_zero_or_pos (s.H + s.T) with h0 | h0
    · exfalso
      have hH0 : s.H = 0 := by omega
      have hT0 : s.T = 0 := by omega
      have htp : s.tp = [ORG] := by
        obtain ⟨x, hx⟩ : ∃ x, s.tp = [x] := List.length_eq_one_iff.mp (by omega)
        rw [hx] at a6; simp at a6; rw [hx, a6]
      have hhp : s.hp = [ORG] := by
        obtain ⟨x, hx⟩ : ∃ x, s.hp = [x] := List.length_eq_one_iff.mp (by omega)
        rw [hx] at a5; simp at a5; rw [hx, a5]
      have htl : s.tlE = ORG := by simp [St.tlE, htp]
      have hhd : s.hdE = ORG := by simp [St.hdE, hhp]
      rw [hhd, htl] at hc
      exact mv_ORG_ne c hc6 hc
    · omega
  refine ⟨h2, hsz, hl6, ?_⟩
  rcases Nat.eq_zero_or_pos s.T with hT | hT
  · have htp : s.tp = [ORG] := by
      obtain ⟨x, hx⟩ : ∃ x, s.tp = [x] := List.length_eq_one_iff.mp (by omega)
      rw [hx] at a6; simp at a6; rw [hx, a6]
    have htd : s.td = [] := List.eq_nil_of_length_eq_zero (by omega)
    have htl : s.tlE = ORG := by simp [St.tlE, htp]
    have hcl : mv (s.hp.headD ORG) c = ORG := by
      have hh : s.hdE = s.hp.headD ORG := rfl
      rw [← hh, hc, htl]
    obtain ⟨x, xs, hx⟩ : ∃ x xs, s.hp = x :: xs := by
      cases h : s.hp with
      | nil => exact absurd h hne
      | cons x xs => exact ⟨x, xs, rfl⟩
    rw [hx] at hcl
    rw [htp, htd, hx]
    simpa [List.getLast?_reverse] using hcl
  · obtain ⟨X, Y, v, e, hX, hY, hve⟩ := a9 hT
    have hdl : s.tp.dropLast = X ++ [v] := by rw [hX]; simp
    have hpl : (s.hp.reverse ++ s.tp.dropLast).toArray.toList.getLast? = some v := by
      rw [List.toList_toArray, hdl]; simp
    have hce : (c :: (Y ++ [e])).getLast? = some e := by
      rw [← List.cons_append, List.getLast?_append]; simp
    have hwl : (s.hd.reverse ++ c :: s.td).getLast? = some e := by
      rw [hY, List.getLast?_append, hce]; rfl
    rw [hpl, hwl]
    simpa using hve


/-- `leafOk` at a word with letter `u` (4) first, and the closing relation: a contradiction -/
theorem leaf_head_ne4 (occ : Array Bool) (w : List Nat) (pos : Array Nat)
    (hn : 2 ≤ w.length) (hsz : pos.size = w.length) (hl : ∀ d ∈ w, d < 6)
    (hcl : mv (pos.toList.getLast?.getD 0) (w.getLast?.getD 0) = ORG)
    (hok : leafOk occ w pos = true) : w.headD 0 ≠ 4 := by
  intro h4
  have hw0 : w.getD 0 0 = 4 := by
    cases w with
    | nil => simp at hn
    | cons x xs => simpa using h4
  have hlast : w.getLast?.getD 0 = w.getD (w.length - 1) 0 := by
    rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  have hlastp : pos.toList.getLast?.getD 0 = pos.getD (w.length - 1) 0 := by
    simp [List.getLast?_eq_getElem?, Array.getD_eq_getD_getElem?, hsz]
  have hmem : w.getD (w.length - 1) 0 ∈ w := by
    rw [List.getD_eq_getElem?_getD]
    have hlt : w.length - 1 < w.length := by omega
    simp [List.getElem?_eq_getElem hlt]
  have hx6 : w.getD (w.length - 1) 0 < 6 := hl _ hmem
  unfold leafOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨D4, -⟩, -⟩, D3⟩, -⟩, -⟩ := hok
  have e0 : 0 % w.length = 0 := Nat.zero_mod _
  have e1 : (w.length - 1) % w.length = w.length - 1 := Nat.mod_eq_of_lt (by omega)
  simp only [e0, e1, hw0] at D4
  have key : ∀ x, x < 6 → 4 < rv x → x = 4 := by
    intro x hx h
    rcases six_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rv] at h ⊢
  have hx4 : w.getD (w.length - 1) 0 = 4 := key _ hx6 D4
  have hD3 := D3 (w.length - 2) (by omega)
  have e2 : (w.length - 2 + 1) % w.length = w.length - 1 := by
    rw [show w.length - 2 + 1 = w.length - 1 by omega]; exact e1
  rw [e2] at hD3
  rw [hlast, hlastp, hx4] at hcl
  have hp : pos.getD (w.length - 1) 0 = ORG - 4096 := by
    rw [mv_4] at hcl
    omega
  rw [hp, allowed_ORG_down] at hD3
  simp at hD3


/-- a word that `closeLeaf` adds is not a word starting with `u` -/
theorem closeLeaf_no4 (occ : Array Bool) (s : St) (acc : Acc) (w : List Nat) (hI : TInv s)
    (hw : w ∈ (closeLeaf occ s acc).out) : w ∈ acc.out ∨ w.headD 0 ≠ 4 := by
  unfold closeLeaf at hw
  dsimp only at hw
  split at hw
  · exact Or.inl hw
  · rename_i c hfind
    have hcmem := List.mem_of_find?_eq_some hfind
    have hc6 : c < 6 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcmem
      rcases hcmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hcm : mv s.hdE c = s.tlE := by
      have := List.find?_some hfind
      simpa using this
    split at hw
    · rename_i hok
      simp only [List.mem_cons] at hw
      rcases hw with hw | hw
      · subst hw
        obtain ⟨h2, hsz, hl6, hcl⟩ := close_props s hI c hc6 hcm
        exact Or.inr (leaf_head_ne4 occ _ _ h2 hsz hl6 hcl hok)
      · exact Or.inl hw
    · exact Or.inl hw

/-- the statement proved by induction on the fuel: every word of `dfs` from a state `s` that is in the
    output, and is not in the accumulator, does not start with `u` -/
def PNo4 (cfg : Cfg) (f : Nat) : Prop :=
  ∀ (occ : Array Bool) (s : St) (acc : Acc) (w : List Nat), TInv s →
    w ∈ (dfs cfg f occ s acc).2.out → w ∈ acc.out ∨ w.headD 0 ≠ 4

theorem childRes_no4 (cfg : Cfg) (f : Nat) (ihP : PNo4 cfg f) (occ1 : Array Bool) (s' : St) (acc : Acc)
    (w : List Nat) (hI : TInv s') (h : w ∈ (childRes cfg f occ1 s' acc).2.out) :
    w ∈ acc.out ∨ w.headD 0 ≠ 4 := by
  unfold childRes at h
  split at h
  · dsimp only at h
    split at h
    · exact Or.inl h
    · rcases ihP occ1 s' _ w hI h with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
  · rcases ihP occ1 s' acc w hI h with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'

theorem dfsStep_no4 (cfg : Cfg) (side f : Nat) (s : St) (ihP : PNo4 cfg f) (occ : Array Bool) (acc : Acc)
    (d : Nat) (w : List Nat) (hI : TInv s) (hd6 : d < 6)
    (h : w ∈ (dfsStep cfg side f s (occ, acc) d).2.out) : w ∈ acc.out ∨ w.headD 0 ≠ 4 := by
  unfold dfsStep at h
  dsimp only at h
  split at h
  · exact Or.inl h
  · next s' hs =>
    have hI' := stepOpt_TInv hI hd6 hs
    split at h
    · exact Or.inl h
    · dsimp only at h
      exact childRes_no4 cfg f ihP _ s' { acc with nodes := acc.nodes + 1 } w hI' h

theorem PNo4_all (cfg : Cfg) : ∀ f : Nat, PNo4 cfg f := by
  intro f
  induction f with
  | zero =>
    intro occ s acc w _ h
    rw [dfs] at h
    exact Or.inl h
  | succ f ih =>
    intro occ s acc w hI h
    rw [dfs_succ] at h
    split at h
    · exact closeLeaf_no4 occ s acc w hI h
    · dsimp only at h
      split at h
      · exact Or.inl h
      · rw [mem_fold cfg _ f s (dfs_out_append cfg f) (dfs_occ cfg f)] at h
        rcases h with h | ⟨d, hd, hw⟩
        · exact Or.inl h
        · have hd6 : d < 6 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rcases dfsStep_no4 cfg _ f s ih _ emptyAcc d w hI hd6 hw with h' | h'
          · simp at h'
          · exact Or.inr h'

theorem searchPart_no4 (cfg : Cfg) (w : List Nat) (h : w ∈ (searchPart cfg).out) :
    w.head? ≠ some 4 := by
  unfold searchPart at h
  have hI0 : TInv ⟨0, 0, [ORG], [], [ORG], [], ⟨0, 0, 0⟩, [], 0⟩ := by
    unfold TInv
    refine ⟨rfl, rfl, rfl, rfl, by simp [ORG], by simp [ORG], by simp, by simp, ?_⟩
    intro h0
    exact absurd h0 (by decide)
  rcases PNo4_all cfg cfg.N _ _ _ w hI0 h with h' | h'
  · simp at h'
  · cases w with
    | nil => simp
    | cons x xs => simpa using h'


/-! ## The side rule `-alt 4 -adapt 1` as a function of the two counts -/

/-- the side of L42's `chooseSide` as a function of the length `t = H + T` of the two ends and of the two counts
    `c0` (cheap head letters) and `c1` (cheap tail letters). 0 = head, 1 = tail, 2 = dead. -/
def sideRule (t c0 c1 : Nat) : Nat :=
  if t < 4 then t % 2 else if c0 == 0 || c1 == 0 then 2 else if c1 < c0 then 1 else 0

theorem chooseSide_eq_rule (occ : Array Bool) (N : Nat) (s : St) (R : Nat) :
    chooseSide occ N s R =
      sideRule (s.H + s.T) ([0, 1, 2, 3, 4, 5].countP fun d => headCheap occ N s d R)
        ([0, 1, 2, 3, 4, 5].countP fun d => tailCheap occ N s d R) := rfl

/-- the dead case of `chooseSide`: both ends are at least 4 letters long and one side has no cheap letter -/
theorem side_dead_iff (t c0 c1 : Nat) :
    sideRule t c0 c1 = 2 ↔ 4 ≤ t ∧ (c0 = 0 ∨ c1 = 0) := by
  unfold sideRule
  by_cases ht : t < 4
  · rw [if_pos ht]
    constructor
    · intro h; omega
    · rintro ⟨h4, -⟩; omega
  · rw [if_neg ht]
    by_cases h0 : (c0 == 0 || c1 == 0) = true
    · rw [if_pos h0]
      refine ⟨fun _ => ⟨by omega, ?_⟩, fun _ => rfl⟩
      simpa [Bool.or_eq_true] using h0
    · rw [if_neg h0]
      constructor
      · intro h; split at h <;> omega
      · rintro ⟨-, h'⟩
        exfalso; apply h0
        simpa [Bool.or_eq_true] using h'

/-- the dead case of `chooseSide`: both ends are at least 4 letters long and one side has no cheap letter -/
theorem chooseSide_eq_two_iff (occ : Array Bool) (N : Nat) (s : St) (R : Nat) :
    chooseSide occ N s R = 2 ↔
      4 ≤ s.H + s.T ∧
        (([0, 1, 2, 3, 4, 5].countP fun d => headCheap occ N s d R) = 0 ∨
         ([0, 1, 2, 3, 4, 5].countP fun d => tailCheap occ N s d R) = 0) := by
  rw [chooseSide_eq_rule]
  exact side_dead_iff _ _ _

/-- the side is a function of the counts: two states with equal counts choose the same side. This is the bridge
    to Rust's side rule, whose counts `count_children` equal `countP headCheap` / `countP tailCheap`
    (`Proofs/Child.lean`, `count_children_L42`). -/
theorem chooseSide_of_counts (occ : Array Bool) (N : Nat) (s : St) (R : Nat) (c0 c1 : Nat)
    (h0 : [0, 1, 2, 3, 4, 5].countP (fun d => headCheap occ N s d R) = c0)
    (h1 : [0, 1, 2, 3, 4, 5].countP (fun d => tailCheap occ N s d R) = c1) :
    chooseSide occ N s R = sideRule (s.H + s.T) c0 c1 := by
  rw [chooseSide_eq_rule, h0, h1]

end TreeL42

end L42
