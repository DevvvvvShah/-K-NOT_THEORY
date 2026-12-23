/-
  L42.MathPath.ColourCode -- proves `codeStmt : CodeStmt` (ColourDefs.lean): for the nonempty diagram of a
  polygon word, the colourings of the diagram by a linear quandle (`L42.Col.colCount`) are the colourings of its
  signed Gauss code (`colG`).

  Route.  (A) `L42.Col.diagram` as a recursion, and its properties `PosDen`, `DistinctPos` (ported from
  `Lean42.DiagramLoops`, `Lean42.DiagramSpec`).  (B) the passages of the diagram sorted along the walk, the
  under-passages, the arcs (ported from `Lean42.FoxBridge`).  (C) the arc equations of the code are the linear
  equations `qRows` of the diagram; the colourings of the code are the solutions of `qRows`, counted through
  `allVecs`.
-/
import L42.MathPath.ColourDefs
import Lean42.ColLower
import Lean42.SortedPos
import Mathlib.Data.Prod.Lex

namespace Lean42.MathPath
open Lean42 Lean42.Spec

/-! ## A. the diagram as a recursion -/

def ccd0 : L42.Col.P2 × L42.Col.P2 × Int × Int := (⟨0, 0⟩, ⟨0, 0⟩, 0, 0)

/-- the result of examining the pair of edges `a` -/
def ccPr (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (a : ℕ × ℕ) : L42.Col.PairRes :=
  L42.Col.examine a.1 a.2 (ed.getD a.1 ccd0).1 (ed.getD a.1 ccd0).2.1 (ed.getD a.2 ccd0).1 (ed.getD a.2 ccd0).2.1
    (ed.getD a.1 ccd0).2.2.1 (ed.getD a.1 ccd0).2.2.2 (ed.getD a.2 ccd0).2.2.1 (ed.getD a.2 ccd0).2.2.2

/-- two consecutive edges fold back onto each other (or one is a point) -/
def ccAdjBad (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (a : ℕ) : Prop :=
  L42.Col.sub2 (ed.getD a ccd0).2.1 (ed.getD a ccd0).1 = ⟨0, 0⟩ ∨
    L42.Col.cross2 (L42.Col.sub2 (ed.getD a ccd0).2.1 (ed.getD a ccd0).1)
        (L42.Col.sub2 (ed.getD ((a + 1) % ed.length) ccd0).2.1 (ed.getD ((a + 1) % ed.length) ccd0).1) = 0 ∧
      L42.Col.dot2 (L42.Col.sub2 (ed.getD a ccd0).2.1 (ed.getD a ccd0).1)
        (L42.Col.sub2 (ed.getD ((a + 1) % ed.length) ccd0).2.1 (ed.getD ((a + 1) % ed.length) ccd0).1) ≤ 0

instance (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) : DecidablePred (ccAdjBad ed) := fun a => by
  unfold ccAdjBad; infer_instance

/-- the second loop as a recursion -/
def ccScan (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) : List (ℕ × ℕ) → List L42.Col.Crossing →
    Option (List L42.Col.Crossing)
  | [], acc => some acc
  | a :: rest, acc =>
    match ccPr ed a with
    | L42.Col.PairRes.none => ccScan ed rest acc
    | L42.Col.PairRes.bad => none
    | L42.Col.PairRes.crossing c =>
      if acc.any (L42.Col.samePoint c) = true then none else ccScan ed rest (acc ++ [c])

/-- the body of the second loop -/
def ccBody2 (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (a : ℕ × ℕ)
    (b : MProd (Option (Option (List L42.Col.Crossing))) (List L42.Col.Crossing)) :
    Id (ForInStep (MProd (Option (Option (List L42.Col.Crossing))) (List L42.Col.Crossing))) :=
  match ccPr ed a with
  | L42.Col.PairRes.none => pure (ForInStep.yield ⟨none, b.snd⟩)
  | L42.Col.PairRes.bad => pure (ForInStep.done ⟨some none, b.snd⟩)
  | L42.Col.PairRes.crossing c =>
    if b.snd.any (L42.Col.samePoint c) = true then pure (ForInStep.done ⟨some none, b.snd⟩)
    else pure (ForInStep.yield ⟨none, b.snd ++ [c]⟩)

theorem ccBody2_none (ed) (a : ℕ × ℕ) (b) (h : ccPr ed a = L42.Col.PairRes.none) :
    ccBody2 ed a b = pure (ForInStep.yield ⟨none, b.snd⟩) := by simp [ccBody2, h]

theorem ccBody2_bad (ed) (a : ℕ × ℕ) (b) (h : ccPr ed a = L42.Col.PairRes.bad) :
    ccBody2 ed a b = pure (ForInStep.done ⟨some none, b.snd⟩) := by simp [ccBody2, h]

theorem ccBody2_crossing (ed) (a : ℕ × ℕ) (b) (c : L42.Col.Crossing) (h : ccPr ed a = L42.Col.PairRes.crossing c) :
    ccBody2 ed a b = if b.snd.any (L42.Col.samePoint c) = true then pure (ForInStep.done ⟨some none, b.snd⟩)
      else pure (ForInStep.yield ⟨none, b.snd ++ [c]⟩) := by simp [ccBody2, h]

theorem ccLoop2 (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (pairs : List (ℕ × ℕ)) (acc : List L42.Col.Crossing) :
    (fun r : MProd (Option (Option (List L42.Col.Crossing))) (List L42.Col.Crossing) =>
        match r.fst with | none => some r.snd | some a => a)
      (Id.run (forIn' (m := Id) pairs (⟨none, acc⟩ : MProd (Option (Option (List L42.Col.Crossing))) (List L42.Col.Crossing))
        (fun a _ b => ccBody2 ed a b))) = ccScan ed pairs acc := by
  induction pairs generalizing acc with
  | nil => simp [ccScan]
  | cons a rest ih =>
    simp only [List.forIn'_cons]
    cases h : ccPr ed a with
    | none =>
      rw [ccBody2_none ed a _ h]
      simp only [ccScan, h, pure_bind]
      exact ih acc
    | bad =>
      rw [ccBody2_bad ed a _ h]
      simp [ccScan, h]
    | crossing c =>
      rw [ccBody2_crossing ed a _ c h]
      simp only [ccScan, h]
      by_cases hc : acc.any (L42.Col.samePoint c) = true
      · simp [hc]
      · simp only [hc, if_false, pure_bind]
        exact ih (acc ++ [c])

/-- the body of the first loop -/
def ccBody1 (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (a : ℕ)
    (_ : MProd (Option (Option (List L42.Col.Crossing))) PUnit) :
    Id (ForInStep (MProd (Option (Option (List L42.Col.Crossing))) PUnit)) :=
  if ccAdjBad ed a then pure (ForInStep.done ⟨some none, PUnit.unit⟩)
  else pure (ForInStep.yield ⟨none, PUnit.unit⟩)

theorem ccLoop1 (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (l : List ℕ) :
    (Id.run (forIn' (m := Id) l (⟨none, PUnit.unit⟩ : MProd (Option (Option (List L42.Col.Crossing))) PUnit)
      (fun a _ b => ccBody1 ed a b))).fst = if ∃ a ∈ l, ccAdjBad ed a then some none else none := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.forIn'_cons]
    by_cases h : ccAdjBad ed a
    · have : ccBody1 ed a ⟨none, PUnit.unit⟩ = pure (ForInStep.done ⟨some none, PUnit.unit⟩) := by
        simp [ccBody1, h]
      rw [this]
      simp [h]
    · have : ccBody1 ed a ⟨none, PUnit.unit⟩ = pure (ForInStep.yield ⟨none, PUnit.unit⟩) := by
        simp [ccBody1, h]
      rw [this]
      simp only [pure_bind]
      rw [ih]
      simp [h]

/-- `L42.Col.diagram` with the two loops written through `ccBody1` and `ccBody2` -/
def ccDiagramP (D : V3) (w : List Nat) : Option (List L42.Col.Crossing) :=
  if D.x = 0 ∨ D.y = 0 ∨ D.z = 0 then none else
  match (Id.run (forIn' (m := Id) (List.range (L42.Col.edgeData D w).length)
      (⟨none, PUnit.unit⟩ : MProd (Option (Option (List L42.Col.Crossing))) PUnit)
      (fun a _ b => ccBody1 (L42.Col.edgeData D w) a b))).fst with
  | none =>
    (fun r : MProd (Option (Option (List L42.Col.Crossing))) (List L42.Col.Crossing) =>
        match r.fst with | none => some r.snd | some a => a)
      (Id.run (forIn' (m := Id) (L42.Col.nonAdjPairs (L42.Col.edgeData D w).length)
        (⟨none, []⟩ : MProd (Option (Option (List L42.Col.Crossing))) (List L42.Col.Crossing))
        (fun a _ b => ccBody2 (L42.Col.edgeData D w) a b)))
  | some a => a

theorem cc_diagram_eq_P (D : V3) (w : List Nat) : L42.Col.diagram D w = ccDiagramP D w := by
  unfold L42.Col.diagram ccDiagramP
  rfl

/-- `L42.Col.diagram` as a recursion -/
theorem cc_diagram_eq (D : V3) (w : List Nat) :
    L42.Col.diagram D w = if D.x = 0 ∨ D.y = 0 ∨ D.z = 0 then none else
      if (∃ a ∈ List.range (L42.Col.edgeData D w).length, ccAdjBad (L42.Col.edgeData D w) a) then none
      else ccScan (L42.Col.edgeData D w) (L42.Col.nonAdjPairs (L42.Col.edgeData D w).length) [] := by
  rw [cc_diagram_eq_P]
  unfold ccDiagramP
  by_cases h : D.x = 0 ∨ D.y = 0 ∨ D.z = 0
  · simp [h]
  · simp only [h, if_false]
    rw [ccLoop1]
    by_cases hb : ∃ a ∈ List.range (L42.Col.edgeData D w).length, ccAdjBad (L42.Col.edgeData D w) a
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb]
      exact ccLoop2 _ _ _

/-! ## A2. what a successful scan says -/

section geom
open L42.Col

theorem ccExamine {i j : ℕ} {p1 p2 q1 q2 : P2} {h1 h2 g1 g2 : Int} {c : Crossing}
    (h : examine i j p1 p2 q1 q2 h1 h2 g1 g2 = PairRes.crossing c) :
    ∃ tn un den : ℤ, 0 < den ∧ 0 < tn ∧ tn < den ∧ 0 < un ∧ un < den ∧
      (tn : ℚ) / den = (cross2 (sub2 q1 p1) (sub2 q2 q1) : ℚ) / (cross2 (sub2 p2 p1) (sub2 q2 q1)) ∧
      (un : ℚ) / den = (cross2 (sub2 q1 p1) (sub2 p2 p1) : ℚ) / (cross2 (sub2 p2 p1) (sub2 q2 q1)) ∧
      c.X = p1.a * den + tn * (sub2 p2 p1).a ∧ c.Y = p1.b * den + tn * (sub2 p2 p1).b ∧ c.den = den ∧
      ((c.under = ⟨i, tn, den⟩ ∧ c.over = ⟨j, un, den⟩ ∧ h1 * den + tn * (h2 - h1) < g1 * den + un * (g2 - g1)) ∨
        (c.under = ⟨j, un, den⟩ ∧ c.over = ⟨i, tn, den⟩ ∧ g1 * den + un * (g2 - g1) < h1 * den + tn * (h2 - h1))) ∧
      cross2 (sub2 p2 p1) (sub2 q2 q1) ≠ 0 := by
  unfold examine at h
  simp only at h
  split_ifs at h with h0 hs hbad1 hbad2 hbad3 hlt <;> simp only [PairRes.crossing.injEq] at h
  all_goals
    subst h
    generalize cross2 (sub2 q1 p1) (sub2 q2 q1) = A at *
    generalize cross2 (sub2 q1 p1) (sub2 p2 p1) = B at *
    generalize hC : cross2 (sub2 p2 p1) (sub2 q2 q1) = C at *
    have hC0 : (C : ℚ) ≠ 0 := by exact_mod_cast h0
    first
      | refine ⟨A * 1, B * 1, C * 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_, h0⟩
      | refine ⟨A * -1, B * -1, C * -1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_, h0⟩
    all_goals first
      | omega
      | exact Or.inl ⟨rfl, rfl, by omega⟩
      | exact Or.inr ⟨rfl, rfl, by omega⟩
      | (push_cast; field_simp)

theorem ccScan_of_diagram {D : V3} {w : List Nat} {cs : List Crossing}
    (h : L42.Col.diagram D w = some cs) :
    ccScan (edgeData D w) (nonAdjPairs (edgeData D w).length) [] = some cs := by
  rw [cc_diagram_eq] at h
  by_cases h1 : D.x = 0 ∨ D.y = 0 ∨ D.z = 0
  · rw [if_pos h1] at h; simp at h
  · rw [if_neg h1] at h
    by_cases h2 : ∃ a ∈ List.range (edgeData D w).length, ccAdjBad (edgeData D w) a
    · rw [if_pos h2] at h; simp at h
    · rw [if_neg h2] at h; exact h

theorem ccScan_spec (ed : List (P2 × P2 × Int × Int)) :
    ∀ (pairs : List (ℕ × ℕ)) (acc cs : List Crossing), ccScan ed pairs acc = some cs →
      (∀ a ∈ pairs, ccPr ed a ≠ PairRes.bad) ∧
      (∀ c ∈ cs, c ∈ acc ∨ ∃ a ∈ pairs, ccPr ed a = PairRes.crossing c) ∧
      (∀ a ∈ pairs, ∀ c, ccPr ed a = PairRes.crossing c → c ∈ cs) ∧
      (acc.Pairwise (fun c d => ¬ samePoint d c = true) → cs.Pairwise (fun c d => ¬ samePoint d c = true)) ∧
      (∀ c ∈ acc, c ∈ cs)
  | [], acc, cs, h => by
    simp only [ccScan, Option.some.injEq] at h
    subst h
    simp
  | a :: rest, acc, cs, h => by
    cases hp : ccPr ed a with
    | none =>
      simp only [ccScan, hp] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := ccScan_spec ed rest acc cs h
      refine ⟨?_, ?_, ?_, h4, h5⟩
      · intro a' ha'
        rcases List.mem_cons.1 ha' with rfl | ha'
        · simp [hp]
        · exact h1 a' ha'
      · intro c hc
        rcases h2 c hc with h | ⟨a', ha', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', h⟩
      · intro a' ha' c hc
        rcases List.mem_cons.1 ha' with rfl | ha'
        · simp [hp] at hc
        · exact h3 a' ha' c hc
    | bad => simp [ccScan, hp] at h
    | crossing c0 =>
      by_cases hc0 : acc.any (samePoint c0) = true
      · simp [ccScan, hp, hc0] at h
      · simp only [ccScan, hp, hc0, if_false] at h
        obtain ⟨h1, h2, h3, h4, h5⟩ := ccScan_spec ed rest (acc ++ [c0]) cs h
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro a' ha'
          rcases List.mem_cons.1 ha' with rfl | ha'
          · simp [hp]
          · exact h1 a' ha'
        · intro c hc
          rcases h2 c hc with h | ⟨a', ha', h⟩
          · rcases List.mem_append.1 h with h | h
            · exact Or.inl h
            · right; refine ⟨a, List.mem_cons_self, ?_⟩
              rw [hp]; simp at h; rw [h]
          · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', h⟩
        · intro a' ha' c hc
          rcases List.mem_cons.1 ha' with rfl | ha'
          · rw [hp] at hc
            simp only [PairRes.crossing.injEq] at hc
            subst hc
            exact h5 _ (List.mem_append.2 (Or.inr (by simp)))
          · exact h3 a' ha' c hc
        · intro hacc
          apply h4
          rw [List.pairwise_append]
          refine ⟨hacc, by simp, ?_⟩
          intro x hx y hy
          simp only [List.mem_singleton] at hy
          subst hy
          intro hsame
          apply hc0
          rw [List.any_eq_true]
          exact ⟨x, hx, hsame⟩
        · intro c hc
          exact h5 c (List.mem_append.2 (Or.inl hc))

/-- the drawn point of a position on an edge -/
def ccLerp (p1 p2 : P2) (t : ℚ) : ℚ × ℚ := (p1.a + t * (p2.a - p1.a), p1.b + t * (p2.b - p1.b))

theorem ccLerpId (p1 p2 q1 q2 : P2) (hC : cross2 (sub2 p2 p1) (sub2 q2 q1) ≠ 0) :
    ccLerp p1 p2 ((cross2 (sub2 q1 p1) (sub2 q2 q1) : ℚ) / (cross2 (sub2 p2 p1) (sub2 q2 q1))) =
      ccLerp q1 q2 ((cross2 (sub2 q1 p1) (sub2 p2 p1) : ℚ) / (cross2 (sub2 p2 p1) (sub2 q2 q1))) := by
  have hC' : (cross2 (sub2 p2 p1) (sub2 q2 q1) : ℚ) ≠ 0 := by exact_mod_cast hC
  have k1 : (cross2 (sub2 q1 p1) (sub2 q2 q1) : ℚ) * (p2.a - p1.a) - (cross2 (sub2 q1 p1) (sub2 p2 p1) : ℚ) * (q2.a - q1.a)
      = (cross2 (sub2 p2 p1) (sub2 q2 q1) : ℚ) * (q1.a - p1.a) := by
    simp only [cross2, sub2]; push_cast; ring
  have k2 : (cross2 (sub2 q1 p1) (sub2 q2 q1) : ℚ) * (p2.b - p1.b) - (cross2 (sub2 q1 p1) (sub2 p2 p1) : ℚ) * (q2.b - q1.b)
      = (cross2 (sub2 p2 p1) (sub2 q2 q1) : ℚ) * (q1.b - p1.b) := by
    simp only [cross2, sub2]; push_cast; ring
  generalize (cross2 (sub2 q1 p1) (sub2 q2 q1) : ℚ) = A at *
  generalize (cross2 (sub2 q1 p1) (sub2 p2 p1) : ℚ) = B at *
  generalize (cross2 (sub2 p2 p1) (sub2 q2 q1) : ℚ) = C at *
  unfold ccLerp
  ext
  · simp only
    field_simp
    linear_combination k1
  · simp only
    field_simp
    linear_combination k2

/-- the drawn point of a position on an edge of the list of edge images -/
def ccImg (ed : List (P2 × P2 × Int × Int)) (p : EPt) : ℚ × ℚ :=
  ccLerp (ed.getD p.e ccd0).1 (ed.getD p.e ccd0).2.1 ((p.num : ℚ) / p.den)

theorem ccLerpX {p1 p2 : P2} {tn den X Y : ℤ} (hden : 0 < den)
    (hX : X = p1.a * den + tn * (sub2 p2 p1).a) (hY : Y = p1.b * den + tn * (sub2 p2 p1).b) :
    ccLerp p1 p2 ((tn : ℚ) / den) = ((X : ℚ) / den, (Y : ℚ) / den) := by
  have hd : (den : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
  unfold ccLerp
  ext
  · simp only [hX, sub2]; push_cast; field_simp
  · simp only [hY, sub2]; push_cast; field_simp

theorem ccPr_img {ed : List (P2 × P2 × Int × Int)} {i j : ℕ} {c : Crossing}
    (h : ccPr ed (i, j) = PairRes.crossing c) :
    ccImg ed c.under = ((c.X : ℚ) / c.den, (c.Y : ℚ) / c.den) ∧
      ccImg ed c.over = ((c.X : ℚ) / c.den, (c.Y : ℚ) / c.den) := by
  unfold ccPr at h
  obtain ⟨tn, un, den, hden, _, _, _, _, hA, hB, hX, hY, hcd, hcases, hC⟩ := ccExamine h
  have hid := ccLerpId _ _ _ _ hC
  rw [← hA, ← hB] at hid
  have hP := ccLerpX hden hX hY
  rw [hcd] at *
  rcases hcases with ⟨hu, ho, _⟩ | ⟨hu, ho, _⟩
  · constructor
    · unfold ccImg; rw [hu]; exact hP
    · unfold ccImg; rw [ho]; simp only at hid ⊢; rw [← hid]; exact hP
  · constructor
    · unfold ccImg; rw [hu]; simp only at hid ⊢; rw [← hid]; exact hP
    · unfold ccImg; rw [ho]; exact hP

theorem ccNonAdjPairs_lt {n i j : ℕ} (h : (i, j) ∈ nonAdjPairs n) : i < j := by
  unfold nonAdjPairs at h
  obtain ⟨i', _, hmem⟩ := List.mem_flatMap.1 h
  obtain ⟨j', hj', hp⟩ := List.mem_map.1 hmem
  have h2 := (List.mem_filter.1 hj').2
  simp only [decide_eq_true_eq] at h2
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact h2.1

/-- facts about every crossing of a successful scan -/
theorem ccCrossing_facts {ed : List (P2 × P2 × Int × Int)} {n : ℕ} {cs : List Crossing}
    (h : ccScan ed (nonAdjPairs n) [] = some cs) :
    ∀ c ∈ cs, ccImg ed c.under = ((c.X : ℚ) / c.den, (c.Y : ℚ) / c.den) ∧
      ccImg ed c.over = ((c.X : ℚ) / c.den, (c.Y : ℚ) / c.den) ∧ c.under.e ≠ c.over.e ∧ 0 < c.den := by
  intro c hc
  obtain ⟨_, h2, _, _, _⟩ := ccScan_spec ed (nonAdjPairs n) [] cs h
  rcases h2 c hc with h | ⟨⟨i, j⟩, hij, ha⟩
  · simp at h
  · have hlt := ccNonAdjPairs_lt hij
    obtain ⟨hu, ho⟩ := ccPr_img ha
    unfold ccPr at ha
    obtain ⟨tn, un, den, hden, _, _, _, _, _, _, _, _, hcd, hcases, _⟩ := ccExamine ha
    refine ⟨hu, ho, ?_, by rw [hcd]; exact hden⟩
    rcases hcases with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1, h2] <;> simp <;> omega

theorem ccKeyOf_inj_img (ed : List (P2 × P2 × Int × Int)) {p q : EPt} (h : toLex (p.e, (p.num : ℚ) / p.den) = toLex (q.e, (q.num : ℚ) / q.den)) :
    ccImg ed p = ccImg ed q := by
  have h' := toLex_inj.1 h
  simp only [Prod.mk.injEq] at h'
  unfold ccImg
  rw [h'.1, h'.2]

theorem ccSamePoint_of_img {c d : Crossing} (hc : 0 < c.den) (hd : 0 < d.den)
    (h : ((c.X : ℚ) / c.den, (c.Y : ℚ) / c.den) = ((d.X : ℚ) / d.den, (d.Y : ℚ) / d.den)) :
    samePoint c d = true := by
  have hc' : (c.den : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd' : (d.den : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [div_eq_div_iff hc' hd'] at h1 h2
  unfold samePoint
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

end geom


/-! ## A3. positions of the passages -/

section posdist
open L42.Col

/-- positions are positive-denominator fractions -/
def ccPosDen (cs : List Crossing) : Prop := ∀ cr ∈ cs, 0 < cr.under.den ∧ 0 < cr.over.den

/-- the position of a passage along the walk, as a pair (edge, parameter) ordered lexicographically -/
def ccKey (p : EPt) : Lex (ℕ × ℚ) := toLex (p.e, (p.num : ℚ) / p.den)

/-- no two passages are at the same position of the walk -/
def ccDistinct (cs : List Crossing) : Prop := ((passagesS cs).map fun p => ccKey p.1).Nodup

theorem ccPosDen_of_scan {ed : List (P2 × P2 × Int × Int)} {pairs : List (ℕ × ℕ)} {cs : List Crossing}
    (h : ccScan ed pairs [] = some cs) : ccPosDen cs := by
  intro c hc
  obtain ⟨_, h2, _, _, _⟩ := ccScan_spec ed pairs [] cs h
  rcases h2 c hc with h | ⟨a, _, ha⟩
  · simp at h
  · unfold ccPr at ha
    obtain ⟨tn, un, den, hden, _, _, _, _, _, _, _, _, _, hc', _⟩ := ccExamine ha
    rcases hc' with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1, h2] <;> exact ⟨hden, hden⟩

theorem ccPosDen_of_diagram {D : V3} {w : List Nat} {cs : List Crossing} (h : L42.Col.diagram D w = some cs) :
    ccPosDen cs := ccPosDen_of_scan (ccScan_of_diagram h)

theorem ccDistinct_of_scan {ed : List (P2 × P2 × Int × Int)} {n : ℕ} {cs : List Crossing}
    (h : ccScan ed (nonAdjPairs n) [] = some cs) : ccDistinct cs := by
  have hf := ccCrossing_facts h
  obtain ⟨_, _, _, h4, _⟩ := ccScan_spec ed (nonAdjPairs n) [] cs h
  have hpw : cs.Pairwise (fun c d => ¬ samePoint d c = true) := h4 (by simp)
  have hmemz : ∀ a ∈ cs.zipIdx, a.1 ∈ cs := by
    intro a ha
    have : a.1 ∈ cs.zipIdx.map Prod.fst := List.mem_map_of_mem ha
    rwa [List.zipIdx_map_fst] at this
  unfold ccDistinct passagesS
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  rw [List.pairwise_flatMap]
  constructor
  · intro a ha
    obtain ⟨_, _, hne, _⟩ := hf a.1 (hmemz a ha)
    rw [List.pairwise_pair]
    intro hk
    apply hne
    have := toLex_inj.1 hk
    simpa [ccKey] using congrArg Prod.fst this
  · have hpz : cs.zipIdx.Pairwise (fun a b => ¬ samePoint b.1 a.1 = true) := by
      have := hpw
      rw [← List.zipIdx_map_fst 0 cs, List.pairwise_map] at this
      exact this
    refine hpz.imp_of_mem ?_
    intro a b ha hb hab x hx y hy hk
    obtain ⟨hu1, ho1, _, hd1⟩ := hf a.1 (hmemz a ha)
    obtain ⟨hu2, ho2, _, hd2⟩ := hf b.1 (hmemz b hb)
    have himg := ccKeyOf_inj_img ed hk
    apply hab
    apply ccSamePoint_of_img hd2 hd1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp only at himg; rw [hu1, hu2] at himg; exact himg.symm
    · simp only at himg; rw [hu1, ho2] at himg; exact himg.symm
    · simp only at himg; rw [ho1, hu2] at himg; exact himg.symm
    · simp only at himg; rw [ho1, ho2] at himg; exact himg.symm

theorem ccDistinct_of_diagram {D : V3} {w : List Nat} {cs : List Crossing} (h : L42.Col.diagram D w = some cs) :
    ccDistinct cs := ccDistinct_of_scan (ccScan_of_diagram h)

end posdist


/-! ## B. the passages sorted along the walk -/

section code
open Lean42

theorem ccLt_iff (p q : L42.Col.EPt) (hp : 0 < p.den) (hq : 0 < q.den) :
    L42.Col.EPt.lt p q = true ↔ ccKey p < ccKey q := by
  unfold L42.Col.EPt.lt ccKey
  rw [Prod.Lex.toLex_lt_toLex]
  have hp' : (0 : ℚ) < p.den := by exact_mod_cast hp
  have hq' : (0 : ℚ) < q.den := by exact_mod_cast hq
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      rw [div_lt_div_iff₀ hp' hq']
      exact_mod_cast h2
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      rw [div_lt_div_iff₀ hp' hq'] at h2
      exact_mod_cast h2

theorem flatMap_singleton_eq_map' {α β : Type} (f : α → β) (l : List α) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem mem_passagesS (cs : List L42.Col.Crossing) (x : L42.Col.EPt × GEv ℕ) :
    x ∈ passagesS cs ↔ ∃ j, ∃ h : j < cs.length,
      x = (cs[j].under, ⟨j, false, decide (0 < cs[j].sg)⟩) ∨ x = (cs[j].over, ⟨j, true, true⟩) := by
  unfold passagesS
  simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨cr, j⟩, hj, hx⟩
    have hj' : cs[j]? = some cr := hj
    have hlt : j < cs.length := by
      by_contra hn
      simp [List.getElem?_eq_none (by omega : cs.length ≤ j)] at hj'
    refine ⟨j, hlt, ?_⟩
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hj'
    subst hj'
    exact hx
  · rintro ⟨j, hj, hx⟩
    exact ⟨⟨cs[j], j⟩, by simp [List.getElem?_eq_getElem hj], hx⟩

theorem length_passagesS (cs : List L42.Col.Crossing) : (passagesS cs).length = 2 * cs.length := by
  unfold passagesS
  rw [List.length_flatMap]
  simp [List.sum_const_nat, List.length_zipIdx]
  omega

theorem passagesS_under (cs : List L42.Col.Crossing) :
    ((passagesS cs).filter fun x => !x.2.over).map Prod.fst = cs.map (·.under) := by
  unfold passagesS
  rw [List.filter_flatMap]
  simp [List.map_flatMap]
  rw [flatMap_singleton_eq_map']
  have : cs.zipIdx.map (fun a => a.1.under) = (cs.zipIdx.map Prod.fst).map (·.under) := by
    rw [List.map_map]; rfl
  rw [this, List.zipIdx_map_fst]

theorem den_pos_of_mem_S {cs : List L42.Col.Crossing} (hP : ccPosDen cs) {x : L42.Col.EPt × GEv ℕ}
    (hx : x ∈ passagesS cs) : 0 < x.1.den := by
  obtain ⟨j, hj, h⟩ := (mem_passagesS cs x).1 hx
  obtain ⟨h1, h2⟩ := hP cs[j] (List.getElem_mem hj)
  rcases h with rfl | rfl
  · exact h1
  · exact h2

theorem sortedS_pairwise {cs : List L42.Col.Crossing} (hP : ccPosDen cs) (hD : ccDistinct cs) :
    (sortedS cs).Pairwise (fun a b => ccKey a.1 < ccKey b.1) := by
  unfold sortedS
  refine mergeSort_pairwise_lt (fun p : L42.Col.EPt × GEv ℕ => ccKey p.1) (passagesS cs) hD _ ?_
  intro a ha b hb
  have hab : (!L42.Col.EPt.lt b.1 a.1) = decide (ccKey a.1 ≤ ccKey b.1) := by
    have := ccLt_iff b.1 a.1 (den_pos_of_mem_S hP hb) (den_pos_of_mem_S hP ha)
    by_cases h : L42.Col.EPt.lt b.1 a.1 = true
    · have h' := this.1 h
      simp [h, not_le.2 h']
    · have h' : ¬ ccKey b.1 < ccKey a.1 := fun hh => h (this.2 hh)
      simp only [Bool.not_eq_true] at h
      simp [h, not_lt.1 h']
  exact hab

theorem sortedS_perm (cs : List L42.Col.Crossing) : (sortedS cs).Perm (passagesS cs) :=
  List.mergeSort_perm _ _

/-- the number of under-passages that come before the position `p` -/
def ccCntU (cs : List L42.Col.Crossing) (p : L42.Col.EPt) : ℕ :=
  ((cs.map (·.under)).filter fun u => L42.Col.EPt.lt u p).length

theorem nUnd_codeS {cs : List L42.Col.Crossing} (hP : ccPosDen cs) (hD : ccDistinct cs) (i : ℕ)
    (hi : i < (sortedS cs).length) : nUnd (codeS cs) i = ccCntU cs (sortedS cs)[i].1 := by
  have hpw := sortedS_pairwise hP hD
  have hperm := sortedS_perm cs
  have hmemP : ∀ x ∈ (sortedS cs), x ∈ passagesS cs := fun x hx => hperm.subset hx
  have htake : (sortedS cs).take i = (sortedS cs).filter (fun q => decide (ccKey q.1 < ccKey (sortedS cs)[i].1)) :=
    take_eq_filter_lt (fun a b : L42.Col.EPt × GEv ℕ => ccKey a.1 < ccKey b.1) (fun a => lt_irrefl _)
      (fun a b h => not_lt.2 h.le) (sortedS cs) hpw i hi
  unfold nUnd codeS
  rw [← List.map_take, List.filter_map, List.length_map, htake, List.filter_filter]
  have hpt : 0 < ((sortedS cs)[i]).1.den := den_pos_of_mem_S hP (hmemP _ (List.getElem_mem hi))
  rw [← List.filter_filter]
  simp only [Function.comp_def] at *
  rw [((hperm.filter _).filter _).length_eq]
  rw [List.filter_comm]
  have h2 : (((passagesS cs).filter fun a => !a.2.over).filter fun a => decide (ccKey a.1 < ccKey (sortedS cs)[i].1)).length =
      ((((passagesS cs).filter fun a => !a.2.over).map Prod.fst).filter
        fun u => decide (ccKey u < ccKey (sortedS cs)[i].1)).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [h2, passagesS_under]
  unfold ccCntU
  congr 1
  apply List.filter_congr
  intro u hu
  obtain ⟨cr, hcr, rfl⟩ := List.mem_map.1 hu
  have := ccLt_iff cr.under (sortedS cs)[i].1 (hP cr hcr).1 hpt
  by_cases h : L42.Col.EPt.lt cr.under (sortedS cs)[i].1 = true
  · simp [h, this.1 h]
  · have h' : ¬ ccKey cr.under < ccKey (sortedS cs)[i].1 := fun hh => h (this.2 hh)
    simp only [Bool.not_eq_true] at h
    simp [h, h']

theorem mem_codeS (cs : List L42.Col.Crossing) (e : GEv ℕ) :
    e ∈ codeS cs ↔ ∃ j, ∃ h : j < cs.length,
      e = ⟨j, false, decide (0 < cs[j].sg)⟩ ∨ e = ⟨j, true, true⟩ := by
  unfold codeS
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, hj, h⟩ := (mem_passagesS cs x).1 ((sortedS_perm cs).subset hx)
    exact ⟨j, hj, by rcases h with rfl | rfl <;> simp⟩
  · rintro ⟨j, hj, h⟩
    rcases h with rfl | rfl
    · exact ⟨(cs[j].under, ⟨j, false, decide (0 < cs[j].sg)⟩),
        (sortedS_perm cs).symm.subset ((mem_passagesS cs _).2 ⟨j, hj, Or.inl rfl⟩), rfl⟩
    · exact ⟨(cs[j].over, ⟨j, true, true⟩),
        (sortedS_perm cs).symm.subset ((mem_passagesS cs _).2 ⟨j, hj, Or.inr rfl⟩), rfl⟩

theorem length_codeS (cs : List L42.Col.Crossing) : (codeS cs).length = 2 * cs.length := by
  unfold codeS
  rw [List.length_map, (sortedS_perm cs).length_eq, length_passagesS]

theorem hasOver_codeS (cs : List L42.Col.Crossing) : HasOver (codeS cs) := by
  intro e he
  obtain ⟨j, hj, h⟩ := (mem_codeS cs e).1 he
  have hmem : (⟨j, true, true⟩ : GEv ℕ) ∈ codeS cs := (mem_codeS cs _).2 ⟨j, hj, Or.inr rfl⟩
  obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.1 hmem
  refine ⟨p, hp, ?_, ?_⟩
  · rw [hpe]
  · rw [hpe]; rcases h with rfl | rfl <;> rfl

theorem nUnd_total (cs : List L42.Col.Crossing) :
    nUnd (codeS cs) (codeS cs).length = cs.length := by
  unfold nUnd codeS
  rw [List.take_of_length_le (by simp)]
  rw [List.filter_map, List.length_map]
  have h1 := ((sortedS_perm cs).filter (fun a : L42.Col.EPt × GEv ℕ => !a.2.over)).length_eq
  simp only [Function.comp_def] at *
  rw [h1]
  have := congrArg List.length (passagesS_under cs)
  simpa using this

end code


/-! ## B2. the sorted under-passages and the arcs -/

section arcsB
open Lean42

theorem insertPos_perm (x : L42.Col.EPt) (L : List L42.Col.EPt) :
    (L42.Col.insertPos x L).Perm (x :: L) := by
  induction L with
  | nil => simp [L42.Col.insertPos]
  | cons y ys ih =>
    unfold L42.Col.insertPos
    split_ifs with h
    · exact (ih.cons y).trans (List.Perm.swap x y ys)
    · exact List.Perm.refl _

theorem foldr_insertPos_perm (l : List L42.Col.EPt) : (l.foldr L42.Col.insertPos []).Perm l := by
  induction l with
  | nil => simp
  | cons x l ih => exact (insertPos_perm x _).trans (ih.cons x)

theorem underSorted_perm (cs : List L42.Col.Crossing) : (L42.Col.underSorted cs).Perm (cs.map (·.under)) :=
  foldr_insertPos_perm _

theorem usorted_length (cs : List L42.Col.Crossing) : (L42.Col.underSorted cs).length = cs.length := by
  rw [(underSorted_perm cs).length_eq]; simp

theorem insertPos_pairwise (x : L42.Col.EPt) (L : List L42.Col.EPt) (hx : 0 < x.den)
    (hL : ∀ y ∈ L, 0 < y.den) (hs : L.Pairwise (fun a b => ccKey a < ccKey b))
    (hne : ∀ y ∈ L, ccKey x ≠ ccKey y) : (L42.Col.insertPos x L).Pairwise (fun a b => ccKey a < ccKey b) := by
  induction L with
  | nil => simp [L42.Col.insertPos]
  | cons y ys ih =>
    have hy : 0 < y.den := hL y (by simp)
    have hs' := (List.pairwise_cons.1 hs)
    have ih' := ih (fun z hz => hL z (by simp [hz])) hs'.2 (fun z hz => hne z (by simp [hz]))
    unfold L42.Col.insertPos
    split_ifs with h
    · have hlt : ccKey y < ccKey x := (ccLt_iff y x hy hx).1 h
      rw [List.pairwise_cons]
      refine ⟨?_, ih'⟩
      intro z hz
      have hz' := (insertPos_perm x ys).subset hz
      rcases List.mem_cons.1 hz' with rfl | hz'
      · exact hlt
      · exact hs'.1 z hz'
    · have hle : ¬ ccKey y < ccKey x := fun hh => h ((ccLt_iff y x hy hx).2 hh)
      have hne' : ccKey x ≠ ccKey y := hne y (by simp)
      have hxy : ccKey x < ccKey y := lt_of_le_of_ne (not_lt.1 hle) hne'
      rw [List.pairwise_cons]
      refine ⟨?_, hs⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxy
      · exact lt_trans hxy (hs'.1 z hz)

theorem keys_under_nodup {cs : List L42.Col.Crossing} (hD : ccDistinct cs) :
    ((cs.map (·.under)).map ccKey).Nodup := by
  have h1 : (((passagesS cs).filter fun x => !x.2.over).map fun p => ccKey p.1).Nodup := by
    have hsub : (((passagesS cs).filter fun x => !x.2.over).map fun p => ccKey p.1).Sublist
        ((passagesS cs).map fun p => ccKey p.1) :=
      (List.filter_sublist).map _
    exact hsub.nodup hD
  have h2 : (((passagesS cs).filter fun x => !x.2.over).map fun p => ccKey p.1) =
      (cs.map (·.under)).map ccKey := by
    rw [← passagesS_under cs, List.map_map]; rfl
  rwa [h2] at h1

theorem under_den_pos {cs : List L42.Col.Crossing} (hP : ccPosDen cs) {y : L42.Col.EPt}
    (hy : y ∈ cs.map (·.under)) : 0 < y.den := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
  exact (hP c hc).1

theorem underSorted_pairwise {cs : List L42.Col.Crossing} (hP : ccPosDen cs) (hD : ccDistinct cs) :
    (L42.Col.underSorted cs).Pairwise (fun a b => ccKey a < ccKey b) := by
  have key : ∀ (l : List L42.Col.EPt), (∀ y ∈ l, 0 < y.den) → (l.map ccKey).Nodup →
      (l.foldr L42.Col.insertPos []).Pairwise (fun a b => ccKey a < ccKey b) := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons x l ih =>
      intro hl hnd
      have hnd0 : (ccKey x :: l.map ccKey).Nodup := hnd
      have hnd' := List.nodup_cons.1 hnd0
      have hs := ih (fun y hy => hl y (by simp [hy])) hnd'.2
      have hmem : ∀ y ∈ l.foldr L42.Col.insertPos [], y ∈ l := fun y hy => (foldr_insertPos_perm l).subset hy
      show (L42.Col.insertPos x (l.foldr L42.Col.insertPos [])).Pairwise _
      refine insertPos_pairwise x _ (hl x (by simp)) (fun y hy => hl y (by simp [hmem y hy])) hs (fun y hy => ?_)
      intro heq
      apply hnd'.1
      exact List.mem_map.2 ⟨y, hmem y hy, heq.symm⟩
  unfold L42.Col.underSorted
  exact key _ (fun y hy => under_den_pos hP hy) (keys_under_nodup hD)

/-- the number of under-passages before `p`, as a count on the sorted list -/
theorem arc_of_over {cs : List L42.Col.Crossing} (p : L42.Col.EPt) :
    L42.Col.arcAt (L42.Col.underSorted cs) p = (ccCntU cs p + cs.length - 1) % cs.length := by
  unfold L42.Col.arcAt ccCntU
  rw [usorted_length]
  have := ((underSorted_perm cs).filter (fun u => L42.Col.EPt.lt u p)).length_eq
  rw [this]

/-- **the index of an under-passage among the sorted under-passages** -/
theorem idxOf_under {cs : List L42.Col.Crossing} (hP : ccPosDen cs) (hD : ccDistinct cs)
    (cr : L42.Col.Crossing) (hcr : cr ∈ cs) :
    L42.Col.idxOf (L42.Col.underSorted cs) cr.under = ccCntU cs cr.under := by
  have hpw := underSorted_pairwise hP hD
  have hmem : cr.under ∈ L42.Col.underSorted cs :=
    (underSorted_perm cs).symm.subset (List.mem_map.2 ⟨cr, hcr, rfl⟩)
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hmem
  have hnd : (L42.Col.underSorted cs).Nodup := hpw.imp (fun h => ne_of_apply_ne ccKey (ne_of_lt h))
  have hidx : L42.Col.idxOf (L42.Col.underSorted cs) cr.under = i := by
    have h1 : L42.Col.idxOf (L42.Col.underSorted cs) cr.under = List.idxOf cr.under (L42.Col.underSorted cs) := rfl
    rw [h1, ← hie]
    exact List.idxOf_getElem hnd i hi
  rw [hidx]
  have htake := take_eq_filter_lt (fun a b : L42.Col.EPt => ccKey a < ccKey b) (fun a => lt_irrefl _)
    (fun a b h => not_lt.2 h.le) (L42.Col.underSorted cs) hpw i hi
  have hlen : ((L42.Col.underSorted cs).take i).length = i := by
    simp [List.length_take, usorted_length]
    have := usorted_length cs
    omega
  rw [← hlen, htake, hie]
  unfold ccCntU
  rw [← ((underSorted_perm cs).filter (fun u => L42.Col.EPt.lt u cr.under)).length_eq]
  congr 1
  apply List.filter_congr
  intro u hu
  have hu' := (underSorted_perm cs).subset hu
  obtain ⟨c1, hc1, rfl⟩ := List.mem_map.1 hu'
  have := ccLt_iff c1.under cr.under (hP c1 hc1).1 (hP cr hcr).1
  by_cases h : L42.Col.EPt.lt c1.under cr.under = true
  · simp [h, this.1 h]
  · have h' : ¬ ccKey c1.under < ccKey cr.under := fun hh => h (this.2 hh)
    simp only [Bool.not_eq_true] at h
    simp [h, h']

theorem arcAt_codeS (cs : List L42.Col.Crossing) (i : ℕ) :
    arcAt (codeS cs) i = (nUnd (codeS cs) i + cs.length - 1) % cs.length := by
  unfold arcAt
  rw [nUnd_total]

theorem passage_at {cs : List L42.Col.Crossing} (hP : ccPosDen cs) (hD : ccDistinct cs) (i : ℕ)
    (hi : i < (codeS cs).length) :
    ∃ hi' : i < (sortedS cs).length, (codeS cs)[i] = (sortedS cs)[i].2 ∧
      nUnd (codeS cs) i = ccCntU cs (sortedS cs)[i].1 := by
  have hi' : i < (sortedS cs).length := by simpa [codeS] using hi
  refine ⟨hi', by simp [codeS], nUnd_codeS hP hD i hi'⟩

theorem cntU_lt {cs : List L42.Col.Crossing} (cr : L42.Col.Crossing) (hcr : cr ∈ cs) :
    ccCntU cs cr.under < cs.length := by
  unfold ccCntU
  have : ((cs.map (·.under)).filter fun u => L42.Col.EPt.lt u cr.under).length < (cs.map (·.under)).length := by
    rw [List.length_filter_lt_length_iff_exists]
    exact ⟨cr.under, List.mem_map.2 ⟨cr, hcr, rfl⟩, by simp [L42.Col.EPt.lt]⟩
  simpa using this

/-- **the rows of the arcs of the code:** the under event of crossing `j`, its arcs, and the arc of its over event -/
theorem row_data {cs : List L42.Col.Crossing} (hP : ccPosDen cs) (hD : ccDistinct cs) (j : ℕ) (hj : j < cs.length) :
    ∃ iu, ∃ hiu : iu < (codeS cs).length, (codeS cs)[iu] = ⟨j, false, decide (0 < cs[j].sg)⟩ ∧
      arcAt (codeS cs) iu = (ccCntU cs cs[j].under + cs.length - 1) % cs.length ∧
      arcAt (codeS cs) (iu + 1) = ccCntU cs cs[j].under ∧
      arcAt (codeS cs) (ovIdx (codeS cs) j) = (ccCntU cs cs[j].over + cs.length - 1) % cs.length := by
  have hmemU : (⟨j, false, decide (0 < cs[j].sg)⟩ : GEv ℕ) ∈ codeS cs :=
    (mem_codeS cs _).2 ⟨j, hj, Or.inl rfl⟩
  have hunder : ∃ iu, ∃ h : iu < (sortedS cs).length,
      (sortedS cs)[iu] = (cs[j].under, ⟨j, false, decide (0 < cs[j].sg)⟩) := by
    have : (cs[j].under, (⟨j, false, decide (0 < cs[j].sg)⟩ : GEv ℕ)) ∈ sortedS cs :=
      (sortedS_perm cs).symm.subset ((mem_passagesS cs _).2 ⟨j, hj, Or.inl rfl⟩)
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 this
    exact ⟨i, hi, hie⟩
  obtain ⟨iu, hiu, hpu⟩ := hunder
  have hiuG : iu < (codeS cs).length := by simpa [codeS] using hiu
  obtain ⟨_, hG, hn⟩ := passage_at hP hD iu hiuG
  rw [hpu] at hG hn
  simp only at hG hn
  have hcnt := cntU_lt cs[j] (List.getElem_mem hj)
  refine ⟨iu, hiuG, hG, ?_, ?_, ?_⟩
  · rw [arcAt_codeS, hn]
  · rw [arcAt_codeS, nUnd_succ _ _ hiuG, hn]
    have : (codeS cs)[iu].over = false := by rw [hG]
    simp only [this]
    simp
    exact Nat.mod_eq_of_lt hcnt
  · have hmemO : (⟨j, true, true⟩ : GEv ℕ) ∈ codeS cs := (mem_codeS cs _).2 ⟨j, hj, Or.inr rfl⟩
    have hex : ∃ p, ∃ h : p < (codeS cs).length, (codeS cs)[p].over = true ∧ (codeS cs)[p].cid = j := by
      obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.1 hmemO
      exact ⟨p, hp, by rw [hpe], by rw [hpe]⟩
    obtain ⟨hp, hpo, hpc⟩ := ovIdx_spec (codeS cs) j hex
    obtain ⟨hpP, hG2, hn2⟩ := passage_at hP hD (ovIdx (codeS cs) j) hp
    have hmem : (sortedS cs)[ovIdx (codeS cs) j] ∈ passagesS cs :=
      (sortedS_perm cs).subset (List.getElem_mem hpP)
    obtain ⟨j', hj', h'⟩ := (mem_passagesS cs _).1 hmem
    rw [arcAt_codeS, hn2]
    rcases h' with h' | h'
    · exfalso
      rw [hG2, h'] at hpo
      simp at hpo
    · rw [hG2, h'] at hpc
      simp only at hpc
      subst hpc
      rw [h']

end arcsB


/-! ## C1. linear algebra on `LinQ` -/

section linalg

/-- the entry `(i, j)` of `T`, with natural indices -/
def ccTn (q : L42.Col.LQ) (i j : ℕ) : ZMod q.p := ((q.t i j : ℕ) : ZMod q.p)

/-- the entry `(i, j)` of `I - T`, with natural indices -/
def ccUn (q : L42.Col.LQ) (i j : ℕ) : ZMod q.p := (if i = j then 1 else 0) - ccTn q i j

/-- the matrix `I - T` -/
def ccU (q : L42.Col.LQ) : Fin q.k → Fin q.k → ZMod q.p := fun i j => (if i = j then 1 else 0) - tM q i j

theorem ccU_coe (q : L42.Col.LQ) (i j : Fin q.k) : ccU q i j = ccUn q i j := by
  unfold ccU ccUn ccTn tM
  split_ifs with h1 h2 h2 <;> simp_all [Fin.ext_iff]

theorem mv_ccU (q : L42.Col.LQ) (o : Fin q.k → ZMod q.p) : mv (ccU q) o = o - mv (tM q) o := by
  funext i
  simp [mv, ccU, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem act_T_iff (q : L42.Col.LQ) (o b e : Fin q.k → ZMod q.p) :
    lact (tM q) o b = e ↔ e = mv (tM q) b + mv (ccU q) o := by
  rw [mv_ccU]
  unfold lact
  constructor
  · intro h; rw [← h]; abel
  · intro h; rw [h]; abel

theorem act_S_iff (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (hS : LQInv q S)
    (o b e : Fin q.k → ZMod q.p) :
    lact S o b = e ↔ b = mv (tM q) e + mv (ccU q) o := by
  have hTS : ∀ x, mv (tM q) (mv S x) = x := fun x => mv_mv _ _ (fun i j => (hS i j).2) x
  have hST : ∀ x, mv S (mv (tM q) x) = x := fun x => mv_mv _ _ (fun i j => (hS i j).1) x
  rw [mv_ccU]
  constructor
  · intro h
    subst h
    unfold lact
    simp only [mv_add, mv_sub, hTS]
    abel
  · intro h
    subst h
    unfold lact
    simp only [mv_add, mv_sub, hST]
    abel

end linalg

/-! ## C2. the dot products of the rows -/

section dots

/-- a sum over `range` of a list -/
theorem list_sum_range (g : ℕ → ℕ) (k : ℕ) : ((List.range k).map g).sum = ∑ j ∈ Finset.range k, g j := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem dotN_cast (r v : List ℕ) (h : r.length = v.length) (p : ℕ) :
    ((L42.Col.dotN r v : ℕ) : ZMod p) =
      ∑ pos ∈ Finset.range r.length, ((r.getD pos 0 : ℕ) : ZMod p) * ((v.getD pos 0 : ℕ) : ZMod p) := by
  induction r generalizing v with
  | nil =>
    cases v with
    | nil => simp [L42.Col.dotN]
    | cons b v => simp at h
  | cons a r ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have h' : r.length = v.length := by simpa using h
      rw [List.length_cons, Finset.sum_range_succ']
      have ih' := ih v h'
      simp only [L42.Col.dotN, List.zipWith_cons_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul,
        List.getD_cons_succ, List.getD_cons_zero] at ih' ⊢
      rw [add_comm]
      congr 1

theorem ccCast_negM {p : ℕ} (hp : 0 < p) (a : ℕ) : ((L42.Col.negM p a : ℕ) : ZMod p) = -(a : ZMod p) := by
  unfold L42.Col.negM
  rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hp).le]
  simp [ZMod.natCast_mod]

theorem ccCast_u (q : L42.Col.LQ) (hp : 0 < q.p) (i j : ℕ) :
    ((q.u i j : ℕ) : ZMod q.p) = ccUn q i j := by
  unfold L42.Col.LQ.u ccUn ccTn
  rw [ZMod.natCast_mod, Nat.cast_sub (((Nat.mod_lt _ hp).le).trans (Nat.le_add_left _ _))]
  simp [ZMod.natCast_mod]

theorem sum_ite_mul_range {p : ℕ} (N A : ℕ) (x : ZMod p) (v : ℕ → ZMod p) (hA : A < N) :
    ∑ pos ∈ Finset.range N, (if pos = A then x else 0) * v pos = x * v A := by
  simp [ite_mul, Finset.sum_ite_eq', hA]

end dots


section rowsum

/-- the entry of a vector of naturals, in `ZMod p` -/
def ccVz (p : ℕ) (v : List ℕ) (pos : ℕ) : ZMod p := ((v.getD pos 0 : ℕ) : ZMod p)

theorem idx_lt_of (a c k i : ℕ) (ha : a < c) (hi : i < k) : a * k + i < k * c := by
  have := Nat.mul_le_mul_right k ha
  nlinarith

theorem relRow_getD (q : L42.Col.LQ) (hp : 0 < q.p) (c out inn o i pos : ℕ) (hpos : pos < q.k * c) :
    ((L42.Col.relRow q c out inn o i).getD pos 0 : ZMod q.p) =
      (if pos = out * q.k + i then 1 else 0) +
        ∑ j ∈ Finset.range q.k, ((if pos = inn * q.k + j then -ccTn q i j else 0) +
          (if pos = o * q.k + j then -ccUn q i j else 0)) := by
  unfold L42.Col.relRow
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hpos)]
  simp only [Option.getD_some, List.getElem_map, List.getElem_range]
  rw [ZMod.natCast_mod, Nat.cast_add, list_sum_range (fun j => (if pos = inn * q.k + j then L42.Col.negM q.p (q.t i j) else 0) +
    (if pos = o * q.k + j then L42.Col.negM q.p (q.u i j) else 0)) q.k, Nat.cast_sum]
  congr 1
  · split_ifs <;> simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [Nat.cast_add]
    congr 1
    · split_ifs <;> simp [ccCast_negM hp, ccTn]
    · split_ifs <;> simp [ccCast_negM hp, ccCast_u q hp, ccUn, ccTn]



/-- the sum of one row against a vector -/
theorem rowsum_gen {p : ℕ} (N k A : ℕ) (B C : ℕ → ℕ) (T U vz : ℕ → ZMod p) (hA : A < N)
    (hB : ∀ j < k, B j < N) (hC : ∀ j < k, C j < N) :
    ∑ pos ∈ Finset.range N, ((if pos = A then 1 else 0) +
        ∑ j ∈ Finset.range k, ((if pos = B j then -T j else 0) + (if pos = C j then -U j else 0))) * vz pos =
      vz A - ∑ j ∈ Finset.range k, T j * vz (B j) - ∑ j ∈ Finset.range k, U j * vz (C j) := by
  have e1 : ∀ pos, ((if pos = A then 1 else 0) +
        ∑ j ∈ Finset.range k, ((if pos = B j then -T j else 0) + (if pos = C j then -U j else 0))) * vz pos =
      (if pos = A then 1 else 0) * vz pos + ∑ j ∈ Finset.range k,
        ((if pos = B j then -T j else 0) * vz pos + (if pos = C j then -U j else 0) * vz pos) := by
    intro pos
    rw [add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [add_mul]
  rw [Finset.sum_congr rfl (fun pos _ => e1 pos), Finset.sum_add_distrib, Finset.sum_comm]
  have hA' : ∑ pos ∈ Finset.range N, (if pos = A then (1 : ZMod p) else 0) * vz pos = vz A := by
    have := sum_ite_mul_range N A 1 vz hA
    simpa using this
  have e3 : ∀ j ∈ Finset.range k, ∑ pos ∈ Finset.range N,
      ((if pos = B j then -T j else 0) * vz pos + (if pos = C j then -U j else 0) * vz pos) =
        -(T j * vz (B j)) + -(U j * vz (C j)) := by
    intro j hj
    rw [Finset.sum_add_distrib]
    have h1 := sum_ite_mul_range (p := p) N (B j) (-T j) vz (hB j (Finset.mem_range.1 hj))
    have h2 := sum_ite_mul_range (p := p) N (C j) (-U j) vz (hC j (Finset.mem_range.1 hj))
    rw [h1, h2]
    ring
  rw [Finset.sum_congr rfl e3, hA', Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  ring

theorem dotN_relRow (q : L42.Col.LQ) (hp : 0 < q.p) (c out inn o i : ℕ) (hi : i < q.k) (hout : out < c)
    (hinn : inn < c) (ho : o < c) (v : List ℕ) (hv : v.length = q.k * c) :
    ((L42.Col.dotN (L42.Col.relRow q c out inn o i) v : ℕ) : ZMod q.p) =
      ccVz q.p v (out * q.k + i) - ∑ j ∈ Finset.range q.k, ccTn q i j * ccVz q.p v (inn * q.k + j)
        - ∑ j ∈ Finset.range q.k, ccUn q i j * ccVz q.p v (o * q.k + j) := by
  have hlen : (L42.Col.relRow q c out inn o i).length = q.k * c := by simp [L42.Col.relRow]
  rw [dotN_cast _ _ (by rw [hlen, hv]) q.p, hlen]
  have hrow : ∀ pos ∈ Finset.range (q.k * c), ((L42.Col.relRow q c out inn o i).getD pos 0 : ZMod q.p) *
      ((v.getD pos 0 : ℕ) : ZMod q.p) = ((if pos = out * q.k + i then 1 else 0) +
        ∑ j ∈ Finset.range q.k, ((if pos = inn * q.k + j then -ccTn q i j else 0) +
          (if pos = o * q.k + j then -ccUn q i j else 0))) * ccVz q.p v pos := by
    intro pos hpos
    rw [relRow_getD q hp c out inn o i pos (Finset.mem_range.1 hpos)]
    rfl
  rw [Finset.sum_congr rfl hrow]
  have := rowsum_gen (p := q.p) (q.k * c) q.k (out * q.k + i) (fun j => inn * q.k + j) (fun j => o * q.k + j)
    (fun j => ccTn q i j) (fun j => ccUn q i j) (ccVz q.p v)
    (idx_lt_of out c q.k i hout hi) (fun j hj => idx_lt_of inn c q.k j hinn hj)
    (fun j hj => idx_lt_of o c q.k j ho hj)
  exact this

end rowsum


/-! ## C3. the vectors of `allVecs` -/

theorem allVecs_mem (p : ℕ) : ∀ (n : ℕ) (v : List ℕ), v ∈ L42.Col.allVecs n p ↔ v.length = n ∧ ∀ a ∈ v, a < p
  | 0, v => by
    cases v <;> simp [L42.Col.allVecs]
  | n + 1, v => by
    cases v with
    | nil => simp [L42.Col.allVecs]
    | cons a w =>
      constructor
      · intro h
        simp only [L42.Col.allVecs, List.mem_flatMap, List.mem_map, List.mem_range] at h
        obtain ⟨b, hb, w', hw', h⟩ := h
        simp only [List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := (allVecs_mem p n w').1 hw'
        exact ⟨by simp [this.1], by
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hb
          · exact this.2 x hx⟩
      · rintro ⟨hl, hw⟩
        simp only [L42.Col.allVecs, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨a, hw a (List.mem_cons_self), w, (allVecs_mem p n w).2 ⟨by simpa using hl, fun x hx => hw x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

theorem allVecs_nodup (p : ℕ) : ∀ n : ℕ, (L42.Col.allVecs n p).Nodup
  | 0 => by simp [L42.Col.allVecs]
  | n + 1 => by
    simp only [L42.Col.allVecs]
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · exact (allVecs_nodup p n).map (fun x y h => (List.cons.inj h).2)
    · exact (List.nodup_range).imp (fun {a b} hab => by
        simp only [Function.onFun]
        rw [List.disjoint_left]
        intro x hx hy
        obtain ⟨w, _, rfl⟩ := List.mem_map.1 hx
        obtain ⟨w', _, h⟩ := List.mem_map.1 hy
        exact hab (List.cons.inj h.symm |>.1))


/-! ## C4. the encoding of arc colours, and the rows of a crossing -/

section enc

/-- the arc colours `A a` (a vector of `k` coordinates for each arc `a < c`) as one list of `k * c` naturals -/
def ccEnc (q : L42.Col.LQ) (A : ℕ → Fin q.k → ZMod q.p) (c : ℕ) : List ℕ :=
  (List.range (q.k * c)).map fun pos => if h : pos % q.k < q.k then (A (pos / q.k) ⟨pos % q.k, h⟩).val else 0

theorem ccEnc_length (q : L42.Col.LQ) (A : ℕ → Fin q.k → ZMod q.p) (c : ℕ) :
    (ccEnc q A c).length = q.k * c := by
  simp [ccEnc]

theorem ccEnc_getD (q : L42.Col.LQ) (A : ℕ → Fin q.k → ZMod q.p) (c a j : ℕ) (ha : a < c) (hj : j < q.k) :
    (ccEnc q A c).getD (a * q.k + j) 0 = (A a ⟨j, hj⟩).val := by
  have hlt := idx_lt_of a c q.k j ha hj
  have hk : 0 < q.k := by omega
  have h1 : (a * q.k + j) % q.k = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have h2 : (a * q.k + j) / q.k = a := by
    rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hj, add_zero]
  rw [ccEnc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt)]
  simp only [Option.getD_some, List.getElem_map, List.getElem_range]
  rw [dif_pos (by rw [h1]; exact hj)]
  simp only [h1, h2]

theorem ccEnc_mem (q : L42.Col.LQ) (hp : 0 < q.p) (A : ℕ → Fin q.k → ZMod q.p) (c : ℕ) :
    ccEnc q A c ∈ L42.Col.allVecs (q.k * c) q.p := by
  haveI : NeZero q.p := ⟨hp.ne'⟩
  rw [allVecs_mem]
  refine ⟨ccEnc_length q A c, ?_⟩
  intro x hx
  unfold ccEnc at hx
  obtain ⟨pos, _, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact ZMod.val_lt _
  · exact hp

/-- a coordinate of an encoded vector -/
theorem ccVz_enc (q : L42.Col.LQ) (hp : 0 < q.p) (A : ℕ → Fin q.k → ZMod q.p) (c a j : ℕ) (ha : a < c)
    (hj : j < q.k) : ccVz q.p (ccEnc q A c) (a * q.k + j) = A a ⟨j, hj⟩ := by
  unfold ccVz
  rw [ccEnc_getD q A c a j ha hj]
  haveI : NeZero q.p := ⟨hp.ne'⟩
  exact ZMod.natCast_zmod_val _

/-- the matrix `T` against a vector, as a sum over `range` -/
theorem sum_tm_enc (q : L42.Col.LQ) (hp : 0 < q.p) (A : ℕ → Fin q.k → ZMod q.p) (c inn : ℕ) (hinn : inn < c)
    (i : Fin q.k) :
    ∑ j ∈ Finset.range q.k, ccTn q i j * ccVz q.p (ccEnc q A c) (inn * q.k + j) = mv (tM q) (A inn) i := by
  rw [mv, ← Fin.sum_univ_eq_sum_range (fun j => ccTn q i j * ccVz q.p (ccEnc q A c) (inn * q.k + j)) q.k]
  apply Finset.sum_congr rfl
  intro j _
  rw [ccVz_enc q hp A c inn j hinn j.2]
  rfl

theorem sum_ccu_enc (q : L42.Col.LQ) (hp : 0 < q.p) (A : ℕ → Fin q.k → ZMod q.p) (c o : ℕ) (ho : o < c)
    (i : Fin q.k) :
    ∑ j ∈ Finset.range q.k, ccUn q i j * ccVz q.p (ccEnc q A c) (o * q.k + j) = mv (ccU q) (A o) i := by
  rw [mv, ← Fin.sum_univ_eq_sum_range (fun j => ccUn q i j * ccVz q.p (ccEnc q A c) (o * q.k + j)) q.k]
  apply Finset.sum_congr rfl
  intro j _
  rw [ccVz_enc q hp A c o j ho j.2, ccU_coe]

/-- the row equations of one crossing: the coordinates of `A out - T A inn - (I - T) A o` vanish -/
theorem row_zero_iff (q : L42.Col.LQ) (hp : 0 < q.p) (A : ℕ → Fin q.k → ZMod q.p) (c out inn o : ℕ)
    (hout : out < c) (hinn : inn < c) (ho : o < c) :
    (∀ i ∈ Finset.range q.k, (L42.Col.dotN (L42.Col.relRow q c out inn o i) (ccEnc q A c)) % q.p = 0) ↔
      A out = mv (tM q) (A inn) + mv (ccU q) (A o) := by
  have hmod : ∀ n : ℕ, n % q.p = 0 ↔ ((n : ℕ) : ZMod q.p) = 0 := fun n => by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have hcoord : ∀ i : Fin q.k, ((L42.Col.dotN (L42.Col.relRow q c out inn o i) (ccEnc q A c)) % q.p = 0 ↔
      A out i - mv (tM q) (A inn) i - mv (ccU q) (A o) i = 0) := by
    intro i
    have hd := dotN_relRow q hp c out inn o i i.2 hout hinn ho (ccEnc q A c) (ccEnc_length q A c)
    rw [ccVz_enc q hp A c out i hout i.2] at hd
    rw [sum_tm_enc q hp A c inn hinn i, sum_ccu_enc q hp A c o ho i] at hd
    rw [hmod, hd]
  constructor
  · intro h
    funext i
    have := (hcoord i).1 (h i (Finset.mem_range.2 i.2))
    rw [Pi.add_apply]
    linear_combination this
  · intro h i hi
    apply (hcoord ⟨i, Finset.mem_range.1 hi⟩).2
    rw [h, Pi.add_apply]
    ring

end enc


/-! ## C5. the events of the code are determined by their positions -/

section events
open Lean42

/-- a passage is the under passage or the over passage of a crossing -/
theorem pass_cases (cs : List L42.Col.Crossing) (x : L42.Col.EPt × GEv ℕ) (hx : x ∈ passagesS cs) :
    ∃ j, ∃ hj : j < cs.length, (x.1 = cs[j].under ∧ x.2 = ⟨j, false, decide (0 < cs[j].sg)⟩) ∨
      (x.1 = cs[j].over ∧ x.2 = ⟨j, true, true⟩) := by
  obtain ⟨j, hj, h⟩ := (mem_passagesS cs x).1 hx
  exact ⟨j, hj, by rcases h with rfl | rfl <;> simp⟩

/-- two sorted positions with the same key are the same position -/
theorem sortedS_key_inj {cs : List L42.Col.Crossing} (hD : ccDistinct cs) (i i' : ℕ)
    (hi : i < (sortedS cs).length) (hi' : i' < (sortedS cs).length)
    (h : ccKey (sortedS cs)[i].1 = ccKey (sortedS cs)[i'].1) : i = i' := by
  have hnd : ((sortedS cs).map fun p => ccKey p.1).Nodup :=
    (((sortedS_perm cs).map fun p : L42.Col.EPt × GEv ℕ => ccKey p.1)).nodup_iff.2 hD
  have hmap : ((sortedS cs).map fun p => ccKey p.1)[i]'(by simpa using hi) =
      ((sortedS cs).map fun p => ccKey p.1)[i']'(by simpa using hi') := by
    simp only [List.getElem_map]
    exact h
  exact (List.Nodup.getElem_inj_iff hnd).1 hmap

/-- an under event of the code determines its position -/
theorem codeS_under_inj {cs : List L42.Col.Crossing} (hD : ccDistinct cs) (i i' : ℕ)
    (hi : i < (codeS cs).length) (hi' : i' < (codeS cs).length)
    (h : (codeS cs)[i] = (codeS cs)[i']) (hov : (codeS cs)[i].over = false) : i = i' := by
  have hi2 : i < (sortedS cs).length := by simpa [codeS] using hi
  have hi2' : i' < (sortedS cs).length := by simpa [codeS] using hi'
  have hx : (codeS cs)[i] = (sortedS cs)[i].2 := by simp [codeS]
  have hy : (codeS cs)[i'] = (sortedS cs)[i'].2 := by simp [codeS]
  rw [hx] at hov h
  rw [hy] at h
  obtain ⟨j, hj, hcase⟩ := pass_cases cs (sortedS cs)[i] ((sortedS_perm cs).subset (List.getElem_mem hi2))
  obtain ⟨j', hj', hcase'⟩ := pass_cases cs (sortedS cs)[i'] ((sortedS_perm cs).subset (List.getElem_mem hi2'))
  have hk : ccKey (sortedS cs)[i].1 = ccKey (sortedS cs)[i'].1 := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hcase' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · have hjj : j = j' := by
          have := congrArg GEv.cid (h2.symm.trans (h.trans h2'))
          simpa using this
        subst hjj
        rw [h1, h1']
      · exfalso
        have := congrArg GEv.over (h2.symm.trans (h.trans h2'))
        simp at this
    · exfalso
      rw [h2] at hov
      simp at hov
  exact sortedS_key_inj hD i i' hi2 hi2' hk

/-- an over event of the code determines the crossing it belongs to, and so its position -/
theorem codeS_over_inj {cs : List L42.Col.Crossing} (hD : ccDistinct cs) (i i' : ℕ)
    (hi : i < (codeS cs).length) (hi' : i' < (codeS cs).length)
    (hov : (codeS cs)[i].over = true) (hov' : (codeS cs)[i'].over = true)
    (hcid : (codeS cs)[i].cid = (codeS cs)[i'].cid) : i = i' := by
  have hi2 : i < (sortedS cs).length := by simpa [codeS] using hi
  have hi2' : i' < (sortedS cs).length := by simpa [codeS] using hi'
  have hx : (codeS cs)[i] = (sortedS cs)[i].2 := by simp [codeS]
  have hy : (codeS cs)[i'] = (sortedS cs)[i'].2 := by simp [codeS]
  rw [hx] at hov hcid
  rw [hy] at hov' hcid
  obtain ⟨j, hj, hcase⟩ := pass_cases cs (sortedS cs)[i] ((sortedS_perm cs).subset (List.getElem_mem hi2))
  obtain ⟨j', hj', hcase'⟩ := pass_cases cs (sortedS cs)[i'] ((sortedS_perm cs).subset (List.getElem_mem hi2'))
  have hk : ccKey (sortedS cs)[i].1 = ccKey (sortedS cs)[i'].1 := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso
      rw [h2] at hov
      simp at hov
    · rcases hcase' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exfalso
        rw [h2'] at hov'
        simp at hov'
      · have hjj : j = j' := by
          rw [h2, h2'] at hcid
          simpa using hcid
        subst hjj
        rw [h1, h1']
  exact sortedS_key_inj hD i i' hi2 hi2' hk

/-- the code of a diagram is a Gauss code in which every crossing has one over event -/
theorem uniqueOver_codeS {cs : List L42.Col.Crossing} (hD : ccDistinct cs) : UniqueOver (codeS cs) := by
  intro i j hi hj hovi hovj hcid
  exact codeS_over_inj hD i j hi hj hovi hovj hcid

end events


/-! ## C6. the rows of a crossing, and the arc equations of the code -/

section crossrows
open Lean42

/-- the row `i` of crossing `cr` in `qRows` -/
def ccRow (q : L42.Col.LQ) (cs : List L42.Col.Crossing) (cr : L42.Col.Crossing) (i : ℕ) : List ℕ :=
  L42.Col.relRow q cs.length
    (L42.Col.ends cs.length (L42.Col.idxOf (L42.Col.underSorted cs) cr.under) cr.sg).1
    (L42.Col.ends cs.length (L42.Col.idxOf (L42.Col.underSorted cs) cr.under) cr.sg).2
    (L42.Col.arcAt (L42.Col.underSorted cs) cr.over) i

/-- the vector relation of crossing `cr`: `A out = T A inn + (I - T) A over`, with `out`, `inn` the arcs of
    the under passage, in the order of its sign -/
def ccEqCross (q : L42.Col.LQ) (cs : List L42.Col.Crossing) (A : ℕ → Fin q.k → ZMod q.p)
    (cr : L42.Col.Crossing) : Prop :=
  if 0 < cr.sg then
    A (ccCntU cs cr.under) = mv (tM q) (A ((ccCntU cs cr.under + cs.length - 1) % cs.length)) +
      mv (ccU q) (A ((ccCntU cs cr.over + cs.length - 1) % cs.length))
  else
    A ((ccCntU cs cr.under + cs.length - 1) % cs.length) = mv (tM q) (A (ccCntU cs cr.under)) +
      mv (ccU q) (A ((ccCntU cs cr.over + cs.length - 1) % cs.length))

theorem qRows_eq (q : L42.Col.LQ) (cs : List L42.Col.Crossing) :
    L42.Col.qRows q cs = cs.flatMap fun cr => (List.range q.k).map fun i => ccRow q cs cr i := rfl

theorem solves_iff (q : L42.Col.LQ) (cs : List L42.Col.Crossing) (v : List ℕ) :
    L42.Col.solvesB q.p (L42.Col.qRows q cs) v = true ↔
      ∀ cr ∈ cs, ∀ i ∈ Finset.range q.k, (L42.Col.dotN (ccRow q cs cr i) v) % q.p = 0 := by
  unfold L42.Col.solvesB
  rw [List.all_eq_true]
  simp only [beq_iff_eq]
  rw [qRows_eq]
  constructor
  · intro h cr hcr i hi
    apply h
    rw [List.mem_flatMap]
    exact ⟨cr, hcr, List.mem_map.2 ⟨i, List.mem_range.2 (Finset.mem_range.1 hi), rfl⟩⟩
  · intro h r hr
    rw [List.mem_flatMap] at hr
    obtain ⟨cr, hcr, hr⟩ := hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    exact h cr hcr i (Finset.mem_range.2 (List.mem_range.1 hi))

theorem cross_row (q : L42.Col.LQ) (hp : 0 < q.p) (cs : List L42.Col.Crossing) (hP : ccPosDen cs)
    (hD : ccDistinct cs) (cr : L42.Col.Crossing) (hcr : cr ∈ cs) (A : ℕ → Fin q.k → ZMod q.p) :
    (∀ i ∈ Finset.range q.k, (L42.Col.dotN (ccRow q cs cr i) (ccEnc q A cs.length)) % q.p = 0) ↔
      ccEqCross q cs A cr := by
  have hc : 0 < cs.length := List.length_pos_of_mem hcr
  have e1 := idxOf_under hP hD cr hcr
  have e2 := arc_of_over (cs := cs) cr.over
  have hu := cntU_lt cr hcr
  have hb : (ccCntU cs cr.under + cs.length - 1) % cs.length < cs.length := Nat.mod_lt _ hc
  have ho : (ccCntU cs cr.over + cs.length - 1) % cs.length < cs.length := Nat.mod_lt _ hc
  unfold ccRow ccEqCross
  rw [e1, e2]
  by_cases hs : 0 < cr.sg
  · rw [if_pos hs]
    have := row_zero_iff q hp A cs.length (ccCntU cs cr.under) ((ccCntU cs cr.under + cs.length - 1) % cs.length)
      ((ccCntU cs cr.over + cs.length - 1) % cs.length) hu hb ho
    simpa [L42.Col.ends, hs] using this
  · rw [if_neg hs]
    have := row_zero_iff q hp A cs.length ((ccCntU cs cr.under + cs.length - 1) % cs.length) (ccCntU cs cr.under)
      ((ccCntU cs cr.over + cs.length - 1) % cs.length) hb hu ho
    simpa [L42.Col.ends, hs] using this

end crossrows


section arcsolcross
open Lean42

/-- **the arc equations of the code are the crossing relations** -/
theorem arcSol_iff_cross (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (hS : LQInv q S) [NeZero q.p]
    (cs : List L42.Col.Crossing) (hP : ccPosDen cs) (hD : ccDistinct cs)
    (hc : 0 < nUnd (codeS cs) (codeS cs).length) (x : Fin (nUnd (codeS cs) (codeS cs).length) → LinQ q S hS) :
    ArcSol (codeS cs) hc x ↔ ∀ cr ∈ cs, ccEqCross q cs (fun a => xa (codeS cs) hc x a) cr := by
  constructor
  · intro hA cr hcr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hcr
    obtain ⟨iu, hiu, hG, h1, h2, h3⟩ := row_data hP hD j hj
    have hov : (codeS cs)[iu].over = false := by rw [hG]
    have key := hA iu hiu hov
    rw [hG] at key
    dsimp only at key
    rw [h1, h2, h3] at key
    unfold ccEqCross
    by_cases hs : 0 < cs[j].sg
    · have hd : decide (0 < cs[j].sg) = true := decide_eq_true hs
      rw [hd, Lean42.ac_true] at key
      rw [if_pos hs]
      exact (act_T_iff q _ _ _).1 key.symm
    · have hd : decide (0 < cs[j].sg) = false := decide_eq_false hs
      rw [hd, Lean42.ac_false] at key
      rw [if_neg hs]
      exact (act_S_iff q S hS _ _ _).1 key.symm
  · intro hC i hi hov
    obtain ⟨j, hj, hGi⟩ := (mem_codeS cs _).1 (List.getElem_mem hi)
    have hG : (codeS cs)[i] = ⟨j, false, decide (0 < cs[j].sg)⟩ := by
      rcases hGi with h | h
      · exact h
      · exfalso
        rw [h] at hov
        simp at hov
    obtain ⟨iu, hiu, hG', h1, h2, h3⟩ := row_data hP hD j hj
    have hii : i = iu := codeS_under_inj hD i iu hi hiu (by rw [hG, hG']) hov
    subst hii
    have hc' := hC cs[j] (List.getElem_mem hj)
    unfold ccEqCross at hc'
    rw [hG]
    dsimp only
    rw [h1, h2, h3]
    by_cases hs : 0 < cs[j].sg
    · rw [if_pos hs] at hc'
      rw [decide_eq_true hs, Lean42.ac_true]
      exact ((act_T_iff q _ _ _).2 hc').symm
    · rw [if_neg hs] at hc'
      rw [decide_eq_false hs, Lean42.ac_false]
      exact ((act_S_iff q S hS _ _ _).2 hc').symm

end arcsolcross


/-! ## D. the count -/

section countD
open Lean42

theorem arcSol_solves (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (hS : LQInv q S) [NeZero q.p]
    (cs : List L42.Col.Crossing) (hp : 0 < q.p) (hP : ccPosDen cs) (hD : ccDistinct cs)
    (hc : 0 < nUnd (codeS cs) (codeS cs).length) (x : Fin (nUnd (codeS cs) (codeS cs).length) → LinQ q S hS) :
    ArcSol (codeS cs) hc x ↔
      L42.Col.solvesB q.p (L42.Col.qRows q cs) (ccEnc q (fun a => xa (codeS cs) hc x a) cs.length) = true := by
  rw [arcSol_iff_cross q S hS cs hP hD hc x, solves_iff]
  constructor
  · intro h cr hcr
    exact (cross_row q hp cs hP hD cr hcr _).2 (h cr hcr)
  · intro h cr hcr
    exact (cross_row q hp cs hP hD cr hcr _).1 (h cr hcr)

/-- the encoding is injective on the arc colourings -/
theorem enc_inj (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (hS : LQInv q S) [NeZero q.p]
    (cs : List L42.Col.Crossing) (hc : 0 < nUnd (codeS cs) (codeS cs).length)
    (hN : nUnd (codeS cs) (codeS cs).length = cs.length)
    (x y : Fin (nUnd (codeS cs) (codeS cs).length) → LinQ q S hS)
    (h : ccEnc q (fun a => xa (codeS cs) hc x a) cs.length = ccEnc q (fun a => xa (codeS cs) hc y a) cs.length) :
    x = y := by
  have hcoord : ∀ a (ha : a < cs.length) (j : ℕ) (hj : j < q.k),
      (xa (codeS cs) hc x a ⟨j, hj⟩).val = (xa (codeS cs) hc y a ⟨j, hj⟩).val := by
    intro a ha j hj
    have := congrArg (fun l => l.getD (a * q.k + j) 0) h
    simp only at this
    rw [ccEnc_getD q _ cs.length a j ha hj, ccEnc_getD q _ cs.length a j ha hj] at this
    exact this
  have hxa : ∀ a (ha : a < cs.length), xa (codeS cs) hc x a = xa (codeS cs) hc y a := by
    intro a ha
    funext j
    apply ZMod.val_injective
    exact hcoord a ha j.1 j.2
  funext b
  have hb : b.1 < cs.length := hN ▸ b.2
  have e1 : x b = xa (codeS cs) hc x b.1 := by
    unfold xa
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt b.2).symm
  have e2 : y b = xa (codeS cs) hc y b.1 := by
    unfold xa
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt b.2).symm
  rw [e1, e2, hxa b.1 hb]

/-- every solution vector comes from arc colours -/
theorem enc_surj (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (hS : LQInv q S) [NeZero q.p]
    (cs : List L42.Col.Crossing) (hc : 0 < nUnd (codeS cs) (codeS cs).length)
    (hN : nUnd (codeS cs) (codeS cs).length = cs.length) (v : List ℕ)
    (hv : v ∈ L42.Col.allVecs (q.k * cs.length) q.p) :
    ∃ x : Fin (nUnd (codeS cs) (codeS cs).length) → LinQ q S hS,
      ccEnc q (fun a => xa (codeS cs) hc x a) cs.length = v := by
  have hvm := (allVecs_mem q.p _ v).1 hv
  let x : Fin (nUnd (codeS cs) (codeS cs).length) → LinQ q S hS :=
    fun a i => ((v.getD (a.1 * q.k + i.1) 0 : ℕ) : ZMod q.p)
  refine ⟨x, ?_⟩
  have hxa : ∀ a (ha : a < cs.length), xa (codeS cs) hc x a =
      fun i : Fin q.k => ((v.getD (a * q.k + i.1) 0 : ℕ) : ZMod q.p) := by
    intro a ha
    unfold xa
    have : a % nUnd (codeS cs) (codeS cs).length = a := Nat.mod_eq_of_lt (hN ▸ ha)
    simp only [x]
    rw [this]
  apply List.ext_getElem
  · rw [ccEnc_length, hvm.1]
  · intro pos h1 h2
    have hk : 0 < q.k := by
      rcases Nat.eq_zero_or_pos q.k with h0 | h0
      · exfalso
        rw [ccEnc_length, h0, zero_mul] at h1
        exact Nat.not_lt_zero _ h1
      · exact h0
    obtain ⟨a, j, hj, rfl⟩ : ∃ a j, j < q.k ∧ pos = a * q.k + j :=
      ⟨pos / q.k, pos % q.k, Nat.mod_lt _ hk, (Nat.div_add_mod' pos q.k).symm⟩
    have ha : a < cs.length := by
      rw [ccEnc_length] at h1
      by_contra hcon
      push_neg at hcon
      have := Nat.mul_le_mul_right q.k hcon
      nlinarith
    have hget := ccEnc_getD q (fun a => xa (codeS cs) hc x a) cs.length a j ha hj
    have hel : (ccEnc q (fun a => xa (codeS cs) hc x a) cs.length)[a * q.k + j] =
        (ccEnc q (fun a => xa (codeS cs) hc x a) cs.length).getD (a * q.k + j) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
      rfl
    rw [hel, hget, hxa a ha]
    have hlt : v.getD (a * q.k + j) 0 < q.p := by
      have hmem := hvm.2 (v.getD (a * q.k + j) 0) (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
        exact List.getElem_mem _)
      exact hmem
    simp only
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

open scoped Classical in
theorem count_eq (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (hS : LQInv q S) [NeZero q.p]
    (cs : List L42.Col.Crossing) (hp : 0 < q.p) (hP : ccPosDen cs) (hD : ccDistinct cs)
    (hc : 0 < nUnd (codeS cs) (codeS cs).length) :
    (Finset.univ.filter (fun x : Fin (nUnd (codeS cs) (codeS cs).length) → LinQ q S hS => ArcSol (codeS cs) hc x)).card =
      ((L42.Col.allVecs (q.k * cs.length) q.p).filter (L42.Col.solvesB q.p (L42.Col.qRows q cs))).length := by
  classical
  have hN := nUnd_total cs
  have hnd := (allVecs_nodup q.p (q.k * cs.length)).filter (L42.Col.solvesB q.p (L42.Col.qRows q cs))
  rw [← List.toFinset_card_of_nodup hnd]
  apply Finset.card_bij (fun x _ => ccEnc q (fun a => xa (codeS cs) hc x a) cs.length)
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨ccEnc_mem q hp _ _, (arcSol_solves q S hS cs hp hP hD hc x).1 hx.2⟩
  · intro x _ y _ hxy
    exact enc_inj q S hS cs hc hN x y hxy
  · intro v hv
    rw [List.mem_toFinset, List.mem_filter] at hv
    obtain ⟨x, hx⟩ := enc_surj q S hS cs hc hN v hv.1
    refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hx⟩
    rw [arcSol_solves q S hS cs hp hP hD hc x, hx]
    exact hv.2

end countD

/-- **`codeStmt`: the colourings of a nonempty diagram of a polygon equal the colourings of its signed code.** -/
theorem codeStmt : CodeStmt := by
  intro q S hS _ D w cs _ _ h hne
  have hP := ccPosDen_of_diagram h
  have hD := ccDistinct_of_diagram h
  have hp : 0 < q.p := Nat.pos_of_ne_zero (NeZero.ne _)
  have hc0 : 0 < cs.length := List.length_pos_of_ne_nil hne
  have hN := nUnd_total cs
  have hc : 0 < nUnd (codeS cs) (codeS cs).length := by rw [hN]; exact hc0
  classical
  have hcol : colG (LinQ q S hS) (codeS cs) = (Finset.univ.filter (fun x : Fin (nUnd (codeS cs) (codeS cs).length) → LinQ q S hS => ArcSol (codeS cs) hc x)).card :=
    Nat.le_antisymm (colG_le_card (codeS cs) (hasOver_codeS cs) hc)
      (card_le_colG (codeS cs) (uniqueOver_codeS hD) hc)
  unfold L42.Col.colCount codeCount
  rw [hcol]
  exact (count_eq q S hS cs hp hP hD hc).symm

end Lean42.MathPath
