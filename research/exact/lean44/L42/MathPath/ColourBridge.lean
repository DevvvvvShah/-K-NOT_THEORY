/-
  L42.MathPath.ColourBridge -- the two bridges of ColourDefs.lean.

  `regStmt`: a regular diagram of the polygon, for the directions of `colDirs`, is regular for the polygon.
  `bridgeStmt`: the number of colourings of the polygon by any finite quandle is the number of colourings
  of the signed Gauss code of its diagram.

  Method.  `L42.Col.diagram` is the diagram of `Len52.Diagram` with the sign of each crossing added.  The
  loops of the diagram are mirrored (`cdiagram_eq`), and `diagram_fwd` shows that the diagram of the converted
  data is the forgotten diagram of `Len52`.  Then `reg_of_diagram` and the Len52 chain of `Lean42.Match`
  (`gevs_noPos`, `usort_eq_vv`, `vv_snd`) give the event lists up to the sign.  The sign of an under event of
  `gevs` is `decide (0 < cross)` of the drawn directions of its two edges, and the sign of a Col crossing is
  the sign of the cross product of the same two directions (`sign_of_diagram`); the factor D.z^2 > 0 does not
  change it (`sign_geom`).  Over events do not depend on their sign (`evMat`).
-/
import L42.MathPath.ColourDefs
import Lean42.RegBridge

namespace Lean42.ColB
open Lean42 Lean42.Spec

def cP (p : L42.Col.P2) : Len52.P2 := ⟨p.a, p.b⟩
def cE (p : L42.Col.EPt) : Len52.EPt := ⟨p.e, p.num, p.den⟩
def cC (c : L42.Col.Crossing) : Len52.Crossing := ⟨cE c.under, cE c.over, c.X, c.Y, c.den⟩
def cPR : L42.Col.PairRes → Len52.PairRes
  | .none => .none
  | .bad => .bad
  | .crossing c => .crossing (cC c)

set_option maxHeartbeats 1000000 in
theorem examine_eq (i j : Nat) (p1 p2 q1 q2 : L42.Col.P2) (h1 h2 g1 g2 : Int) :
    Len52.examine i j (cP p1) (cP p2) (cP q1) (cP q2) h1 h2 g1 g2 =
      cPR (L42.Col.examine i j p1 p2 q1 q2 h1 h2 g1 g2) := by
  unfold L42.Col.examine Len52.examine
  simp only [L42.Col.sub2, Len52.sub2, L42.Col.cross2, Len52.cross2, L42.Col.dot2, Len52.dot2, cP]
  split_ifs <;> rfl

def colD0 : L42.Col.P2 × L42.Col.P2 × Int × Int := (⟨0, 0⟩, ⟨0, 0⟩, 0, 0)

def cpr (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (a : ℕ × ℕ) : L42.Col.PairRes :=
  L42.Col.examine a.1 a.2 (ed.getD a.1 colD0).1 (ed.getD a.1 colD0).2.1 (ed.getD a.2 colD0).1 (ed.getD a.2 colD0).2.1
    (ed.getD a.1 colD0).2.2.1 (ed.getD a.1 colD0).2.2.2 (ed.getD a.2 colD0).2.2.1 (ed.getD a.2 colD0).2.2.2

def cadjBad (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (a : ℕ) : Prop :=
  L42.Col.sub2 (ed.getD a colD0).2.1 (ed.getD a colD0).1 = ⟨0, 0⟩ ∨
    L42.Col.cross2 (L42.Col.sub2 (ed.getD a colD0).2.1 (ed.getD a colD0).1)
        (L42.Col.sub2 (ed.getD ((a + 1) % ed.length) colD0).2.1 (ed.getD ((a + 1) % ed.length) colD0).1) = 0 ∧
      L42.Col.dot2 (L42.Col.sub2 (ed.getD a colD0).2.1 (ed.getD a colD0).1)
        (L42.Col.sub2 (ed.getD ((a + 1) % ed.length) colD0).2.1 (ed.getD ((a + 1) % ed.length) colD0).1) ≤ 0

instance (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) : DecidablePred (cadjBad ed) := fun a => by
  unfold cadjBad; infer_instance

def cscan (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) : List (ℕ × ℕ) → List L42.Col.Crossing →
    Option (List L42.Col.Crossing)
  | [], acc => some acc
  | a :: rest, acc =>
    match cpr ed a with
    | L42.Col.PairRes.none => cscan ed rest acc
    | L42.Col.PairRes.bad => none
    | L42.Col.PairRes.crossing c =>
      if acc.any (L42.Col.samePoint c) = true then none else cscan ed rest (acc ++ [c])

def cbody2 (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (a : ℕ × ℕ)
    (b : MProd (Option (Option (List L42.Col.Crossing))) (List L42.Col.Crossing)) :
    Id (ForInStep (MProd (Option (Option (List L42.Col.Crossing))) (List L42.Col.Crossing))) :=
  match cpr ed a with
  | L42.Col.PairRes.none => pure (ForInStep.yield ⟨none, b.snd⟩)
  | L42.Col.PairRes.bad => pure (ForInStep.done ⟨some none, b.snd⟩)
  | L42.Col.PairRes.crossing c =>
    if b.snd.any (L42.Col.samePoint c) = true then pure (ForInStep.done ⟨some none, b.snd⟩)
    else pure (ForInStep.yield ⟨none, b.snd ++ [c]⟩)

theorem cloop2 (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (pairs : List (ℕ × ℕ)) (acc : List L42.Col.Crossing) :
    (fun r : MProd (Option (Option (List L42.Col.Crossing))) (List L42.Col.Crossing) =>
        match r.fst with | none => some r.snd | some a => a)
      (Id.run (forIn' (m := Id) pairs (⟨none, acc⟩ : MProd (Option (Option (List L42.Col.Crossing))) (List L42.Col.Crossing))
        (fun a _ b => cbody2 ed a b))) = cscan ed pairs acc := by
  induction pairs generalizing acc with
  | nil => simp [cscan]
  | cons a rest ih =>
    simp only [List.forIn'_cons]
    cases h : cpr ed a with
    | none =>
      have : cbody2 ed a (⟨none, acc⟩ : MProd (Option (Option (List L42.Col.Crossing))) (List L42.Col.Crossing)) = pure (ForInStep.yield ⟨none, acc⟩) := by simp [cbody2, h]
      rw [this]
      simp only [cscan, h, pure_bind]
      exact ih acc
    | bad =>
      have : cbody2 ed a (⟨none, acc⟩ : MProd (Option (Option (List L42.Col.Crossing))) (List L42.Col.Crossing)) = pure (ForInStep.done ⟨some none, acc⟩) := by simp [cbody2, h]
      rw [this]
      simp [cscan, h]
    | crossing c =>
      have : cbody2 ed a (⟨none, acc⟩ : MProd (Option (Option (List L42.Col.Crossing))) (List L42.Col.Crossing)) =
          if acc.any (L42.Col.samePoint c) = true then pure (ForInStep.done ⟨some none, acc⟩)
          else pure (ForInStep.yield ⟨none, acc ++ [c]⟩) := by simp [cbody2, h]
      rw [this]
      simp only [cscan, h]
      by_cases hc : acc.any (L42.Col.samePoint c) = true
      · simp [hc]
      · simp only [hc, pure_bind]
        exact ih (acc ++ [c])

def cbody1 (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (a : ℕ)
    (_ : MProd (Option (Option (List L42.Col.Crossing))) PUnit) :
    Id (ForInStep (MProd (Option (Option (List L42.Col.Crossing))) PUnit)) :=
  if cadjBad ed a then pure (ForInStep.done ⟨some none, PUnit.unit⟩)
  else pure (ForInStep.yield ⟨none, PUnit.unit⟩)

theorem cloop1 (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (l : List ℕ) :
    (Id.run (forIn' (m := Id) l (⟨none, PUnit.unit⟩ : MProd (Option (Option (List L42.Col.Crossing))) PUnit)
      (fun a _ b => cbody1 ed a b))).fst = if ∃ a ∈ l, cadjBad ed a then some none else none := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.forIn'_cons]
    by_cases h : cadjBad ed a
    · have : cbody1 ed a ⟨none, PUnit.unit⟩ = pure (ForInStep.done ⟨some none, PUnit.unit⟩) := by
        simp [cbody1, h]
      rw [this]
      simp [h]
    · have : cbody1 ed a ⟨none, PUnit.unit⟩ = pure (ForInStep.yield ⟨none, PUnit.unit⟩) := by
        simp [cbody1, h]
      rw [this]
      simp only [pure_bind]
      rw [ih]
      simp [h]

def cdiagramP (D : Lean42.Spec.V3) (w : List Nat) : Option (List L42.Col.Crossing) :=
  if D.x = 0 ∨ D.y = 0 ∨ D.z = 0 then none else
  match (Id.run (forIn' (m := Id) (List.range (L42.Col.edgeData D w).length)
      (⟨none, PUnit.unit⟩ : MProd (Option (Option (List L42.Col.Crossing))) PUnit)
      (fun a _ b => cbody1 (L42.Col.edgeData D w) a b))).fst with
  | none =>
    (fun r : MProd (Option (Option (List L42.Col.Crossing))) (List L42.Col.Crossing) =>
        match r.fst with | none => some r.snd | some a => a)
      (Id.run (forIn' (m := Id) (L42.Col.nonAdjPairs (L42.Col.edgeData D w).length)
        (⟨none, []⟩ : MProd (Option (Option (List L42.Col.Crossing))) (List L42.Col.Crossing))
        (fun a _ b => cbody2 (L42.Col.edgeData D w) a b)))
  | some a => a

theorem cdiagram_eq_P (D : Lean42.Spec.V3) (w : List Nat) : L42.Col.diagram D w = cdiagramP D w := by
  unfold L42.Col.diagram cdiagramP
  rfl

theorem cdiagram_eq (D : Lean42.Spec.V3) (w : List Nat) :
    L42.Col.diagram D w = if D.x = 0 ∨ D.y = 0 ∨ D.z = 0 then none else
      if (∃ a ∈ List.range (L42.Col.edgeData D w).length, cadjBad (L42.Col.edgeData D w) a) then none
      else cscan (L42.Col.edgeData D w) (L42.Col.nonAdjPairs (L42.Col.edgeData D w).length) [] := by
  rw [cdiagram_eq_P]
  unfold cdiagramP
  by_cases h : D.x = 0 ∨ D.y = 0 ∨ D.z = 0
  · simp [h]
  · simp only [h, if_false]
    rw [cloop1]
    by_cases hb : ∃ a ∈ List.range (L42.Col.edgeData D w).length, cadjBad (L42.Col.edgeData D w) a
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb]
      exact cloop2 _ _ _

def cEd (x : L42.Col.P2 × L42.Col.P2 × Int × Int) : Len52.P2 × Len52.P2 × Int × Int :=
  (cP x.1, cP x.2.1, x.2.2.1, x.2.2.2)

theorem getD_map_cvt (vs : List Len52.V3) (i : ℕ) : (vs.map cvt).getD i 0 = cvt (vs.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases vs[i]? with
  | none => simp [cvt_zero]
  | some v => rfl

theorem edgeData_eq (D : Lean42.Spec.V3) (w : List ℕ) :
    Len52.edgeData ⟨D.x, D.y, D.z⟩ w = (L42.Col.edgeData D w).map cEd := by
  unfold L42.Col.edgeData Len52.edgeData
  rw [← vset_cvt w]
  simp only [List.length_map, getD_map_cvt, List.map_map]
  apply List.map_congr_left
  intro i _
  simp [cEd, cP, cvt, L42.Col.proj, Len52.proj, L42.Col.height, Len52.height]

theorem getD_edge (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (i : ℕ) :
    (ed.map cEd).getD i Lean42.d0 = cEd (ed.getD i colD0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ed[i]? with
  | none => rfl
  | some x => rfl

theorem pr_eq (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (a : ℕ × ℕ) :
    Lean42.pr (ed.map cEd) a = cPR (cpr ed a) := by
  unfold Lean42.pr cpr
  simp only [getD_edge]
  exact examine_eq _ _ _ _ _ _ _ _ _ _

theorem adjBad_eq (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (a : ℕ) :
    Lean42.adjBad (ed.map cEd) a ↔ cadjBad ed a := by
  unfold Lean42.adjBad cadjBad
  simp only [getD_edge, List.length_map]
  simp [cEd, cP, Len52.sub2, L42.Col.sub2, Len52.cross2, L42.Col.cross2, Len52.dot2, L42.Col.dot2]

theorem scan_eq (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) (pairs : List (ℕ × ℕ)) :
    ∀ acc : List L42.Col.Crossing,
      Lean42.scan (ed.map cEd) pairs (acc.map cC) = (cscan ed pairs acc).map (List.map cC) := by
  induction pairs with
  | nil => intro acc; simp [Lean42.scan, cscan]
  | cons a rest ih =>
    intro acc
    rw [Lean42.scan, cscan, pr_eq]
    cases h : cpr ed a with
    | none => simp only [cPR, h]; exact ih acc
    | bad => simp [cPR, h]
    | crossing c =>
      simp only [cPR, h]
      have hany : (acc.map cC).any (Len52.samePoint (cC c)) = acc.any (L42.Col.samePoint c) := by
        rw [List.any_map]; rfl
      rw [hany]
      by_cases hc : acc.any (L42.Col.samePoint c) = true
      · simp [hc]
      · simp only [hc, if_false, Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons,
          List.map_nil]
        simpa [List.map_append] using ih (acc ++ [c])

theorem nonAdjPairs_eq (n : ℕ) : Len52.nonAdjPairs n = L42.Col.nonAdjPairs n := rfl

theorem diagram_fwd (D : Lean42.Spec.V3) (w : List ℕ) :
    Len52.diagram ⟨D.x, D.y, D.z⟩ w = (L42.Col.diagram D w).map (List.map cC) := by
  rw [Lean42.diagram_eq, cdiagram_eq]
  simp only [edgeData_eq, List.length_map, adjBad_eq, nonAdjPairs_eq]
  by_cases hz : D.x = 0 ∨ D.y = 0 ∨ D.z = 0
  · simp [hz]
  · simp only [hz, if_false]
    split_ifs
    · rfl
    · have h := scan_eq (L42.Col.edgeData D w) (L42.Col.nonAdjPairs (L42.Col.edgeData D w).length) []
      simpa using h

/-! ## Signs of the Col crossings -/

theorem sgn_neg_iff (x : Int) (hx : x ≠ 0) :
    (0 < -(if x > 0 then (1 : Int) else -1)) ↔ 0 < -x := by
  by_cases h : x > 0
  · rw [if_pos h]; exact ⟨fun hh => by omega, fun hh => by omega⟩
  · rw [if_neg h]; exact ⟨fun hh => by omega, fun hh => by omega⟩

theorem sgn_iff (x : Int) (hx : x ≠ 0) :
    (0 < (if x > 0 then (1 : Int) else -1)) ↔ 0 < x := by
  by_cases h : x > 0
  · rw [if_pos h]; exact ⟨fun hh => by omega, fun hh => by omega⟩
  · rw [if_neg h]; exact ⟨fun hh => by omega, fun hh => by omega⟩

theorem cross2_swap (r s : L42.Col.P2) : L42.Col.cross2 s r = -L42.Col.cross2 r s := by
  unfold L42.Col.cross2; ring

theorem examine_sign (i j : Nat) (p1 p2 q1 q2 : L42.Col.P2) (h1 h2 g1 g2 : Int) (c : L42.Col.Crossing)
    (h : L42.Col.examine i j p1 p2 q1 q2 h1 h2 g1 g2 = L42.Col.PairRes.crossing c) :
    (c.under.e = i ∧ c.over.e = j ∧
        (0 < c.sg ↔ 0 < L42.Col.cross2 (L42.Col.sub2 q2 q1) (L42.Col.sub2 p2 p1))) ∨
    (c.under.e = j ∧ c.over.e = i ∧
        (0 < c.sg ↔ 0 < L42.Col.cross2 (L42.Col.sub2 p2 p1) (L42.Col.sub2 q2 q1))) := by
  unfold L42.Col.examine at h
  by_cases h0 : L42.Col.cross2 (L42.Col.sub2 p2 p1) (L42.Col.sub2 q2 q1) = 0
  · simp only [h0, if_true] at h
    split_ifs at h <;> simp at h
  · simp only [h0, if_false] at h
    split_ifs at h with h3 h4 h5 h6 h7 h8 <;> try simp at h
    all_goals (subst h)
    all_goals first
      | (refine Or.inl ⟨rfl, rfl, ?_⟩; dsimp only; rw [cross2_swap]; constructor <;> intro hh <;> omega)
      | (refine Or.inr ⟨rfl, rfl, ?_⟩; dsimp only; constructor <;> intro hh <;> omega)

theorem cscan_spec (ed : List (L42.Col.P2 × L42.Col.P2 × Int × Int)) :
    ∀ (pairs : List (ℕ × ℕ)) (acc cs : List L42.Col.Crossing), cscan ed pairs acc = some cs →
      ∀ c ∈ cs, c ∈ acc ∨ ∃ a ∈ pairs, cpr ed a = L42.Col.PairRes.crossing c
  | [], acc, cs, h, c, hc => by
    simp only [cscan, Option.some.injEq] at h
    subst h
    exact Or.inl hc
  | a :: rest, acc, cs, h, c, hc => by
    unfold cscan at h
    cases hpa : cpr ed a with
    | none =>
      rw [hpa] at h
      rcases cscan_spec ed rest acc cs h c hc with h1 | ⟨a', ha', hc'⟩
      · exact Or.inl h1
      · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', hc'⟩
    | bad => rw [hpa] at h; simp at h
    | crossing c0 =>
      simp only [hpa] at h
      by_cases hany : acc.any (L42.Col.samePoint c0) = true
      · simp only [hany, if_true] at h; simp at h
      · simp only [hany, if_false, Bool.false_eq_true] at h
        rcases cscan_spec ed rest (acc ++ [c0]) cs h c hc with h1 | ⟨a', ha', hc'⟩
        · rcases List.mem_append.1 h1 with h2 | h2
          · exact Or.inl h2
          · simp at h2
            subst h2
            exact Or.inr ⟨a, List.mem_cons_self, hpa⟩
        · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', hc'⟩

def dirCol (D : Lean42.Spec.V3) (w : List ℕ) (e : ℕ) : L42.Col.P2 :=
  L42.Col.sub2 ((L42.Col.edgeData D w).getD e colD0).2.1 ((L42.Col.edgeData D w).getD e colD0).1

theorem sign_of_diagram (D : Lean42.Spec.V3) (w : List ℕ) {cs : List L42.Col.Crossing}
    (h : L42.Col.diagram D w = some cs) (c : L42.Col.Crossing) (hc : c ∈ cs) :
    (0 < c.sg ↔ 0 < L42.Col.cross2 (dirCol D w c.over.e) (dirCol D w c.under.e)) := by
  rw [cdiagram_eq] at h
  split_ifs at h <;> try simp at h
  have hsp := cscan_spec _ _ _ _ h c hc
  · have hsp := cscan_spec _ _ _ _ h c hc
    rcases hsp with h1 | ⟨a, _, ha⟩
    · simp at h1
    · unfold cpr at ha
      rcases examine_sign _ _ _ _ _ _ _ _ _ _ _ ha with ⟨hu, ho, hs⟩ | ⟨hu, ho, hs⟩
      · rw [hu, ho]; unfold dirCol; simpa using hs
      · rw [hu, ho]; unfold dirCol; simpa using hs

/-! ## Signed passages and codes -/

theorem zipIdx_map_gen {α β : Type} (f : α → β) : ∀ (l : List α) (n : ℕ),
    (l.map f).zipIdx n = (l.zipIdx n).map (fun p => (f p.1, p.2))
  | [], _ => rfl
  | a :: l, n => by
    simp only [List.map_cons, List.zipIdx_cons, zipIdx_map_gen f l (n + 1)]

theorem passagesS_map (cs : List L42.Col.Crossing) :
    (Lean42.MathPath.passagesS cs).map (fun p => (cE p.1, GEv.noPos p.2)) = Lean42.passages (cs.map cC) := by
  unfold Lean42.MathPath.passagesS Lean42.passages
  rw [zipIdx_map_gen, List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro x _
  simp [cC, cE, GEv.noPos]

theorem codeS_noPos (cs : List L42.Col.Crossing) :
    (Lean42.MathPath.codeS cs).map GEv.noPos = Lean42.codeOf (cs.map cC) := by
  have key : (Lean42.MathPath.sortedS cs).map (fun p => (cE p.1, GEv.noPos p.2)) =
      Lean42.sortedP (cs.map cC) := by
    unfold Lean42.MathPath.sortedS Lean42.sortedP
    rw [List.map_mergeSort (s := fun p q => !(Len52.EPt.lt q.1 p.1)) ?_, passagesS_map]
    intro a _ b _
    rfl
  unfold Lean42.MathPath.codeS Lean42.codeOf
  rw [← key, List.map_map, List.map_map]
  rfl

theorem mem_passagesS (cs : List L42.Col.Crossing) (x : L42.Col.EPt × GEv ℕ) :
    x ∈ Lean42.MathPath.passagesS cs ↔ ∃ j, ∃ h : j < cs.length,
      x = (cs[j].under, ⟨j, false, decide (0 < cs[j].sg)⟩) ∨ x = (cs[j].over, ⟨j, true, true⟩) := by
  unfold Lean42.MathPath.passagesS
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

theorem codeS_under (cs : List L42.Col.Crossing) {x : GEv ℕ} (hx : x ∈ Lean42.MathPath.codeS cs)
    (hf : x.over = false) :
    ∃ j, ∃ h : j < cs.length, x.cid = j ∧ x.pos = decide (0 < cs[j].sg) := by
  unfold Lean42.MathPath.codeS at hx
  obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hx
  have hpp : p ∈ Lean42.MathPath.passagesS cs := (List.mergeSort_perm _ _).mem_iff.1 hp
  obtain ⟨j, hj, hcase⟩ := (mem_passagesS cs p).1 hpp
  subst hpx
  rcases hcase with rfl | rfl
  · exact ⟨j, hj, rfl, rfl⟩
  · simp at hf

/-! ## The signs of `gevs` and the geometry of the projection -/

def dG (a b : ℚ) (e : Edge) : ℚ × ℚ :=
  ((prj a b e.2).1 - (prj a b e.1).1, (prj a b e.2).2 - (prj a b e.1).2)

def crossG (a b : ℚ) (n : CName) : ℚ := (dG a b n.1).1 * (dG a b n.2).2 - (dG a b n.1).2 * (dG a b n.2).1

/-- the sign of the crossing named `n = (over edge, under edge)` -/
def Gb (a b : ℚ) (n : CName) : Bool := decide (0 < crossG a b n)

theorem crossG_swap (a b : ℚ) (e e' : Edge) : crossG a b (e', e) = -(pd a b e e').2.2.1 := by
  simp only [crossG, dG, pd]; ring

theorem xing_pos_false {a b : ℚ} {e e' : Edge} {x : Xing} (h : xing a b e e' = some x)
    (hf : x.eOver = false) : x.pos = Gb a b (e', e) := by
  unfold Gb
  rw [xing_unfold] at h
  by_cases hd : (pd a b e e').2.2.1 = 0
  · rw [if_pos hd] at h; cases h
  · rw [if_neg hd] at h
    split_ifs at h with hint hz
    · cases h; simp at hf
    · cases h
      rw [crossG_swap]
      simp only
      by_cases hp : 0 < (pd a b e e').2.2.1
      · have hn : ¬ (0 < -(pd a b e e').2.2.1) := by linarith
        simp [hp, hn]
      · have hp' : (pd a b e e').2.2.1 < 0 := lt_of_le_of_ne (not_lt.1 hp) hd
        have hn : 0 < -(pd a b e e').2.2.1 := by linarith
        simp [hp, hn]

theorem gevs_pos (a b : ℚ) (es : List Edge) {e : GEv CName} (he : e ∈ gevs a b es) (hf : e.over = false) :
    e.pos = Gb a b e.cid := by
  unfold gevs at he
  obtain ⟨e0, _, he0⟩ := List.mem_flatMap.1 he
  obtain ⟨p, hp, hpe⟩ := List.mem_map.1 he0
  have hp' : p ∈ evOn a b es e0 := (sortPar_perm _).mem_iff.1 hp
  unfold evOn at hp'
  obtain ⟨e', _, hf'⟩ := List.mem_filterMap.1 hp'
  split_ifs at hf' with hna
  · unfold evFrom at hf'
    cases hx : xing a b e0 e' with
    | none => rw [hx] at hf'; simp at hf'
    | some x =>
      rw [hx] at hf'
      simp only [Option.map_some, Option.some.injEq] at hf'
      subst hf'
      subst hpe
      have hfx : x.eOver = false := hf
      simp only [hfx, Bool.false_eq_true, if_false, ite_false, ↓reduceIte]
      exact xing_pos_false hx hfx

/-! ## Geometry: the directions of the projection -/

theorem prj_ptOf (Dx Dy Dz : ℤ) (hz : Dz ≠ 0) (v : Len52.V3) :
    prj (dA Dx Dz) (dA Dy Dz) (ptOf v) =
      ((Dz : ℚ)⁻¹ * ((Len52.proj ⟨Dx, Dy, Dz⟩ v).a : ℚ), (Dz : ℚ)⁻¹ * ((Len52.proj ⟨Dx, Dy, Dz⟩ v).b : ℚ)) := by
  have hz' : (Dz : ℚ) ≠ 0 := by exact_mod_cast hz
  unfold prj dA ptOf Len52.proj
  simp only [Prod.mk.injEq]
  push_cast
  constructor <;> (field_simp; ring)

theorem dG_ptOf (Dx Dy Dz : ℤ) (hz : Dz ≠ 0) (v1 v2 : Len52.V3) :
    dG (dA Dx Dz) (dA Dy Dz) (ptOf v1, ptOf v2) =
      ((Dz : ℚ)⁻¹ * (((Len52.proj ⟨Dx, Dy, Dz⟩ v2).a - (Len52.proj ⟨Dx, Dy, Dz⟩ v1).a : ℤ) : ℚ),
       (Dz : ℚ)⁻¹ * (((Len52.proj ⟨Dx, Dy, Dz⟩ v2).b - (Len52.proj ⟨Dx, Dy, Dz⟩ v1).b : ℤ) : ℚ)) := by
  unfold dG
  dsimp only
  rw [prj_ptOf Dx Dy Dz hz, prj_ptOf Dx Dy Dz hz]
  simp only [Prod.mk.injEq]
  push_cast
  constructor <;> ring

theorem col_edge_getD (D : Lean42.Spec.V3) (w : List ℕ) (e : ℕ) (he : e < (Len52.vset w).length) :
    ((L42.Col.edgeData D w).getD e colD0).1.a = (Len52.proj ⟨D.x, D.y, D.z⟩ ((Len52.vset w).getD e 0)).a ∧
    ((L42.Col.edgeData D w).getD e colD0).1.b = (Len52.proj ⟨D.x, D.y, D.z⟩ ((Len52.vset w).getD e 0)).b ∧
    ((L42.Col.edgeData D w).getD e colD0).2.1.a =
      (Len52.proj ⟨D.x, D.y, D.z⟩ ((Len52.vset w).getD ((e + 1) % (Len52.vset w).length) 0)).a ∧
    ((L42.Col.edgeData D w).getD e colD0).2.1.b =
      (Len52.proj ⟨D.x, D.y, D.z⟩ ((Len52.vset w).getD ((e + 1) % (Len52.vset w).length) 0)).b := by
  have h1 : (Len52.edgeData ⟨D.x, D.y, D.z⟩ w).getD e Lean42.d0 =
      cEd ((L42.Col.edgeData D w).getD e colD0) := by
    rw [edgeData_eq, getD_edge]
  rw [edgeData_getD ⟨D.x, D.y, D.z⟩ w e he] at h1
  simp only [cEd, Prod.mk.injEq] at h1
  obtain ⟨h1a, h1b, h1c, h1d⟩ := h1
  exact ⟨(congrArg Len52.P2.a h1a).symm, (congrArg Len52.P2.b h1a).symm,
    (congrArg Len52.P2.a h1b).symm, (congrArg Len52.P2.b h1b).symm⟩

theorem getD_of_ge {α : Type} (l : List α) (n : ℕ) (d : α) (h : l.length ≤ n) : l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem length_colEdgeData (D : Lean42.Spec.V3) (w : List ℕ) :
    (L42.Col.edgeData D w).length = (Len52.vset w).length := by
  have h := congrArg List.length (edgeData_eq D w)
  rw [List.length_map, length_edgeData] at h
  exact h.symm

theorem dG_dirCol (D : Lean42.Spec.V3) (w : List ℕ) (hz : D.z ≠ 0) (e : ℕ) :
    dG (dA D.x D.z) (dA D.y D.z) ((edges ((Len52.vset w).map ptOf)).getD e (0, 0)) =
      ((D.z : ℚ)⁻¹ * (((dirCol D w e).a : ℤ) : ℚ), (D.z : ℚ)⁻¹ * (((dirCol D w e).b : ℤ) : ℚ)) := by
  by_cases he : e < (Len52.vset w).length
  · rw [edges_getD _ e he, dG_ptOf D.x D.y D.z hz]
    obtain ⟨h1, h2, h3, h4⟩ := col_edge_getD D w e he
    unfold dirCol L42.Col.sub2
    simp only [h1, h2, h3, h4]
  · have hl : (edges ((Len52.vset w).map ptOf)).length = (Len52.vset w).length := length_edges_map _
    rw [getD_of_ge _ _ _ (by rw [hl]; omega)]
    have hc : (L42.Col.edgeData D w).length = (Len52.vset w).length := length_colEdgeData D w
    unfold dirCol
    rw [getD_of_ge _ _ _ (by rw [hc]; omega)]
    simp [dG, prj, L42.Col.sub2, colD0]

theorem cross_scale (z : ℚ) (hz : z ≠ 0) (r1 r2 s1 s2 : ℤ) :
    0 < (z⁻¹ * (r1 : ℚ)) * (z⁻¹ * (s2 : ℚ)) - (z⁻¹ * (r2 : ℚ)) * (z⁻¹ * (s1 : ℚ)) ↔
      0 < r1 * s2 - r2 * s1 := by
  have key : (z⁻¹ * (r1 : ℚ)) * (z⁻¹ * (s2 : ℚ)) - (z⁻¹ * (r2 : ℚ)) * (z⁻¹ * (s1 : ℚ)) =
      (z⁻¹) ^ 2 * (((r1 * s2 - r2 * s1 : ℤ)) : ℚ) := by
    push_cast; ring
  have hp : (0 : ℚ) < (z⁻¹) ^ 2 := by
    have : z⁻¹ ≠ 0 := inv_ne_zero hz
    positivity
  rw [key, mul_pos_iff_of_pos_left hp, Int.cast_pos]

theorem sign_geom (D : Lean42.Spec.V3) (w : List ℕ) (hz : D.z ≠ 0) {cs : List L42.Col.Crossing}
    (h : L42.Col.diagram D w = some cs) {c : L42.Col.Crossing} (hc : c ∈ cs) :
    decide (0 < c.sg) = Gb (dA D.x D.z) (dA D.y D.z)
      ((edges ((Len52.vset w).map ptOf)).getD c.over.e (0, 0),
       (edges ((Len52.vset w).map ptOf)).getD c.under.e (0, 0)) := by
  unfold Gb crossG
  simp only [dG_dirCol D w hz]
  rw [decide_eq_decide]
  have hzq : (D.z : ℚ) ≠ 0 := by exact_mod_cast hz
  rw [cross_scale _ hzq]
  exact sign_of_diagram D w h c hc

/-! ## The count is invariant under changing the events that do not matter -/

theorem colG_congr_map (R : Type) [Quandle R] [Fintype R] [DecidableEq R] [Inhabited R] {ν : Type}
    [DecidableEq ν] (N : GEv ν → GEv ν) (hc : ∀ e, (N e).cid = e.cid) (G : List (GEv ν))
    (hN : ∀ e ∈ G, ∀ oc : ν → R, evMat oc (N e) = evMat oc e) :
    colG R (G.map N) = colG R G := by
  unfold colG
  have hn : names (G.map N) = names G := by
    unfold names
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun e _ => hc e
  have hg : ∀ oc : ν → R, gtr oc (G.map N) = gtr oc G := by
    intro oc
    have hm : (G.map N).map (evMat oc) = G.map (evMat oc) := by
      rw [List.map_map]
      exact List.map_congr_left fun e he => hN e he oc
    unfold gtr
    rw [hm]
  rw [hn]
  simp only [hg]

theorem tau_cs (es : List Edge) (cs : List L42.Col.Crossing) {k : ℕ} (hk : k < cs.length) :
    tauC es (cs.map cC) k = (es.getD cs[k].over.e (0, 0), es.getD cs[k].under.e (0, 0)) := by
  unfold tauC
  rw [List.getElem?_map, List.getElem?_eq_getElem hk]
  rfl

theorem colDirs_z {D : Lean42.Spec.V3} (hD : D ∈ L42.Col.colDirs) : 0 < D.z := by
  simp only [L42.Col.colDirs, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- the events with the sign replaced by the sign of the crossing; only the under events carry a sign -/
def NN (a b : ℚ) (e : GEv CName) : GEv CName := ⟨e.cid, e.over, if e.over then true else Gb a b e.cid⟩

/-- the main step: the count of colourings of the polygon is the count of the signed code -/
theorem bridge_core (R : Type) [Quandle R] [Fintype R] [DecidableEq R] [Inhabited R] (D : Lean42.Spec.V3)
    (w : List ℕ) {cs : List L42.Col.Crossing} (hz : 0 < D.z) (hpoly : Lean42.Spec.IsPolygon w)
    (h : L42.Col.diagram D w = some cs) :
    colP R (dA D.x D.z) (dA D.y D.z) (wpoly w) = colG R (Lean42.MathPath.codeS cs) := by
  have hw : Len52.IsPolygon w := (isPolygon_iff52 w).2 hpoly
  have hnd : (Len52.vset w).Nodup := hw.2.2.2
  have hz52 : 0 < (⟨D.x, D.y, D.z⟩ : Len52.V3).z := hz
  have h52 : Len52.diagram ⟨D.x, D.y, D.z⟩ w = some (cs.map cC) := by
    rw [diagram_fwd, h]; rfl
  have hzne : D.z ≠ 0 := hz.ne'
  have F1 : (gevs (dA D.x D.z) (dA D.y D.z) (edges ((Len52.vset w).map ptOf))).map GEv.noPos =
      (Lean42.codeOf (cs.map cC)).map
        (GEv.rename (tauC (edges ((Len52.vset w).map ptOf)) (cs.map cC))) := by
    rw [gevs_noPos]
    have hu := usort_eq_vv (D := ⟨D.x, D.y, D.z⟩) hz52 hnd h52
    have hv := vv_snd (edges ((Len52.vset w).map ptOf)) (cs.map cC)
    try dsimp only at hu
    rw [hu, hv]
  have F2 : (Lean42.MathPath.codeS cs).map GEv.noPos = Lean42.codeOf (cs.map cC) := codeS_noPos cs
  have hover : ∀ (oc : CName → R) (e : GEv CName), e.over = true →
      evMat oc (NN (dA D.x D.z) (dA D.y D.z) e) = evMat oc e := by
    intro oc e ho
    simp [NN, evMat, ho]
  have hN1 : ∀ e ∈ gevs (dA D.x D.z) (dA D.y D.z) (edges ((Len52.vset w).map ptOf)), ∀ oc : CName → R,
      evMat oc (NN (dA D.x D.z) (dA D.y D.z) e) = evMat oc e := by
    intro e he oc
    cases ho : e.over
    · have hp := gevs_pos (dA D.x D.z) (dA D.y D.z) _ he ho
      have hNe : NN (dA D.x D.z) (dA D.y D.z) e = e := by
        cases e with
        | mk c o p =>
          simp only at ho hp
          subst ho
          simp [NN, hp]
      rw [hNe]
    · exact hover oc e ho
  have hN2 : ∀ f ∈ (Lean42.MathPath.codeS cs).map
      (GEv.rename (tauC (edges ((Len52.vset w).map ptOf)) (cs.map cC))),
      ∀ oc : CName → R, evMat oc (NN (dA D.x D.z) (dA D.y D.z) f) = evMat oc f := by
    intro f hf oc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf
    cases hxo : x.over
    · obtain ⟨k, hk, hxk, hxp⟩ := codeS_under cs hx hxo
      have hgeo := sign_geom D w hzne h (List.getElem_mem hk)
      have hpos : x.pos = Gb (dA D.x D.z) (dA D.y D.z)
          (tauC (edges ((Len52.vset w).map ptOf)) (cs.map cC) x.cid) := by
        rw [hxk, tau_cs _ cs hk, hxp]
        exact hgeo
      have hNe : NN (dA D.x D.z) (dA D.y D.z) (GEv.rename
          (tauC (edges ((Len52.vset w).map ptOf)) (cs.map cC)) x) =
          GEv.rename (tauC (edges ((Len52.vset w).map ptOf)) (cs.map cC)) x := by
        simp only [NN, GEv.rename, hxo, Bool.false_eq_true, if_false]
        rw [hpos]
      rw [hNe]
    · exact hover oc _ (by simpa [GEv.rename] using hxo)
  have hinj : ∀ x ∈ names (Lean42.MathPath.codeS cs), ∀ y ∈ names (Lean42.MathPath.codeS cs),
      tauC (edges ((Len52.vset w).map ptOf)) (cs.map cC) x =
        tauC (edges ((Len52.vset w).map ptOf)) (cs.map cC) y → x = y := by
    have key : ∀ x ∈ names (Lean42.MathPath.codeS cs), ∃ j, ∃ hj : j < cs.length, x = j := by
      intro x hx
      obtain ⟨e, he, hex⟩ := (names_mem _ x).1 hx
      have hm : GEv.noPos e ∈ Lean42.codeOf (cs.map cC) := by
        rw [← F2]; exact List.mem_map_of_mem he
      obtain ⟨j, hj, hcase⟩ := (mem_codeOf (cs.map cC) _).1 hm
      refine ⟨j, by simpa using hj, ?_⟩
      rw [← hex]
      rcases hcase with hcase | hcase <;> exact congrArg GEv.cid hcase
    intro x hx y hy hxy
    obtain ⟨j, hj, rfl⟩ := key x hx
    obtain ⟨j', hj', rfl⟩ := key y hy
    have := Lean42.tau_inj hz52 hnd h52 (by simpa using hj) (by simpa using hj') hxy
    rw [this]
  have L2 : (gevs (dA D.x D.z) (dA D.y D.z) (edges ((Len52.vset w).map ptOf))).map
      (NN (dA D.x D.z) (dA D.y D.z)) =
      ((Lean42.MathPath.codeS cs).map
        (GEv.rename (tauC (edges ((Len52.vset w).map ptOf)) (cs.map cC)))).map
        (NN (dA D.x D.z) (dA D.y D.z)) := by
    have e1 : (gevs (dA D.x D.z) (dA D.y D.z) (edges ((Len52.vset w).map ptOf))).map
        (NN (dA D.x D.z) (dA D.y D.z)) =
        ((gevs (dA D.x D.z) (dA D.y D.z) (edges ((Len52.vset w).map ptOf))).map GEv.noPos).map
          (NN (dA D.x D.z) (dA D.y D.z)) := by
      rw [List.map_map]; rfl
    rw [e1, F1, ← F2]
    simp only [List.map_map, Function.comp_def]
    try rfl
  have hL1 := colG_congr_map R (NN (dA D.x D.z) (dA D.y D.z)) (fun _ => rfl)
    (gevs (dA D.x D.z) (dA D.y D.z) (edges ((Len52.vset w).map ptOf))) hN1
  have hL3 := colG_congr_map R (NN (dA D.x D.z) (dA D.y D.z)) (fun _ => rfl)
    ((Lean42.MathPath.codeS cs).map
      (GEv.rename (tauC (edges ((Len52.vset w).map ptOf)) (cs.map cC)))) hN2
  have hL4 := colG_renameOn (Q := R) (tauC (edges ((Len52.vset w).map ptOf)) (cs.map cC))
    (Lean42.MathPath.codeS cs) hinj
  unfold colP
  rw [← vset_ptOf w, ← hL4, ← hL3, ← L2, ← hL1]

end Lean42.ColB

namespace Lean42.MathPath
open Lean42 Lean42.Spec

theorem regStmt : RegStmt := by
  intro D w cs hD hpoly h
  have hz := Lean42.ColB.colDirs_z hD
  have hw : Len52.IsPolygon w := (isPolygon_iff52 w).2 hpoly
  have h52 : Len52.diagram ⟨D.x, D.y, D.z⟩ w = some (cs.map Lean42.ColB.cC) := by
    rw [Lean42.ColB.diagram_fwd, h]; rfl
  exact reg_of_diagram (D := ⟨D.x, D.y, D.z⟩) hz hw h52

theorem bridgeStmt : BridgeStmt := by
  intro R _ _ _ _ D w cs hD hpoly h
  exact Lean42.ColB.bridge_core R D w (Lean42.ColB.colDirs_z hD) hpoly h

end Lean42.MathPath
