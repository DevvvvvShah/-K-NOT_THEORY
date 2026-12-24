# The definitions behind `lower_bound_of_search`, and what a referee should check

A Lean proof shows its statement follows from its definitions.  It does not show the definitions say what the paper
means.  The standard axioms do not protect against that; this page is for checking it.

## The statement (`u2rs/bridge/Bridge/Campaign.lean`)
```lean
theorem lower_bound_of_search (P : List Pt) (hP : PlanePrime P) (hnt : ∀ u, KnotType P u → u.length ≠ 4)
    (L : Nat) (hL : L ≤ 54)
    (H : ∀ n, 8 ≤ n → n < L → n % 2 = 0 → ∃ F : FinishedRange n (fun w => ¬ KnotType P w), F.L ≠ []) :
    ∀ u, KnotType P u → L ≤ u.length
```

## The objects (`lean44/Lean42`)
```lean
abbrev Pt := Fin 3 → ℚ
def IsPolygon (w : List Nat) : Prop :=                       -- a self-avoiding closed lattice walk, letters 0..5
  4 ≤ w.length ∧ (∀ d ∈ w, d < 6) ∧ vtx w w.length = 0 ∧ (vset w).Nodup
def Simple (L : List Pt) : Prop :=
  3 ≤ L.length ∧ L.Nodup ∧ ∀ e ∈ edges L, ∀ e' ∈ edges L, e ≠ e' → PairOK e e'
def PairOK (e e' : Pt × Pt) : Prop :=                        -- edges meet only in common endpoints
  ∀ x, x ∈ seg e.1 e.2 → x ∈ seg e'.1 e'.2 → (x = e.1 ∨ x = e.2) ∧ (x = e'.1 ∨ x = e'.2)
def DeltaMove (P Q : List Pt) : Prop :=                      -- Burde-Zieschang 1.6
  ∃ a b c R, P = a :: b :: R ∧ Q = a :: c :: b :: R ∧ Simple P ∧ Simple Q ∧ tri a b c ∩ pset P = seg a b
inductive Step : List Pt → List Pt → Prop                    -- delta, rotate the list, reverse it, translate
def Equiv (P Q : List Pt) : Prop := Relation.EqvGen Step P Q
def IsSym (f : Nat → Nat) : Prop := ...                      -- a permutation of the 6 directions keeping opposites
def KnotType (P : List Pt) (w : List ℕ) : Prop :=            -- includes mirror images
  IsPolygon w ∧ ∃ f, IsSym f ∧ Equiv (wpoly w) (P.map (symMat f))
```

## Primeness (`lean44/L42/MathPath/Defs.lean`)
```lean
def ArcMove (σ h : ℚ) (l l' : List Pt) : Prop :=             -- a Delta-move of an arc, in h ≤ σ·z, ends fixed
  ∃ X Y a b c, l = X ++ a :: b :: Y ∧ l' = X ++ a :: c :: b :: Y ∧ ArcSimple l ∧ ArcSimple l' ∧
    tri a b c ∩ aset l = seg a b ∧ ∀ x ∈ l', h ≤ σ * hz x
def ArcTrivial (σ h : ℚ) (X) (l) (Y) : Prop := Relation.EqvGen (ArcMove σ h) (X :: (l ++ [Y])) [X, Y]
def PlanePrime (P : List Pt) : Prop :=
  ∀ f, IsSym f → ∀ X Y up lo h,
    Simple (X :: (up ++ Y :: lo)) → Equiv (X :: (up ++ Y :: lo)) (P.map (symMat f)) →
    up ≠ [] → lo ≠ [] → hz X = h → hz Y = h → (∀ x ∈ up, h < hz x) → (∀ x ∈ lo, hz x < h) →
    ArcTrivial 1 h X up Y ∨ ArcTrivial (-1) (-h) Y lo X
```

## What can go wrong, and where each stands
The two directions of error are different.  A hypothesis that is too **strong** can make the theorem say nothing.
An equivalence that is too **weak** makes `KnotType` miss polygons of the knot, so the bound covers less than claimed.

| Definition | Risk | Standing |
|---|---|---|
| `Equiv` too weak | the bound would miss polygons of the knot | It is Burde-Zieschang Δ-equivalence, equal to PL isotopy (their Prop. 1.10). **Over ℚ, not ℝ**: rational and real Δ-equivalence of rational polygons agree by perturbation. Paper argument; cite it. |
| `Equiv` too coarse | all knots equal, theorem useless | Ruled out in Lean: `colour_invariant` is proved for it, so colour counts separate knots. |
| `PlanePrime` stronger than "prime" | theorem would not apply to real prime knots | Textbook prime implies it: a horizontal plane plus ∞ is a sphere, and an unknotted arc in a half-space can be moved straight by Δ-moves fixing its ends. **Paper argument, not in Lean.** |
| `PlanePrime` satisfied by nothing | theorem vacuous | **No Lean witness** that any nontrivial knot satisfies it. It rests on the line above and on the classical fact that the knots are prime. |
| `PlanePrime` weaker than "prime" | none for soundness | the theorem is proved from it, so it would only apply to more knots |
| `FinishedRange` never satisfiable (runs never return `ok` in the Lean model) | theorem vacuous | **No Lean witness** of a returning run. Real runs return, and the model is Aeneas' translation, but nothing evaluates it. Cheapest gap to close: evaluate one small campaign in Lean. |
| `wordInOut` not meaning "was output" | hypothesis could be trivial | It says the encoded word is a member of the run's output list (`Proofs/Main.lean:123`). |

Also worth one sentence in the paper: the bound is for the knot **and its mirror image** (same stick number on the
lattice), and it assumes checked arithmetic (`overflow-checks = true`) for a binary.

## References for the paper
"Checked" means a web search on 2026-12-24 found a source for the attribution.  None was checked against the book or
paper itself: **verify numbers and page references before citing.**

| Used for | Reference | Status |
|---|---|---|
| `DeltaMove`, `Equiv` | G. Burde, H. Zieschang, *Knots*, 2nd ed., de Gruyter 2003: Definitions 1.6, 1.7 | definition numbers checked (cited in lecture notes) |
| Δ-equivalence = isotopy | the same, Proposition 1.10 | **number not confirmed** |
| primeness (`PlanePrime`) | W. B. R. Lickorish, *An Introduction to Knot Theory*, GTM 175, Springer 1997, ch. 2 | book confirmed; chapter not checked |
| colouring invariant (`colour_invariant`) | R. H. Crowell, R. H. Fox, *Introduction to Knot Theory*, 1963 (Fox colourings); D. Joyce, *J. Pure Appl. Algebra* 23 (1982) 37-65 and S. V. Matveev, *Mat. Sb.* 119 (1982) (quandles) | **from memory, not confirmed** |
| trefoil: 24 steps, minimal | Y. Diao, *J. Knot Theory Ramifications* 2 (1993) 413-425 | result checked; volume and pages from memory |
| known lattice step numbers and bounds | R. Scharein et al., *J. Phys. A* 42 (2009) 475006; OEIS A366190 | checked (4_1 = 30, 5_1 = 34 from secondary sources) |
| the Rust-to-Lean translation | S. Ho, J. Protzenko, *Aeneas: Rust verification by functional translation*, ICFP 2022 | from memory |
