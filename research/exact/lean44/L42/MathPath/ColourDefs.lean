/-
  The linear quandles, the signed Gauss code of a diagram, and the exact statements of the two bridges between
  `colCount` and the polygon count.  (Colour.lean assembles; ColourBridge.lean, ColourCode.lean prove the bridges.)
-/
import L42.MathPath.Defs
import Lean42.TopHypProof

namespace Lean42.MathPath
open Lean42 Lean42.Spec

/-! ## The linear Alexander quandle of `q` -/

/-- `S` is the inverse of the matrix `T` of `q`, modulo `p` -/
def LQInv (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) : Prop :=
  ∀ i j : Fin q.k, (∑ m : Fin q.k, S i m * ((q.t m j : ℕ) : ZMod q.p)) = (if i = j then 1 else 0) ∧
    (∑ m : Fin q.k, ((q.t i m : ℕ) : ZMod q.p) * S m j) = (if i = j then 1 else 0)

/-- the carrier `(Z/p)^k` of the linear quandle, with its inverse matrix as an index -/
def LinQ (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (_hS : LQInv q S) : Type :=
  Fin q.k → ZMod q.p

/-- matrix times vector -/
def mv {k p : ℕ} (M : Fin k → Fin k → ZMod p) (x : Fin k → ZMod p) : Fin k → ZMod p := fun i => ∑ j, M i j * x j

theorem mv_add {k p : ℕ} (M : Fin k → Fin k → ZMod p) (x y : Fin k → ZMod p) : mv M (x + y) = mv M x + mv M y := by
  funext i; simp [mv, mul_add, Finset.sum_add_distrib]

theorem mv_sub {k p : ℕ} (M : Fin k → Fin k → ZMod p) (x y : Fin k → ZMod p) : mv M (x - y) = mv M x - mv M y := by
  funext i; simp [mv, mul_sub, Finset.sum_sub_distrib]

theorem mv_mv {k p : ℕ} (M N : Fin k → Fin k → ZMod p)
    (h : ∀ i j, ∑ m, M i m * N m j = if i = j then 1 else 0) (x : Fin k → ZMod p) : mv M (mv N x) = x := by
  funext i
  simp only [mv, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, h]
  simp

/-- the matrix `T` of `q`, modulo `p` -/
def tM (q : L42.Col.LQ) : Fin q.k → Fin q.k → ZMod q.p := fun i j => ((q.t i j : ℕ) : ZMod q.p)

/-- the operation of a linear quandle -/
def lact {k p : ℕ} (M : Fin k → Fin k → ZMod p) (x y : Fin k → ZMod p) : Fin k → ZMod p := x - mv M x + mv M y

theorem lact_dist {k p : ℕ} (M : Fin k → Fin k → ZMod p) (x y z : Fin k → ZMod p) :
    lact M x (lact M y z) = lact M (lact M x y) (lact M x z) := by
  simp only [lact, mv_add, mv_sub]; abel

theorem lact_inv {k p : ℕ} (M N : Fin k → Fin k → ZMod p)
    (h : ∀ i j, ∑ m, M i m * N m j = if i = j then 1 else 0) (x y : Fin k → ZMod p) :
    lact M x (lact N x y) = y := by
  simp only [lact, mv_add, mv_sub, mv_mv M N h]; abel

theorem lact_fix {k p : ℕ} (M : Fin k → Fin k → ZMod p) (x : Fin k → ZMod p) : lact M x x = x := by
  simp only [lact]; abel

/-- `x ◃ y = (1 - T) x + T y`

References (from memory, not confirmed): R. H. Crowell, R. H. Fox, *Introduction to Knot Theory*, 1963 (Fox
colourings); D. Joyce, *J. Pure Appl. Algebra* 23 (1982) 37-65, and S. V. Matveev, *Mat. Sb.* 119 (1982) (quandles). -/
instance (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (hS : LQInv q S) :
    Quandle (LinQ q S hS) where
  act x y := lact (tM q) x y
  self_distrib := by intro x y z; exact lact_dist (tM q) x y z
  invAct x y := lact S x y
  left_inv := by intro x y; exact lact_inv S (tM q) (fun i j => (hS i j).1) x y
  right_inv := by intro x y; exact lact_inv (tM q) S (fun i j => (hS i j).2) x y
  fix := by intro x; exact lact_fix (tM q) x

instance (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (hS : LQInv q S) [NeZero q.p] :
    Fintype (LinQ q S hS) :=
  inferInstanceAs (Fintype (Fin q.k → ZMod q.p))

instance (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (hS : LQInv q S) :
    DecidableEq (LinQ q S hS) :=
  inferInstanceAs (DecidableEq (Fin q.k → ZMod q.p))

instance (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (hS : LQInv q S) :
    Inhabited (LinQ q S hS) :=
  ⟨fun _ => 0⟩

/-! ## Signed Gauss codes of the diagram `L42.Col.diagram` -/

/-- the passages of the crossings, with the sign of each crossing on its under passage -/
def passagesS (cs : List L42.Col.Crossing) : List (L42.Col.EPt × GEv ℕ) :=
  cs.zipIdx.flatMap fun x =>
    [(x.1.under, ⟨x.2, false, decide (0 < x.1.sg)⟩), (x.1.over, ⟨x.2, true, true⟩)]

/-- the passages sorted along the walk -/
def sortedS (cs : List L42.Col.Crossing) : List (L42.Col.EPt × GEv ℕ) :=
  (passagesS cs).mergeSort fun p q => !(L42.Col.EPt.lt q.1 p.1)

/-- the signed Gauss code of a diagram -/
def codeS (cs : List L42.Col.Crossing) : List (GEv ℕ) := (sortedS cs).map Prod.snd

/-- the number of colourings of the polygon `P` at the direction `(a, b)` by the linear quandle -/
noncomputable def qCount (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (hS : LQInv q S)
    [NeZero q.p] (a b : ℚ) (P : List Pt) : ℕ :=
  colP (LinQ q S hS) a b P

/-- the number of colourings of the signed Gauss code of a diagram by the linear quandle -/
noncomputable def codeCount (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (hS : LQInv q S)
    [NeZero q.p] (cs : List L42.Col.Crossing) : ℕ :=
  colG (LinQ q S hS) (codeS cs)

/-- ColourBridge.lean: a regular diagram gives a regular projection of the polygon ... -/
def RegStmt : Prop :=
  ∀ (D : V3) (w : List ℕ) (cs : List L42.Col.Crossing), D ∈ L42.Col.colDirs → IsPolygon w →
    L42.Col.diagram D w = some cs → Reg (dA D.x D.z) (dA D.y D.z) (edges (wpoly w))

/-- ... and the polygon count, for any finite quandle, is the count of the signed code of the diagram. -/
def BridgeStmt : Prop :=
  ∀ (R : Type) [Quandle R] [Fintype R] [DecidableEq R] [Inhabited R] (D : V3) (w : List ℕ)
    (cs : List L42.Col.Crossing), D ∈ L42.Col.colDirs → IsPolygon w → L42.Col.diagram D w = some cs →
    colP R (dA D.x D.z) (dA D.y D.z) (wpoly w) = colG R (codeS cs)

/-- ColourCode.lean: for the nonempty diagram of a polygon word, the number of solutions of the linear system
    is the number of colourings of the signed code. -/
def CodeStmt : Prop :=
  ∀ (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (hS : LQInv q S) [NeZero q.p] (D : V3) (w : List ℕ)
    (cs : List L42.Col.Crossing), D ∈ L42.Col.colDirs → IsPolygon w → L42.Col.diagram D w = some cs → cs ≠ [] →
    L42.Col.colCount q cs = codeCount q S hS cs

end Lean42.MathPath
