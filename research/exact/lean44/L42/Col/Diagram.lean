/-
  L42.Col.Diagram — the knot diagram of a lattice polygon under a linear projection, and its colourings by
  a linear Alexander quandle.  Part of the statement: the hypothesis `TopHypQ` (L42/Final.lean) is a
  statement about exactly these definitions.  Exact integer arithmetic only.

  The diagram is the one of the 5_2 proof (`Len52/Diagram.lean`), with one more datum per crossing, its
  sign.

  Projection.  Fix D = (Dx, Dy, Dz) with all three coordinates non-zero.  A point p = (x, y, z) is drawn at
  pi(p) = (Dz*x - Dx*z, Dz*y - Dy*z) (pi(D) = 0, rank 2) and has height h(p) = Dx*x + Dy*y + Dz*z; at a
  crossing the strand of larger height is the over-strand.

  Regular projection (Burde-Zieschang, Knots, Ch. 1; Lickorish, An Introduction to Knot Theory, Ch. 1): the
  image of the polygon has only finitely many multiple points, all of them double points, and no vertex is
  mapped onto a double point.  For straight edges this is checked pair by pair:
  * no edge is mapped to a point (D has no zero coordinate, so pi(unit d) != 0);
  * two edges that share a vertex have images that meet only in the image of that vertex;
  * two edges that do not share a vertex have disjoint images, or images that cross in one point that is
    interior to both, and the two edges have different heights there;
  * no two such crossing points coincide (no triple points).

  Arcs.  Walk along the polygon from v_0.  Every crossing is passed twice, once on the under-strand.  Sort
  the under-passages by (edge index, position on the edge): u_0 < u_1 < ... < u_{c-1}.  Arc number e runs
  from u_e to u_{e+1} (indices mod c).  A point that is not an under-passage lies on arc
  (#{under-passages before it} - 1) mod c.  The crossing with under-passage u_e has incoming arc e-1,
  outgoing arc e and over-arc o (the arc of its over-passage).

  Sign.  The sign of a crossing is the sign of cross2(r_over, r_under), where r_over, r_under are the drawn
  directions of the over- and the under-edge.  This is the usual sign of an oriented crossing, or its
  negative for every crossing of the diagram at once (pi may reverse the orientation of the drawing plane).

  Linear Alexander quandle (Joyce, A classifying invariant of knots, the knot quandle, J. Pure Appl.
  Algebra 23 (1982), section 1; Elhamdadi-Nelson, Quandles, AMS Student Math. Library 74 (2015), Ch. 2):
  a modulus p >= 2, a size k and an invertible k x k matrix T over Z/p make M = (Z/p)^k a quandle with
  x |> y = T x + (I - T) y.  A colouring of the diagram assigns a vector x_a in M to every arc a such that
  at every crossing with incoming arc a, outgoing arc b and over-arc o:
    sign > 0:  x_b = T x_a + (I - T) x_o,       sign < 0:  x_a = T x_b + (I - T) x_o.
  `colCount q cs` is the number of colourings.  By the theorem of Joyce (quoted, not proved here; it is the
  invariance of quandle colourings under the Reidemeister moves) it is a knot invariant.  Changing all signs
  at once replaces T by T^-1 (solve the relation for the other arc), and so do the mirror image and the
  reversal of the knot; so for a knot K the count of every regular diagram of every polygon of type K or
  of its mirror image is c_K(T) or c_K(T^-1).

  A colouring is stored as one list x of k*c numbers in [0, p): the vector of arc a is x[a*k], ...,
  x[a*k+k-1].  Each crossing gives k linear equations over Z/p, stored as coefficient rows in [0, p).
-/
import Lean42.Spec

namespace L42.Col
open Lean42.Spec

structure P2 where
  a : Int
  b : Int
deriving DecidableEq, Repr

def proj (D v : V3) : P2 := ⟨D.z * v.x - D.x * v.z, D.z * v.y - D.y * v.z⟩
def height (D v : V3) : Int := D.x * v.x + D.y * v.y + D.z * v.z

def cross2 (r s : P2) : Int := r.a * s.b - r.b * s.a
def dot2 (r s : P2) : Int := r.a * s.a + r.b * s.b
def sub2 (p q : P2) : P2 := ⟨p.a - q.a, p.b - q.b⟩

/-- a point on edge `e` at parameter `num / den` (den > 0) -/
structure EPt where
  e : Nat
  num : Int
  den : Int
deriving DecidableEq, Repr

/-- strict order of positions along the walk -/
def EPt.lt (p q : EPt) : Bool := p.e < q.e || (p.e == q.e && p.num * q.den < q.num * p.den)

structure Crossing where
  under : EPt
  over : EPt
  /-- the crossing point, as (X, Y) / den with den > 0 -/
  X : Int
  Y : Int
  den : Int
  /-- the sign of cross2 (over direction) (under direction): +1 or -1 -/
  sg : Int
deriving Repr

/-- result of examining two edges: they do not meet, they cross (with data), or the projection is
    not regular -/
inductive PairRes where
  | none
  | crossing (c : Crossing)
  | bad

/-- examine the images of edge i (p1 -> p2, heights h1 -> h2) and edge j (q1 -> q2, heights g1 -> g2)
    of two edges that share no vertex -/
def examine (i j : Nat) (p1 p2 q1 q2 : P2) (h1 h2 g1 g2 : Int) : PairRes :=
  let r := sub2 p2 p1
  let s := sub2 q2 q1
  let qp := sub2 q1 p1
  let den0 := cross2 r s
  if den0 = 0 then
    -- parallel images: regular only if they are disjoint
    if cross2 qp r ≠ 0 then .none
    else
      let rr := dot2 r r
      let t0 := dot2 qp r
      let t1 := dot2 (sub2 q2 p1) r
      let lo := min t0 t1
      let hi := max t0 t1
      if hi < 0 ∨ lo > rr then .none else .bad
  else
    let sg : Int := if den0 > 0 then 1 else -1
    let den := den0 * sg
    let tn := cross2 qp s * sg     -- t = tn / den on edge i
    let un := cross2 qp r * sg     -- u = un / den on edge j
    if tn < 0 ∨ tn > den ∨ un < 0 ∨ un > den then .none
    else if tn = 0 ∨ tn = den ∨ un = 0 ∨ un = den then .bad
    else
      let hi := h1 * den + tn * (h2 - h1)      -- den * (height of edge i at the crossing)
      let hj := g1 * den + un * (g2 - g1)
      let X := p1.a * den + tn * r.a
      let Y := p1.b * den + tn * r.b
      -- edge i under: over direction s, under direction r, sign of cross2 s r = -sign den0
      if hi = hj then .bad
      else if hi < hj then .crossing ⟨⟨i, tn, den⟩, ⟨j, un, den⟩, X, Y, den, -sg⟩
      else .crossing ⟨⟨j, un, den⟩, ⟨i, tn, den⟩, X, Y, den, sg⟩

/-- the images of the n edges: edge i runs from vertex i to vertex i+1 (mod n) -/
def edgeData (D : V3) (w : List Nat) : List (P2 × P2 × Int × Int) :=
  let vs := vset w
  let n := vs.length
  (List.range n).map fun i =>
    let a := vs.getD i 0
    let b := vs.getD ((i + 1) % n) 0
    (proj D a, proj D b, height D a, height D b)

/-- all pairs (i, j), i < j, of edges that share no vertex -/
def nonAdjPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j => i < j ∧ j ≠ i + 1 ∧ ¬ (i = 0 ∧ j = n - 1)).map fun j => (i, j)

def samePoint (c d : Crossing) : Bool := c.X * d.den == d.X * c.den && c.Y * d.den == d.Y * c.den

/-- the crossings of the diagram, or `none` if the projection is not regular -/
def diagram (D : V3) (w : List Nat) : Option (List Crossing) := Id.run do
  if D.x = 0 ∨ D.y = 0 ∨ D.z = 0 then return none
  let ed := edgeData D w
  let n := ed.length
  -- edges sharing a vertex: consecutive edges i, i+1 (mod n) must not have opposite images
  for i in List.range n do
    let (p1, p2, _, _) := ed.getD i (⟨0,0⟩, ⟨0,0⟩, 0, 0)
    let (q1, q2, _, _) := ed.getD ((i + 1) % n) (⟨0,0⟩, ⟨0,0⟩, 0, 0)
    let r := sub2 p2 p1
    let s := sub2 q2 q1
    if r = ⟨0, 0⟩ ∨ (cross2 r s = 0 ∧ dot2 r s ≤ 0) then return none
  let mut cs : List Crossing := []
  for (i, j) in nonAdjPairs n do
    let (p1, p2, h1, h2) := ed.getD i (⟨0,0⟩, ⟨0,0⟩, 0, 0)
    let (q1, q2, g1, g2) := ed.getD j (⟨0,0⟩, ⟨0,0⟩, 0, 0)
    match examine i j p1 p2 q1 q2 h1 h2 g1 g2 with
    | .none => pure ()
    | .bad => return none
    | .crossing c =>
      if cs.any (samePoint c) then return none
      cs := cs ++ [c]
  return some cs

/-- x put before the first element it is not after -/
def insertPos (x : EPt) : List EPt → List EPt
  | [] => [x]
  | y :: ys => if EPt.lt y x then y :: insertPos x ys else x :: y :: ys

/-- under-passages sorted along the walk (a stable insertion sort: structural recursion, so that the
    kernel can evaluate it, which it cannot do for `List.mergeSort`) -/
def underSorted (cs : List Crossing) : List EPt :=
  (cs.map (·.under)).foldr insertPos []

/-- index of an under-passage in the sorted list -/
def idxOf (us : List EPt) (p : EPt) : Nat := us.findIdx (· == p)

/-- arc containing a point that is not an under-passage -/
def arcAt (us : List EPt) (p : EPt) : Nat :=
  let k := (us.filter (fun q => EPt.lt q p)).length
  (k + us.length - 1) % us.length

/-! ## Linear Alexander quandles and colourings -/

/-- the quandle (Z/p)^k with x |> y = T x + (I - T) y; `T` is the list of the k rows of T, entries in
    [0, p)

References (from memory, not confirmed): R. H. Crowell, R. H. Fox, *Introduction to Knot Theory*, 1963 (Fox
colourings); D. Joyce, *J. Pure Appl. Algebra* 23 (1982) 37-65, and S. V. Matveev, *Mat. Sb.* 119 (1982) (quandles). -/
structure LQ where
  p : Nat
  k : Nat
  T : List (List Nat)
deriving Repr

/-- entry (i, j) of T -/
def LQ.t (q : LQ) (i j : Nat) : Nat := (q.T.getD i []).getD j 0

/-- entry (i, j) of I - T, in [0, p) -/
def LQ.u (q : LQ) (i j : Nat) : Nat := ((if i = j then 1 else 0) + q.p - q.t i j % q.p) % q.p

/-- minus a, in [0, p) -/
def negM (p a : Nat) : Nat := (p - a % p) % p

/-- the (outgoing, incoming) arcs of a crossing: for sign > 0 the outgoing arc of the relation is the arc
    after the under-passage, for sign < 0 the arc before it -/
def ends (c e : Nat) (sg : Int) : Nat × Nat :=
  if sg > 0 then (e, (e + c - 1) % c) else ((e + c - 1) % c, e)

/-- row i of the relation at a crossing with relation arcs `out`, `inn` and over-arc `o`, among c arcs:
    the coefficients of  x_out[i] - sum_j T[i][j] x_inn[j] - sum_j (I-T)[i][j] x_o[j]  (mod p) -/
def relRow (q : LQ) (c out inn o i : Nat) : List Nat :=
  (List.range (q.k * c)).map fun pos =>
    ((if pos = out * q.k + i then 1 else 0) +
      ((List.range q.k).map fun j =>
        (if pos = inn * q.k + j then negM q.p (q.t i j) else 0) +
        (if pos = o * q.k + j then negM q.p (q.u i j) else 0)).sum) % q.p

/-- the colouring equations of the diagram, k rows per crossing -/
def qRows (q : LQ) (cs : List Crossing) : List (List Nat) :=
  let us := underSorted cs
  let c := cs.length
  cs.flatMap fun cr =>
    let e := idxOf us cr.under
    let o := arcAt us cr.over
    let oi := ends c e cr.sg
    (List.range q.k).map fun i => relRow q c oi.1 oi.2 o i

/-- the dot product of a row with a vector -/
def dotN (r x : List Nat) : Nat := (List.zipWith (· * ·) r x).sum

/-- all lists of length n with entries in [0, p) -/
def allVecs : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, p => (List.range p).flatMap fun a => (allVecs n p).map (a :: ·)

/-- x solves every row modulo p -/
def solvesB (p : Nat) (R : List (List Nat)) (x : List Nat) : Bool := R.all fun r => dotN r x % p == 0

/-- the number of colourings of the diagram with crossings cs by the quandle q

References (from memory, not confirmed): R. H. Crowell, R. H. Fox, *Introduction to Knot Theory*, 1963 (Fox
colourings); D. Joyce, *J. Pure Appl. Algebra* 23 (1982) 37-65, and S. V. Matveev, *Mat. Sb.* 119 (1982) (quandles). -/
def colCount (q : LQ) (cs : List Crossing) : Nat :=
  ((allVecs (q.k * cs.length) q.p).filter (solvesB q.p (qRows q cs))).length

end L42.Col
