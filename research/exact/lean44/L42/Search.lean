/-
  L42.Search — the two-ended search for the n = 42 proof (stage A of N42_PLAN.md: the program; its
  completeness proof comes later, in the style of research/exact/lean/Len52/SP).

  The polygon is v_0 = origin, v_1, ..., v_n = v_0 with word w_0 ... w_{n-1}.  The search grows a head
  forward from the origin (letters w_0, w_1, ...) and a tail backward from the origin (letters
  w_{n-1}, w_{n-2}, ...).  What is left is a walk of R = n - H - T letters from the head end Hd = v_H to the
  tail end Tl = v_{n-T}.  The first 4 letters alternate head, tail, head, tail; after that the search
  extends the end with fewer letters that pass the cheap filters (fail first).  Every word is reached
  along exactly one path, because the choice of end depends only on the current head and tail.

  Tests on a prefix (each one is passed by every word with `Survive` (Lean42/Spec.lean), so it only
  prunes):
  * self-avoidance; every vertex but v_0 lies in the allowed box and above the origin (DMON3);
  * no reversal and no U-turn inside the head and inside the tail (DMON6 with k = 1);
  * DMON4 (w_0 < rev w_{n-1}) as soon as both letters exist;
  * DMON5: the axis counts can still end with #z <= #y <= #x;
  * DMON6: curtain obligations for windows inside the head that end at the new head letter, and windows
    inside the tail that start at the new tail letter;
  * DMON7: corner obligations at the vertex that gets its second letter;
  * every pending obligation has a site within reach (d(Hd, s) + d(s, Tl) <= R) with two usable
    neighbours;
  * the travel bound: the walk from Hd to Tl through all single-site obligations covers, on each axis,
    the span of those sites and of its two ends;
  * optionally (cfg.gwLo <= R <= cfg.gwHi) the GW3 walk bound: some walk of at most R letters from Hd to
    Tl through free allowed cells, without reversal or U-turn (also at both junctions), visits a site of
    each of at most 6 pending obligations (those with fewest sites).
  At a closed walk the whole word is checked against `Survive` (leafOk), so the output is the set of
  words with `Survive` whatever the prefix tests do, as long as they are sound.

  Points are packed as in Len52.Search: (x, y, z) with |x|, |y| <= 31, -3 <= z <= 28 is
  (x + 32) + 64 (y + 32) + 4096 (z + 3).
-/
import L42.Limits
import Std.Data.HashMap
import Lean42.Spec
import L42.Spec2

namespace L42

open Lean42.Spec (axis countAxis)

/-! ## Points -/

def NS : Nat := 64 * 64 * 32
def ORG : Nat := 32 + 64 * 32 + 4096 * 3

@[inline] def cx (p : Nat) : Int := ((p % 64 : Nat) : Int) - 32
@[inline] def cy (p : Nat) : Int := (((p / 64) % 64 : Nat) : Int) - 32
@[inline] def cz (p : Nat) : Int := ((p / 4096 : Nat) : Int) - 3

/-- the opposite direction -/
@[inline] def rv (d : Nat) : Nat := if d % 2 = 0 then d + 1 else d - 1

/-- one unit step in direction d (0..5 = e w n s u d). Written as a chain of `if`s rather than a
`match`: Lean 4.36 cannot generate the equation lemmas of the `match` form in reasonable time. -/
@[inline] def mv (p d : Nat) : Nat :=
  if d = 0 then p + 1 else if d = 1 then p - 1 else if d = 2 then p + 64 else if d = 3 then p - 64
  else if d = 4 then p + 4096 else p - 4096

theorem mv_0 (p : Nat) : mv p 0 = p + 1 := by simp [mv]
theorem mv_1 (p : Nat) : mv p 1 = p - 1 := by simp [mv]
theorem mv_2 (p : Nat) : mv p 2 = p + 64 := by simp [mv]
theorem mv_3 (p : Nat) : mv p 3 = p - 64 := by simp [mv]
theorem mv_4 (p : Nat) : mv p 4 = p + 4096 := by simp [mv]
theorem mv_5 (p : Nat) : mv p 5 = p - 4096 := by simp [mv]

/-- one unit step against direction d -/
@[inline] def back (p d : Nat) : Nat := mv p (rv d)

@[inline] def absd (a b : Nat) : Nat := if a ≤ b then b - a else a - b

/-- Manhattan distance of two packed points -/
@[inline] def mdist (a b : Nat) : Nat :=
  absd (a % 64) (b % 64) + absd ((a / 64) % 64) ((b / 64) % 64) + absd (a / 4096) (b / 4096)

/-- the points a vertex other than the origin may occupy: greater than the origin in (z, y, x) order and
    inside the box |x|, |y| <= boxXY%, z <= boxZ%, the table of the Rust search (every vertex of a representative word of
    length <= maxN lies in it, `vtx_VB`, `vtx_z8`) -/
def allowedB (p : Nat) : Bool :=
  decide (p < NS) &&
  (decide (cz p > 0) || (decide (cz p = 0) && (decide (cy p > 0) || (decide (cy p = 0) && decide (cx p > 0))))) &&
  decide ((cx p).natAbs ≤ boxXY%) && decide ((cy p).natAbs ≤ boxXY%) && decide (cz p ≤ boxZ%)

def allowedTab : Array Bool := Array.ofFn (n := NS) fun i => allowedB i.val

@[inline] def allowed (p : Nat) : Bool := allowedTab.getD p false

@[inline] def occAt (occ : Array Bool) (p : Nat) : Bool := occ.getD p false

/-- occupancy after the new vertex nx is placed (`occ` itself does not contain nx yet) -/
@[inline] def occ' (occ : Array Bool) (nx p : Nat) : Bool := p == nx || occAt occ p

/-! ## Search state -/

/-- counts of letters per axis -/
structure Cnt where
  x : Nat
  y : Nat
  z : Nat

@[inline] def Cnt.inc (c : Cnt) (A : Nat) : Cnt :=
  match A with | 0 => { c with x := c.x + 1 } | 1 => { c with y := c.y + 1 } | _ => { c with z := c.z + 1 }

/-- the axis counts can still end with z <= y <= x after `rem` more letters, in a word of length N -/
@[inline] def cntOk (N rem : Nat) (c : Cnt) : Bool :=
  !(decide (N < 2 * max c.y c.z + c.z) || decide (c.y + rem < c.z) || decide (c.x + rem < c.y))

/-- an obligation: a list of sites, one of which must become a vertex -/
abbrev Ob := List Nat

/-- The state of a node.  `hp` = v_H, ..., v_0 (head positions, newest first), `hd` = w_{H-1}, ..., w_0;
    `tp` = v_{n-T}, ..., v_{n-1}, v_n (tail positions, newest first; v_n = origin), `td` = w_{n-T}, ...,
    w_{n-1}. -/
structure St where
  H : Nat
  T : Nat
  hp : List Nat
  hd : List Nat
  tp : List Nat
  td : List Nat
  c : Cnt
  pend : List Ob
  /-- DMON8: 0 = the comparison of w with its x-mirror is not decided yet, 1 = it is (and handled) -/
  tau : Nat

@[inline] def St.hdE (s : St) : Nat := s.hp.headD ORG
@[inline] def St.tlE (s : St) : Nat := s.tp.headD ORG

/-- the placed letters read backwards from the head end, through the origin into the tail:
    w_{H-1}, ..., w_0, w_{n-1}, ..., w_{n-T} (they are consecutive letters of the cyclic word) -/
@[inline] def St.backL (s : St) : List Nat := s.hd ++ s.td.reverse
/-- the vertices read backwards from the head end: v_H, ..., v_0, v_{n-1}, ..., v_{n-T} -/
@[inline] def St.backV (s : St) : List Nat := s.hp ++ s.tp.reverse.drop 1
/-- the placed letters read forwards from the tail end, through the origin into the head:
    w_{n-T}, ..., w_{n-1}, w_0, ..., w_{H-1} -/
@[inline] def St.fwdL (s : St) : List Nat := s.td ++ s.hd.reverse
/-- the vertices read forwards from the tail end: v_{n-T}, ..., v_{n-1}, v_n = v_0, v_1, ..., v_H -/
@[inline] def St.fwdV (s : St) : List Nat := s.tp ++ s.hp.reverse.drop 1

/-! ## Obligations -/

/-- Curtain obligation with direction a over the vertices `vs` (the interior vertices of the window but
    the first): the sites are v - a.  `none` = some site is already a vertex (satisfied); `some []` = no
    site may ever become a vertex (the prefix is dead); `some l` = pending, l = the sites that may still
    become vertices. -/
def curtainOb (occ : Array Bool) (nx a : Nat) : List Nat → Option Ob
  | [] => some []
  | q :: qs =>
    let s := back q a
    if occ' occ nx s then none
    else match curtainOb occ nx a qs with
      | none => none
      | some l => some (if allowed s then s :: l else l)

/-- the first letter of the list on axis A, with its position in the list -/
def firstOnAxis (A : Nat) : List Nat → Nat → Option (Nat × Nat)
  | [], _ => none
  | d :: ds, m => if axis d == A then some (m, d) else firstOnAxis A ds (m + 1)

/-- add the curtain obligation of a window: the letter `d` and the earlier (head) or later (tail) letter on
    the same axis found by `firstOnAxis`; `vs` = the positions list starting at the vertex next to the new
    letter (head: v_H, v_{H-1}, ...; tail: v_{n-T}, v_{n-T+1}, ...) -/
def addCurtain (occ : Array Bool) (nx d : Nat) (tail : Bool) (letters vs : List Nat) (pend : List Ob) :
    Option (List Ob) :=
  match firstOnAxis (axis d) letters 0 with
  | some (m, a) =>
    if a == rv d then
      -- the direction of the curtain is the first letter of the window: the found letter for the head,
      -- the new letter for the tail
      match curtainOb occ nx (if tail then d else a) ((vs.drop 1).take (m - 1)) with
      | none => some pend
      | some [] => none
      | some l => some (l :: pend)
    else some pend
  | none => some pend

/-- the corner site at a vertex v with letters p (into v) and d (out of v); `vprev` = v - p,
    `vnext` = v + d -/
def cornerSite (p d vprev vnext : Nat) : Option Nat :=
  if p == 4 && d < 4 then some (mv vprev d)
  else if d == 5 && p < 4 then some (back vnext p)
  else if p == 2 && d < 2 then some (mv vprev d)
  else if d == 3 && p < 2 then some (back vnext p)
  else none

def addCorner (occ : Array Bool) (nx : Nat) (cs : Option Nat) (pend : List Ob) : Option (List Ob) :=
  match cs with
  | none => some pend
  | some s => if occ' occ nx s then some pend else if allowed s then some ([s] :: pend) else none

/-- number of neighbours of s that are free and allowed, or one of the two ends a, b -/
@[inline] def usable (occ : Array Bool) (nx a b w : Nat) : Nat :=
  if w == a || w == b || (!occ' occ nx w && allowed w) then 1 else 0

def avail (occ : Array Bool) (nx a b s : Nat) : Nat :=
  usable occ nx a b (mv s 0) + usable occ nx a b (mv s 1) + usable occ nx a b (mv s 2) +
  usable occ nx a b (mv s 3) + usable occ nx a b (mv s 4) + usable occ nx a b (mv s 5)

/-- an obligation can still be met by the walk of R letters from a to b: one of its sites is within reach
    and has two usable neighbours -/
def fine (occ : Array Bool) (nx a b R : Nat) (ob : Ob) : Bool :=
  ob.any fun s => decide (mdist a s + mdist s b ≤ R) && decide (2 ≤ avail occ nx a b s)

/-- the walk from a to b through all single-site obligations must cover, on each axis, the span of those
    sites and of a and b; for one axis with end coordinates ca, cb and span [l, h] the cheapest way is
    a -> l -> h -> b or a -> h -> l -> b -/
def spanNeed (a b : Nat) (pl : List Ob) : Nat :=
  let rec go (pl : List Ob) (lx hx ly hy lz hz : Int) : Nat :=
    match pl with
    | [] =>
      let f := fun (ca cb lo hi : Int) =>
        let l := min lo (min ca cb)
        let h := max hi (max ca cb)
        min ((ca - l) + (h - l) + (h - cb)) ((h - ca) + (h - l) + (cb - l))
      (f (cx a) (cx b) lx hx + f (cy a) (cy b) ly hy + f (cz a) (cz b) lz hz).toNat
    | [s] :: rest => go rest (min lx (cx s)) (max hx (cx s)) (min ly (cy s)) (max hy (cy s))
                          (min lz (cz s)) (max hz (cz s))
    | _ :: rest => go rest lx hx ly hy lz hz
  go pl (cx a) (cx a) (cy a) (cy a) (cz a) (cz a)

/-- the obligation tests after a step (new vertex nx, ends a = Hd and b = Tl after the step, R letters
    still missing) -/
def oblOk (occ : Array Bool) (nx a b R : Nat) (pend : List Ob) : Bool :=
  pend.all (fine occ nx a b R) && !(decide (2 ≤ pend.length) && decide (R < spanNeed a b pend))

/-! ## The axis-ordered travel bound (DMON5 with per-axis travel)

On one axis the gap walk goes from the coordinate ca of Hd to the coordinate cb of Tl.  It visits every
single-site obligation and one site of every other obligation, so on that axis it covers an interval
[l, h] that contains ca, cb, the single sites and one site of each other obligation.  A walk on a line
from ca to cb that covers [l, h] goes ca -> l -> h -> cb or ca -> h -> l -> cb, so it makes at least
`trav ca cb l h` steps on that axis.  The final count of letters on the axis is then at least the count
already placed plus this travel, and it is even (the polygon closes).  The three final counts are
sorted (DMON5: z <= y <= x) and add up to N. -/

/-- the least number of steps of a walk on a line from ca to cb that visits l and h (l <= ca, cb <= h) -/
@[inline] def trav (ca cb l h : Int) : Int := min ((ca - l) + (h - l) + (h - cb)) ((h - ca) + (h - l) + (cb - l))

/-- the range [lo, hi] extended by the single-site obligations of the list (coordinate `co`) -/
def sglRange (co : Nat → Int) : List Ob → Int → Int → Int × Int
  | [], lo, hi => (lo, hi)
  | ob :: rest, lo, hi =>
    match ob with
    | [s] => sglRange co rest (min lo (co s)) (max hi (co s))
    | _ => sglRange co rest lo hi

/-- the least travel over the choice of one site of an obligation, the range being [lo, hi] -/
def minTrav (co : Nat → Int) (ca cb lo hi : Int) : List Nat → Int
  | [] => 1000000
  | s :: rest => min (trav ca cb (min lo (co s)) (max hi (co s))) (minTrav co ca cb lo hi rest)

/-- the travel bound t of the singles range, raised to the bound of every multi-site obligation -/
def multiNeed (co : Nat → Int) (ca cb lo hi : Int) : List Ob → Int
  | [] => trav ca cb lo hi
  | ob :: rest =>
    if ob.length ≤ 1 then multiNeed co ca cb lo hi rest
    else max (minTrav co ca cb lo hi ob) (multiNeed co ca cb lo hi rest)

/-- the travel needed on the axis of coordinate `co` by a walk from a to b meeting the obligations -/
def axNeed (co : Nat → Int) (a b : Nat) (pl : List Ob) : Int :=
  let r := sglRange co pl (min (co a) (co b)) (max (co a) (co b))
  multiNeed co (co a) (co b) r.1 r.2 pl

/-- the least even number >= n (for n >= 0) -/
@[inline] def evenUp (n : Int) : Int := n + n % 2

/-- the axis-ordered travel test: c = the counts of the placed letters (after the step), a = Hd, b = Tl -/
def aotOk (N : Nat) (c : Cnt) (a b : Nat) (pl : List Ob) : Bool :=
  let L0 := evenUp ((c.x : Int) + axNeed cx a b pl)
  let L1 := evenUp ((c.y : Int) + axNeed cy a b pl)
  let L2 := evenUp ((c.z : Int) + axNeed cz a b pl)
  let y := max L1 L2
  let x := max L0 y
  decide (x + y + L2 ≤ (N : Int))

/-! ## DMON9: the plane-crossing debt (prime knots)

For one axis, list the coordinates of the placed vertices in order along the polygon (the chain v_{N-T},
..., v_N = v_0, ..., v_H, `St.fwdV`).  A mid-plane p + 1/2 with lo <= p < hi (lo, hi = the least and
greatest placed coordinate) is crossed by the closed polygon an even number of times, at least twice
(the polygon visits both sides), and at least 4 times when lo < p and p + 1 < hi, if the polygon is a
shortest polygon of a prime knot (DMON9, Lemma 3 of the paper).  The placed edges cross it `crossL`
times; the gap must cross it the rest, with the right parity.  Each letter of the gap on the axis
crosses exactly one mid-plane of the axis, so the sum over the mid-planes bounds the gap's letters on
the axis. -/

/-- the number of consecutive pairs of the list that cross the mid-plane p + 1/2 -/
def crossL : List Int → Int → Nat
  | a :: b :: rest, p => (if min a b = p ∧ a ≠ b then 1 else 0) + crossL (b :: rest) p
  | _, _ => 0

/-- least and greatest element of a list (0 for the empty list) -/
def lmin : List Int → Int
  | [] => 0
  | [a] => a
  | a :: l => min a (lmin l)
def lmax : List Int → Int
  | [] => 0
  | [a] => a
  | a :: l => max a (lmax l)

/-- crossings the gap still owes a mid-plane: the placed edges cross it pl times and it needs need -/
@[inline] def owe (pl need : Int) : Int := if need ≤ pl then pl % 2 else need - pl

/-- f 0 + ... + f (k - 1) -/
def sumI (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumI f k + f k

/-- the debt of one axis, from the placed coordinates in chain order -/
def planeDebtC (cs : List Int) : Int :=
  let lo := lmin cs
  let hi := lmax cs
  sumI (fun i => let p := lo + (i : Int)
    owe (crossL cs p) (if lo < p ∧ p + 1 < hi then 4 else 2)) (hi - lo).toNat

def planeDebt (co : Nat → Int) (vs : List Nat) : Int := planeDebtC (vs.map co)

/-- the travel test with the plane debts dx, dy, dz as further lower bounds of the gap's letters on
    each axis -/
def aotOkP (N : Nat) (c : Cnt) (a b : Nat) (pl : List Ob) (dx dy dz : Int) : Bool :=
  let L0 := evenUp ((c.x : Int) + max (axNeed cx a b pl) dx)
  let L1 := evenUp ((c.y : Int) + max (axNeed cy a b pl) dy)
  let L2 := evenUp ((c.z : Int) + max (axNeed cz a b pl) dz)
  let y := max L1 L2
  let x := max L0 y
  decide (x + y + L2 ≤ (N : Int))

/-- the travel test of a step: with the plane debts of the chain vs when `pln` -/
@[inline] def aotStep (pln : Bool) (N : Nat) (c : Cnt) (a b : Nat) (pl : List Ob) (vs : List Nat) : Bool :=
  if pln then aotOkP N c a b pl (planeDebt cx vs) (planeDebt cy vs) (planeDebt cz vs)
  else aotOk N c a b pl

/-! ## The per-plane travel test (U2 `-aotp`, lemma P1 of research/exact/dmon2/DMON2.md)

`aotOk` bounds the gap's letters on an axis by the travel (head end -> single sites -> tail end).  The
plane debt bounds them by the crossings that every mid-plane still owes.  Both are sums over the mid-planes
of the axis, so the larger of the two can be taken plane by plane.

Fix an axis and let [l, h] be the range of the head end, the tail end and the single sites (the gap walk
visits a vertex at level l and one at level h), and let [mn, mx] be the range of that and of the placed
chain `cs` (the polygon visits both levels).  For a mid-plane p + 1/2, mn <= p < mx:
* the polygon has vertices on both sides, so it crosses the plane at least `need` times (2; and 4 when
  `n4` and mn < p and p + 1 < mx, by Lemma 3 as `PlaneOK`) and an even number of times, so the gap owes
  `owe (crossL cs p) need` crossings;
* the gap walk goes from the head end c0 through l and h (in one of the two orders) to the tail end ct, and
  the three parts of this walk lie in different stretches of the gap, so the gap crosses the plane at least
  `routeCr p c0 x y ct` times, where (x, y) = (l, h) or (h, l): one for each of the three legs whose end
  levels lie on different sides of the plane.
The gap's crossings of the planes mn, ..., mx - 1 add up to at most its letters on the axis. -/

/-- 1 if the levels a and b lie on different sides of the mid-plane p + 1/2, else 0 -/
@[inline] def swc (p a b : Int) : Int := if decide (a ≤ p) == decide (b ≤ p) then 0 else 1

/-- the crossings of the mid-plane p + 1/2 forced by the route c0 -> x -> y -> ct -/
@[inline] def routeCr (p c0 x y ct : Int) : Int := swc p c0 x + swc p x y + swc p y ct

/-- the crossings the gap owes the mid-plane p + 1/2: the placed chain `cs` crosses it, and the polygon has
    levels mn and mx -/
@[inline] def owedP (n4 : Bool) (cs : List Int) (mn mx p : Int) : Int :=
  owe (crossL cs p) (if n4 && decide (mn < p) && decide (p + 1 < mx) then 4 else 2)

/-- the sum over the mid-planes mn, ..., mx - 1 of the larger of the debt and the route crossings for the
    route c0 -> x -> y -> ct -/
def routeTot (n4 : Bool) (cs : List Int) (mn mx c0 ct x y : Int) : Int :=
  sumI (fun i => let p := mn + (i : Int); max (owedP n4 cs mn mx p) (routeCr p c0 x y ct)) (mx - mn).toNat

/-- the two sums `routeTot ... l h` and `routeTot ... h l` over the planes mn, ..., mn + k - 1, in one pass
    (the debt of a plane is computed once; `routeSum_eq` in L42/SP/Aotp.lean) -/
def routeSum (n4 : Bool) (cs : List Int) (mn mx c0 ct l h : Int) : Nat → Int × Int
  | 0 => (0, 0)
  | k + 1 =>
    let r := routeSum n4 cs mn mx c0 ct l h k
    let p := mn + (k : Int)
    let ow := owedP n4 cs mn mx p
    (r.1 + max ow (routeCr p c0 l h ct), r.2 + max ow (routeCr p c0 h l ct))

/-- the least number of gap letters on an axis, by the per-plane bound (cs = the placed levels in chain
    order, c0 and ct = the levels of the head end and the tail end, [l, h] = the range of the gap):
    the smaller of the sums for the two orders in which the gap can visit the levels l and h -/
def routeNeedC (n4 : Bool) (cs : List Int) (c0 ct l h : Int) : Int :=
  let mn := min (lmin cs) l
  let mx := max (lmax cs) h
  let r := routeSum n4 cs mn mx c0 ct l h (mx - mn).toNat
  min r.1 r.2

/-- the per-plane bound on the axis of coordinate `co` -/
def routeNeed (n4 : Bool) (co : Nat → Int) (a b : Nat) (pl : List Ob) (vs : List Nat) : Int :=
  let r := sglRange co pl (min (co a) (co b)) (max (co a) (co b))
  routeNeedC n4 (vs.map co) (co a) (co b) r.1 r.2

/-- the travel test with the per-plane bound (`-aotp`) -/
def aotpOk (n4 : Bool) (N : Nat) (c : Cnt) (a b : Nat) (pl : List Ob) (vs : List Nat) : Bool :=
  let L0 := evenUp ((c.x : Int) + max (axNeed cx a b pl) (routeNeed n4 cx a b pl vs))
  let L1 := evenUp ((c.y : Int) + max (axNeed cy a b pl) (routeNeed n4 cy a b pl vs))
  let L2 := evenUp ((c.z : Int) + max (axNeed cz a b pl) (routeNeed n4 cz a b pl vs))
  let y := max L1 L2
  let x := max L0 y
  decide (x + y + L2 ≤ (N : Int))

/-- the travel test of a step: with the per-plane bound when `ap` (then `pln` says whether Lemma 3 is
    used), else as `aotStep` -/
@[inline] def aotStepP (ap pln : Bool) (N : Nat) (c : Cnt) (a b : Nat) (pl : List Ob) (vs : List Nat) : Bool :=
  if ap then aotpOk pln N c a b pl vs else aotStep pln N c a b pl vs

/-! ## DMON8: the mirror rule tau

The word w is compared with `tauWord w`, the canonical word of its x-mirror (Lean42.Spec.tauWord), at the
letters already placed: hw = w_0 ... w_{H-1}, tr = w_{N-1}, w_{N-2}, ..., w_{N-T}.  With k = the number of
leading e letters (known once the head has a letter other than e):
* k = 0: tauWord w = sigma w, so the first x-letter of w decides (w > tau w if it is w, the west letter);
* k >= 1: letter k + j of tauWord w is sigma (rev w_{N-1-j}), and letters 0..k-1 of both are e.
If the known letters show w > tauWord w, DMON8 says the bottom row of w is not the initial run of e
letters: some vertex lies on the ray y = z = 0, x > k.  If no placed vertex lies there, the ray becomes an
obligation of the gap.  The test never prunes by itself; the obligation tests do. -/

/-- letter i of the word, if it is placed -/
def letAt (N : Nat) (hw tr : List Nat) (i : Nat) : Option Nat :=
  if i < hw.length then hw[i]? else if N - tr.length ≤ i ∧ i < N then tr[N - 1 - i]? else none

/-- k = 0: the first x-letter from position i on decides (0 undecided, 1 w <= tau w, 2 w > tau w) -/
def cmp0 (N : Nat) (hw tr : List Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | f + 1, i => match letAt N hw tr i with
    | none => 0
    | some c => if c < 2 then (if c = 1 then 2 else 1) else cmp0 N hw tr f (i + 1)

/-- k >= 1: compare w_{k+j} with sigma (rev w_{N-1-j}) from j on -/
def cmpK (N k : Nat) (hw tr : List Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | f + 1, j => match letAt N hw tr (k + j), letAt N hw tr (N - 1 - j) with
    | some a, some b =>
      if a = Lean42.Spec.sgx (rv b) then cmpK N k hw tr f (j + 1)
      else if Lean42.Spec.sgx (rv b) < a then 2 else 1
    | _, _ => 0

/-- the comparison of w with tauWord w on the placed letters -/
def tauCmp (N : Nat) (hw tr : List Nat) : Nat :=
  if Lean42.Spec.leadE hw = hw.length then 0
  else if Lean42.Spec.leadE hw = 0 then cmp0 N hw tr N 0
  else cmpK N (Lean42.Spec.leadE hw) hw tr (N - Lean42.Spec.leadE hw) 0

/-- the cells of the ray y = z = 0, k < x <= maxCoord -/
def raySites (k : Nat) : Ob := ((List.range maxCoord%).filter fun x => k < x + 1).map fun x => ORG + x + 1

/-- DMON8 after a step that placed nx (`occ` without nx): the new tau state and the obligations -/
def tauStep (occ : Array Bool) (N : Nat) (s1 : St) (nx : Nat) (p : List Ob) : Nat × List Ob :=
  if s1.tau ≠ 0 then (s1.tau, p)
  else
    match tauCmp N s1.hd.reverse s1.td.reverse with
    | 0 => (0, p)
    | 2 =>
      let ray := raySites (Lean42.Spec.leadE s1.hd.reverse)
      if ray.any (fun c => occ' occ nx c) then (1, p) else (1, ray :: p)
    | _ => (1, p)

/-! ## Steps -/

structure Cfg where
  N : Nat
  split : Nat
  M : Nat
  r : Nat
  gwLo : Nat
  gwHi : Nat
  gwLim : Nat
  /-- use the plane-crossing test (DMON9, valid for prime knot types by Lemma 3 of the paper) -/
  plane : Bool := false
  /-- use the per-plane travel test (U2 `-aotp`); valid for every knot type when `plane` is off -/
  aotp : Bool := false
  /-- use the face test (DMON2 F1, `L42.Face.faceHyp_of`); valid for every knot type -/
  face : Bool := false

/-! ## The face test (U2 `-face`, lemma F1 of research/exact/dmon2/DMON2.md)

A shortest polygon has no run of vertices in its lowest level z = 0 whose arc is at least 4 longer than the
Manhattan distance of its end points (`L42.Face.faceHyp_of`).  The new vertex nx of a step is the end of such
a run if the vertices placed before it, scanned from the newest one, stay at level 0 and one of them is
at distance d from nx with 4 + d <= the number of steps between them.  `faceBad nx L k` scans the list L of
placed vertices (the newest first); k is the number of steps from nx to the first vertex of L. -/

/-- some vertex of the run at level 0 that starts L is so far from nx along the walk that the run is a face -/
def faceBad (nx : Nat) : List Nat → Nat → Bool
  | [], _ => false
  | q :: L, k => if cz q == 0 then (decide (4 + mdist nx q ≤ k) || faceBad nx L (k + 1)) else false

/-- the face test of a new vertex nx against the placed vertices L (newest first) -/
def faceFail (nx : Nat) (L : List Nat) : Bool := cz nx == 0 && faceBad nx L 1

/-- cheap filters of a head step with letter d (R = letters missing before the step, R >= 2) -/
@[inline] def headCheap (occ : Array Bool) (N : Nat) (s : St) (d R : Nat) : Bool :=
  let nx := mv s.hdE d
  let L := s.backL
  !(decide (d = rv (L.headD 7)) || decide (d = rv (L.getD 1 7))) &&
  !occAt occ nx && allowed nx && decide (mdist nx s.tlE ≤ R - 1) &&
  cntOk N (R - 1) (s.c.inc (axis d))

/-- cheap filters of a tail step with letter e (the new tail vertex is Tl - e) -/
@[inline] def tailCheap (occ : Array Bool) (N : Nat) (s : St) (e R : Nat) : Bool :=
  let nx := back s.tlE e
  let L := s.fwdL
  !(decide (e = rv (L.headD 7)) || decide (e = rv (L.getD 1 7))) &&
  !occAt occ nx && allowed nx && decide (mdist s.hdE nx ≤ R - 1) &&
  cntOk N (R - 1) (s.c.inc (axis e))

/-- a head step with letter d: `none` if a test fails, else the new state (new vertex = its hdE) -/
def headStep (occ : Array Bool) (N : Nat) (s : St) (d R : Nat) (pln : Bool := false) (ap : Bool := false) (fc : Bool := false) : Option St :=
  if !headCheap occ N s d R then none
  else if fc && faceFail (mv s.hdE d) s.hp then none
  else
    let nx := mv s.hdE d
    -- DMON4 when this is w_0 and the tail has w_{n-1}
    if s.H == 0 && s.T ≥ 1 && !decide (d < rv (s.td.getLast?.getD 0)) then none
    else
      let pend0 := s.pend.filter fun ob => !(ob.contains nx)
      match addCurtain occ nx d false s.backL s.backV pend0 with
      | none => none
      | some p1 =>
        let cs := if s.H ≥ 1 then cornerSite (s.hd.headD 0) d (s.hp.getD 1 0) nx else none
        match addCorner occ nx cs p1 with
        | none => none
        | some p2 =>
          let s1 : St := { s with H := s.H + 1, hp := nx :: s.hp, hd := d :: s.hd, c := s.c.inc (axis d) }
          let tq := tauStep occ N s1 nx p2
          if oblOk occ nx nx s.tlE (R - 1) tq.2 && aotStepP ap pln N (s.c.inc (axis d)) nx s.tlE tq.2 s1.fwdV then
            some { s1 with pend := tq.2, tau := tq.1 }
          else none

/-- a tail step with letter e = w_{n-T-1}: the new tail vertex is v_{n-T-1} = Tl - e -/
def tailStep (occ : Array Bool) (N : Nat) (s : St) (e R : Nat) (pln : Bool := false) (ap : Bool := false) (fc : Bool := false) : Option St :=
  if !tailCheap occ N s e R then none
  else if fc && faceFail (back s.tlE e) s.tp then none
  else
    let nx := back s.tlE e
    -- DMON4 when this is w_{n-1} and the head has w_0
    if s.T == 0 && s.H ≥ 1 && !decide (s.hd.getLast?.getD 0 < rv e) then none
    else
      let pend0 := s.pend.filter fun ob => !(ob.contains nx)
      match addCurtain occ nx e true s.fwdL s.fwdV pend0 with
      | none => none
      | some p1 =>
        -- corner at the old tail end v_{n-T} (index >= 1) with letters e (into it) and w_{n-T} (out of it)
        let cs := if s.T ≥ 1 then cornerSite e (s.td.headD 0) nx (s.tp.getD 1 0) else none
        match addCorner occ nx cs p1 with
        | none => none
        | some p2 =>
          let s1 : St := { s with T := s.T + 1, tp := nx :: s.tp, td := e :: s.td, c := s.c.inc (axis e) }
          let tq := tauStep occ N s1 nx p2
          if oblOk occ nx s.hdE nx (R - 1) tq.2 && aotStepP ap pln N (s.c.inc (axis e)) s.hdE nx tq.2 s1.fwdV then
            some { s1 with pend := tq.2, tau := tq.1 }
          else none

/-! ## The GW3 walk bound -/

/-- 2^i for the small i used as obligation bits (a table: `1 <<< i` on `Nat` goes through the
    big-number code) -/
@[inline] def bit (i : Nat) : Nat :=
  match i with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128 | n => 1 <<< n

/-- coordinates shifted to natural numbers (x + 32, y + 32, z + 3) -/
@[inline] def px (p : Nat) : Nat := p % 64
@[inline] def py (p : Nat) : Nat := (p / 64) % 64
@[inline] def pz (p : Nat) : Nat := p / 4096

/-- a site of a chosen obligation: the packed cell, its coordinates, and a lower bound on the letters
    from it to the end -/
structure Site where
  c : Nat
  x : UInt32
  y : UInt32
  z : UInt32
  toEnd : UInt32

/-- a cell as three unboxed coordinates (a structure with scalar fields: reading them needs no
    reference counting, unlike a nested pair of boxed `UInt32`) -/
structure C3 where
  x : UInt32
  y : UInt32
  z : UInt32

/-- a chosen obligation: its bit, its index and its sites -/
structure Obl where
  bit : Nat
  idx : Nat
  sites : Array Site

/-- data of one walk search: end b, budget R, junction letters t0, t1 after b, the chosen obligations,
    the entry cells (cells from which a last letter may enter b), the cells two letters before b, and the
    Held-Karp table -/
structure GW where
  b : Nat
  R : Nat
  full : Nat
  t0 : Nat
  t1 : Nat
  obs : Array Obl
  ent : Array C3
  e2 : Array C3
  /-- hk[mask * 8 + o] (o in mask): a lower bound on the letters from a site of obligation o, with the
      obligations of mask met, to b through one site of every other obligation -/
  hk : Array Nat

@[inline] def ad (a b : UInt32) : UInt32 := if a ≤ b then b - a else a - b
@[inline] def d3 (x y z x' y' z' : UInt32) : UInt32 := ad x x' + ad y y' + ad z z'

@[inline] def ux (p : Nat) : UInt32 := (p % 64).toUInt32
@[inline] def uy (p : Nat) : UInt32 := ((p / 64) % 64).toUInt32
@[inline] def uz (p : Nat) : UInt32 := (p / 4096).toUInt32

/-- lower bound on the letters a walk from (x, y, z) needs to reach b: one letter if (x, y, z) is an
    entry cell; otherwise the walk passes a cell two letters before b, so it needs the distance to such a
    cell plus two -/
@[inline] def endD (ent e2 : Array C3) (x y z : UInt32) : UInt32 :=
  if ent.any (fun (e : C3) => d3 x y z e.x e.y e.z == 0) then 1
  else e2.foldl (fun m (e : C3) => min m (d3 x y z e.x e.y e.z + 2)) 1000

@[inline] def GW.toEnd (g : GW) (x y z : UInt32) : UInt32 := endD g.ent g.e2 x y z

/-- the obligations met by stepping onto r, added to mask -/
@[inline] def GW.hits (g : GW) (r mask : Nat) : Nat :=
  g.obs.foldl (fun m (o : Obl) =>
    if mask &&& o.bit != 0 then m else if o.sites.any (fun st => st.c == r) then m ||| o.bit else m) mask

/-- lower bound on the letters still needed from q with obligations `mask` met (0 if all are met): the
    walk goes to a site of some obligation o not yet met, then on as bounded by hk -/
def GW.hObl (g : GW) (q mask : Nat) : Nat :=
  if mask == g.full then 0
  else
    let x := ux q
    let y := uy q
    let z := uz q
    g.obs.foldl (fun acc (o : Obl) =>
      if mask &&& o.bit != 0 then acc
      else
        let dq := o.sites.foldl (fun m (st : Site) => min m (d3 x y z st.x st.y st.z)) 1000
        min acc (dq.toNat + g.hk.getD ((mask ||| o.bit) * 8 + o.idx) 1000)) 1000

/-- the pruning test: k letters used and at q with `mask` met, the walk needs more than R letters by the
    obligation bound or by the end distance (the end distance is computed only when needed) -/
@[inline] def GW.prune (g : GW) (k q mask : Nat) : Bool :=
  decide (k + g.hObl q mask > g.R) || decide (k + (g.toEnd (ux q) (uy q) (uz q)).toNat > g.R)

/-- Depth-first search for the walk.  State: cell q, obligations met `mask`, last two letters l1, l2
    (7 = none), letters used k.  `memo` maps a state key to the least k at which the state was found dead;
    `cnt` counts visited states.  Returns (found, memo, cnt); found = true also when the state budget is
    exhausted (then nothing is claimed). -/
def gwDfs (occ : Array Bool) (g : GW) (lim : Nat) :
    (fuel : Nat) → (q mask l1 l2 k : Nat) → (memo : Std.HashMap Nat Nat) → (cnt : Nat) →
    Bool × Std.HashMap Nat Nat × Nat
  | 0, _, _, _, _, _, memo, cnt => (false, memo, cnt)
  | fuel + 1, q, mask, l1, l2, k, memo, cnt =>
    if cnt > lim then (true, memo, cnt)
    else
      let res := [0, 1, 2, 3, 4, 5].foldl (fun (acc : Bool × Std.HashMap Nat Nat × Nat) (dd : Nat) =>
        if acc.1 then acc
        else if dd == rv l1 || dd == rv l2 then acc
        else
          let r := mv q dd
          if r == g.b then
            if mask == g.full && !(dd == rv g.t0 || l1 == rv g.t0 || dd == rv g.t1) then (true, acc.2.1, acc.2.2)
            else acc
          else if occAt occ r || !allowed r then acc
          else
            let m2 := g.hits r mask
            if g.prune (k + 1) r m2 then acc
            else
              let key := ((r * 64 + m2) * 8 + dd) * 8 + l1
              match acc.2.1.get? key with
              | some k0 => if k0 ≤ k + 1 then acc else gwDfs occ g lim fuel r m2 dd l1 (k + 1) acc.2.1 (acc.2.2 + 1)
              | none => gwDfs occ g lim fuel r m2 dd l1 (k + 1) acc.2.1 (acc.2.2 + 1)) (false, memo, cnt)
      if res.1 then res
      else
        let key := ((q * 64 + mask) * 8 + l1) * 8 + l2
        (false, res.2.1.insert key k, res.2.2)

/-- a cell that the walk may step on before its end b: free, allowed and not b -/
@[inline] def freeC (occ : Array Bool) (b c : Nat) : Bool := c != b && !occAt occ c && allowed c

/-- bit k set: the neighbour of c in direction k is a cell the walk may step on -/
@[inline] def fmask (occ : Array Bool) (b c : Nat) : Nat :=
  (if freeC occ b (mv c 0) then 1 else 0) ||| (if freeC occ b (mv c 1) then 2 else 0) |||
  (if freeC occ b (mv c 2) then 4 else 0) ||| (if freeC occ b (mv c 3) then 8 else 0) |||
  (if freeC occ b (mv c 4) then 16 else 0) ||| (if freeC occ b (mv c 5) then 32 else 0)

/-- bit k set: a step from u in direction k brings it nearer to v -/
@[inline] def tw (u v : Nat) : Nat :=
  (if u % 64 < v % 64 then 1 else 0) ||| (if v % 64 < u % 64 then 2 else 0) |||
  (if u / 64 % 64 < v / 64 % 64 then 4 else 0) ||| (if v / 64 % 64 < u / 64 % 64 then 8 else 0) |||
  (if u / 4096 < v / 4096 then 16 else 0) ||| (if v / 4096 < u / 4096 then 32 else 0)

/-- lower bound on the letters of a walk from u to v (fu, fv = their free-neighbour masks): the distance,
    plus two unless both the first step from u and the last step into v can go straight toward the other
    end (a walk of exactly the distance steps toward v at every letter; any other walk is longer by an
    even number) -/
@[inline] def legD (u fu v fv : Nat) : Nat :=
  if u == v then 0
  else mdist u v + (if fu &&& tw u v != 0 && fv &&& tw v u != 0 then 0 else 2)

/-- add c to a list of cells, unless it is there -/
@[inline] def addU (l : List Nat) (c : Nat) : List Nat := if l.contains c then l else c :: l

/-- the GW3 test at a state (true = some walk may exist), and the number of states visited -/
def gwOk (occ : Array Bool) (s : St) (R lim : Nat) : Bool × Nat :=
  let a := s.hdE
  let b := s.tlE
  let t0 := s.fwdL.headD 7
  let t1 := s.fwdL.getD 1 7
  let srcB := fun (c : Nat) => c == a || (!occAt occ c && allowed c)
  -- entry letters: k with c = b - k a cell the walk may stand on, k legal before t0, t1
  let entK := [0, 1, 2, 3, 4, 5].filter fun k => !(k == rv t0 || k == rv t1) && srcB (back b k)
  let ent := entK.map fun k => let c := back b k; (⟨ux c, uy c, uz c⟩ : C3)
  -- the cells c2 = b - k - k2 two letters before b (k2 then k: no U-turn, k2 legal before t0)
  let e2 := (entK.flatMap fun k => ([0, 1, 2, 3, 4, 5].filter fun k2 =>
      !(k2 == rv k || k2 == rv t0) && srcB (back (back b k) k2)).map fun k2 => back (back b k) k2).foldl addU []
  let entA := ent.toArray
  let e2A := (e2.map fun c => (⟨ux c, uy c, uz c⟩ : C3)).toArray
  let toEndOf := fun (c : Nat) => endD entA e2A (ux c) (uy c) (uz c)
  -- the sites a walk of at most R letters can use as interior vertices
  let good := fun (c : Nat) => decide (mdist a c + (toEndOf c).toNat ≤ R) && decide (2 ≤ avail occ a a b c)
  let cand := s.pend.map fun ob => ob.filter good
  if ent.isEmpty || cand.any List.isEmpty then (false, 0)
  else
    -- drop obligations whose site set contains that of another one; keep the 6 smallest
    let sorted := cand.mergeSort (fun o1 o2 => decide (o1.length ≤ o2.length))
    let kept := sorted.foldl (fun (ks : List (List Nat)) o =>
      if ks.any (fun k => k.all (fun c => o.contains c)) then ks else ks ++ [o]) []
    let chosen := kept.take 6
    let K := chosen.length
    let full := bit K - 1
    let oa : Array Obl := (((List.range K).zip chosen).map fun (i, o) =>
      ({ bit := bit i, idx := i,
         sites := (o.map fun c => ({ c := c, x := ux c, y := uy c, z := uz c, toEnd := toEndOf c } : Site)).toArray } : Obl)).toArray
    -- per obligation: its sites with their free-neighbour masks
    let sF : Array (Array (Nat × Nat)) := (chosen.map fun o => (o.map fun c => (c, fmask occ b c)).toArray).toArray
    -- distances between the site sets, and from each set to the end
    let dO := fun (i j : Nat) => (sF.getD i #[]).foldl (fun m (u : Nat × Nat) => ((sF.getD j #[]).foldl
        (fun m (v : Nat × Nat) => min m (legD u.1 u.2 v.1 v.2)) m)) 1000
    let eO := fun (i : Nat) => (((oa.getD i ⟨0, 0, #[]⟩).sites).foldl (fun m (u : Site) => min m u.toEnd) 1000).toNat
    let Da := ((List.range (K * 8)).map fun ij => dO (ij / 8) (ij % 8)).toArray
    -- hk over the masks in decreasing order
    let hk := (List.range (full + 1)).reverse.foldl (fun (t : Array Nat) mask =>
      (List.range K).foldl (fun (t : Array Nat) i =>
        if mask &&& bit i == 0 then t
        else
          let v := if mask == full then eO i
            else (List.range K).foldl (fun m j =>
              if mask &&& bit j != 0 then m
              else min m (Da.getD (i * 8 + j) 1000 + t.getD ((mask ||| bit j) * 8 + j) 1000)) 1000
          t.set! (mask * 8 + i) v) t) (Array.replicate ((full + 1) * 8) 1000)
    let g : GW := { b := b, R := R, full := full, t0 := t0, t1 := t1, obs := oa, ent := entA, e2 := e2A, hk := hk }
    if g.prune 0 a 0 then (false, 0)
    else let r := gwDfs occ g lim R a 0 (s.backL.headD 7) (s.backL.getD 1 7) 0 {} 0; (r.1, r.2.2)

/-! ## The finished word -/

/-- the least u >= t with p u, searching at most `fuel` values; t + fuel if there is none -/
def firstFrom (p : Nat → Bool) (t : Nat) : (fuel : Nat) → Nat
  | 0 => t
  | f + 1 => if p t then t else firstFrom p (t + 1) f

/-- whole-word check of `Survive` but the polygon condition (which holds by construction): `wl` = the
    word, `pos` = packed v_0, ..., v_{n-1}; membership in the vertex set is read from the occupancy array
    (at a leaf it holds exactly the n vertices) -/
def leafOk (occ : Array Bool) (wl : List Nat) (pos : Array Nat) : Bool :=
  let n := wl.length
  let dir := fun (i : Nat) => wl.getD (i % n) 0
  let vtx := fun (i : Nat) => pos.getD (i % n) 0
  let mem := fun (p : Nat) => occAt occ p
  -- DMON4
  decide (dir 0 < rv (dir (n - 1))) &&
  -- DMON5
  decide (countAxis 2 wl ≤ countAxis 1 wl) && decide (countAxis 1 wl ≤ countAxis 0 wl) &&
  -- DMON3 (all vertices but v_0 in the allowed region)
  (List.range (n - 1)).all (fun i => allowed (vtx (i + 1))) &&
  -- DMON6 (cyclic curtains): letter i = a, the next letter on its axis is letter i + t
  (List.range n).all (fun i =>
    let a := dir i
    let t := firstFrom (fun t => axis (dir (i + t)) == axis a) 1 (n - 1)
    let k := t - 1
    if dir (i + t) == rv a && 1 ≤ k && k + 2 ≤ n then
      (List.range (k - 1)).any (fun j => mem (back (vtx (i + j + 2)) a))
    else true) &&
  -- DMON7 (corners at v_1, ..., v_{n-1})
  (List.range (n - 1)).all (fun i0 =>
    let i := i0 + 1
    let p := dir (i - 1)
    let d := dir i
    !(p == 4 && d < 4 && !mem (mv (vtx (i - 1)) d)) &&
    !(d == 5 && p < 4 && !mem (back (vtx (i + 1)) p)) &&
    !(p == 2 && d < 2 && !mem (mv (vtx (i - 1)) d)) &&
    !(d == 3 && p < 2 && !mem (back (vtx (i + 1)) p)))

/-! ## The search -/

structure Acc where
  nodes : Nat
  out : List (List Nat)
  gwCalls : Nat := 0
  gwDead : Nat := 0
  gwStates : Nat := 0

/-- the key of a node, used to split the search into parts -/
def key (s : St) : Nat := (s.hd ++ 6 :: s.td).foldr (fun d acc => acc * 7 + d) 0

/-- close the walk: the last letter goes from Hd to Tl -/
def closeLeaf (occ : Array Bool) (s : St) (acc : Acc) : Acc :=
  let a := s.hdE
  let b := s.tlE
  match [0, 1, 2, 3, 4, 5].find? (fun c => mv a c == b) with
  | none => acc
  | some c =>
    let acc := { acc with nodes := acc.nodes + 1 }
    let w := s.hd.reverse ++ c :: s.td
    let pos := ((s.hp.reverse ++ (s.tp.dropLast)).toArray)
    if leafOk occ w pos then { acc with out := w :: acc.out } else acc

/-- the side to extend: 0 = head, 1 = tail, 2 = dead (some end has no letter passing the cheap filters) -/
def chooseSide (occ : Array Bool) (N : Nat) (s : St) (R : Nat) : Nat :=
  let t := s.H + s.T
  if t < 4 then t % 2
  else
    let c0 := [0, 1, 2, 3, 4, 5].countP fun d => headCheap occ N s d R
    let c1 := [0, 1, 2, 3, 4, 5].countP fun d => tailCheap occ N s d R
    if c0 == 0 || c1 == 0 then 2 else if c1 < c0 then 1 else 0

/-- Depth-first search below a node with `fuel` = R letters missing.  Returns the occupancy array
    (restored to its input value) and the accumulator. -/
def dfs (cfg : Cfg) : (fuel : Nat) → (occ : Array Bool) → (s : St) → (acc : Acc) → Array Bool × Acc
  | 0, occ, _, acc => (occ, acc)
  | fuel + 1, occ, s, acc =>
    if fuel == 0 then (occ, closeLeaf occ s acc)
    else
      let R := fuel + 1
      let side := chooseSide occ cfg.N s R
      if side == 2 then (occ, acc)
      else
        [0, 1, 2, 3, 4, 5].foldl (fun (sa : Array Bool × Acc) (d : Nat) =>
          let occ := sa.1
          let acc := sa.2
          match (if side == 0 then headStep occ cfg.N s d R cfg.plane cfg.aotp cfg.face else tailStep occ cfg.N s d R cfg.plane cfg.aotp cfg.face) with
          | none => (occ, acc)
          | some s' =>
            let nx := if side == 0 then s'.hdE else s'.tlE
            let acc := { acc with nodes := acc.nodes + 1 }
            if s'.H + s'.T == cfg.split && key s' % cfg.M != cfg.r then (occ, acc)
            else
              let occ1 := occ.set! nx true
              let res :=
                if cfg.gwLo ≤ fuel && fuel ≤ cfg.gwHi then
                  let g := gwOk occ1 s' fuel cfg.gwLim
                  let acc := { acc with gwCalls := acc.gwCalls + 1, gwStates := acc.gwStates + g.2,
                                        gwDead := acc.gwDead + (if g.1 then 0 else 1) }
                  if !g.1 then (occ1, acc) else dfs cfg fuel occ1 s' acc
                else dfs cfg fuel occ1 s' acc
              (res.1.set! nx false, res.2)) (occ, acc)

/-- the whole search for length N, part r of M (split at H + T = split) -/
def searchPart (cfg : Cfg) : Acc :=
  let occ0 := (Array.replicate NS false).set! ORG true
  let s0 : St := ⟨0, 0, [ORG], [], [ORG], [], ⟨0, 0, 0⟩, [], 0⟩
  (dfs cfg cfg.N occ0 s0 { nodes := 0, out := [] }).2

end L42
