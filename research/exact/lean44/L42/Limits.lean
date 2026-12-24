/-!
# The length limit of the proofs

`L42.maxN` is the longest search length (number of letters of a word, even) that the theorems cover.  It is the one
place where that number is written.  Every bound in the proofs that moves with it is written with one of the term
macros `maxN%`, `maxL%`, `maxCoord%`, `maxZ%` below.  A macro writes the value of its definition into the term as a
numeral, so `omega`, `decide` and the theorem statements see a plain number.

Raising `maxN` is not a matter of this number only: see `research/exact/u2rs/SCALING.md`.  `U2rs/Proofs/Limits.lean`
checks `maxN` against the sizes of the Rust tables and fails first when one of them is too small.
-/

namespace L42

/-- longest search length `N`: the theorems cover words of at most `maxN` letters -/
def maxN : Nat := 52

/-- longest target length: finished searches at every even length below `L` bound a knot by `L`, so `L <= maxN + 2` -/
def maxL : Nat := maxN + 2

/-- bound on `|x|`, `|y|`, `z` of a vertex of a representative word (`L42.SP.vtx_VB`; the sum of the three is at most
`maxN / 2`): a closed self-avoiding walk of `maxN` steps cannot reach distance `maxN / 2` along one axis -/
def maxCoord : Nat := maxN / 2 - 1

/-- height of a representative word: its axis counts are ordered `z <= y <= x` (`L42.SP.vtx_z8`) -/
def maxZ : Nat := maxN / 6

/-! ## Limits of the Rust kernel that bound `maxN` -/

/-- `cfg.rs`: `pub const MAXN: usize = 56`, the size of the arrays indexed by a letter or a vertex number -/
def rustMaxN : Nat := 56

/-- `search.rs`, `Search::new`: `x.abs() <= 27 && y.abs() <= 27`, the cells a vertex may occupy.  The tau ray sites
(`while x <= 27`) use the same number. -/
def boxXY : Nat := 27

/-- `search.rs`, `Search::new`: `z <= 24` -/
def boxZ : Nat := 24

/-- the largest `walk_hi` the walk proof allows: `gw3.rs` packs the three step counts of a walk in a `u32`, 5 bits
each (`a + (1u32 << (5 * (k >> 1)))`, `wc_pass`, `cle`), so a count is at most 31 -/
def maxWalkHi : Nat := 32

/-- `search.rs`: obligation masks `ob.cm[a] |= 1u64 << (c + 32)` and the tables `crs`, `badl` are indexed by
`coordinate + 32`, so a coordinate must lie in `[-32, 31]` -/
def coordOffset : Nat := 32

end L42

/-- the value of `L42.maxN`, as a numeral -/
macro "maxN%" : term => return Lean.quote L42.maxN
/-- the value of `L42.maxL`, as a numeral -/
macro "maxL%" : term => return Lean.quote L42.maxL
/-- the value of `L42.maxCoord`, as a numeral -/
macro "maxCoord%" : term => return Lean.quote L42.maxCoord
/-- the value of `L42.maxZ`, as a numeral -/
macro "maxZ%" : term => return Lean.quote L42.maxZ
/-- the value of `L42.boxXY`, as a numeral -/
macro "boxXY%" : term => return Lean.quote L42.boxXY
/-- the value of `L42.boxZ`, as a numeral -/
macro "boxZ%" : term => return Lean.quote L42.boxZ
/-- the value of `L42.maxWalkHi`, as a numeral -/
macro "maxWalkHi%" : term => return Lean.quote L42.maxWalkHi
