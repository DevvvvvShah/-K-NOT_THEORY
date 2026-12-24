import U2rs.Proofs.Basic
import L42.Limits

/-! # `maxN` against the tables of the Rust kernel

The constants of `L42/Limits.lean` that mirror a Rust declaration are tied here to the translated code where the code
is translated, and `maxN` is checked against each of them.  After raising `maxN`, a failure here names the table that
is too small.  `research/exact/u2rs/SCALING.md` says what to change for each. -/

open Aeneas Aeneas.Std Result

namespace U2rs.Limits
open L42

/-- `L42.rustMaxN` is `cfg.rs`'s `MAXN` -/
example : u2rs.cfg.MAXN.val = rustMaxN := by simp [u2rs.cfg.MAXN, rustMaxN]

/-- only even lengths are searched -/
example : maxN % 2 = 0 := by decide
/-- the arrays indexed by a letter or vertex number have `MAXN` entries -/
example : maxN ≤ rustMaxN := by decide
/-- a vertex coordinate (at most `maxCoord`) lies in the cell box -/
example : maxCoord ≤ boxXY ∧ maxZ ≤ boxZ := by decide
/-- a coordinate fits the `+ 32` index of the masks and tables -/
example : maxCoord < coordOffset := by decide
/-- `--preset rcFast` sets `walk_hi = min (n / 2 + 6) maxWalkHi` (`main.rs`), and `main.rs` rejects a larger one -/
example : min (maxN / 2 + 6) maxWalkHi = maxWalkHi := by decide

end U2rs.Limits
