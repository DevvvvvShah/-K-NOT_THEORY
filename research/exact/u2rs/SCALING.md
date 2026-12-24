# Raising the length limit

The theorems cover search lengths `N <= 56` (target lengths `L <= 58`).  56 needed one more change, the maths box
(`InB`, `z <= 28`), and is the last length the arrays (`MAXN = 56`) hold.  Previously:  Raised from 52 by setting `maxN`, capping
`rcFast`'s `walk_hi` at 32 in `main.rs`, and two proof fixes; the rows below were written at 52.  `N` is even.

## The one place
`research/exact/lean44/L42/Limits.lean`, `def maxN : Nat := 52`.  Proofs write `maxN%`, `maxL%` (`maxN + 2`),
`maxCoord%` (`maxN/2 - 1`) and `maxZ%` (`maxN/6`): macros that expand to the numeral, so statements and `omega` see
a plain number.  `lean/U2rs/Proofs/Limits.lean` checks `maxN` against the limits below and fails first.

Changing that number is enough only for the parts noted as such.  What else holds `N` down:

| Limit (where) | Largest N | To raise it |
|---|---|---|
| `main.rs`: `c.n > 52` is rejected | 52 | Rust: the constant.  `main.rs` is not translated: no Lean change. |
| Walk counters (`gw3.rs`: three 5-bit counts in a `u32`), Lean `walk_hi <= maxWalkHi = 32` | 52 **with `rcFast`'s `walk_hi = N/2 + 6`**; any N if `-walk` is at most 32 | No change needed if runs pass `-walk 32` or less (`walk_hi` is free in `Opts`; it changes speed only).  Otherwise, Rust: 6-bit fields in `cle`, `wc_pass`, the two `a + (1u32 << (5 * (k >> 1)))` (`w3_dfsc`, `wgwalk`).  Lean: `Funs` regenerated; `DfsState.packA`, `< 32` in `WalkDfs/Common`, `Sound`, `Memo`; `maxWalkHi`. |
| `InB` margin in the maths (`L42/SP/Basic.lean`: `x, y` in `[-30, 30]`, `z` in `[-2, 27]`) | 54 | Lean only.  `VB` bounds `z` by `maxCoord`; at 56 `VB.inB_add` fails (`z + 1 <= 28`).  Bound `z` by `maxZ` in `VB`, or widen `InB` (`Basic.lean`). |
| Arrays of `cfg.rs` `MAXN = 56`: `Ob.site`, `dirs`, `code`, `pos`, `axis_positions`, reducer `cur`, `PW = 4*MAXN`, `pb`/`lb` (`2*MAXN+10`, `OFS = MAXN+4`), `XN = MAXN+2` | 56 | Rust: `MAXN`, then `aeneas.sh`.  Lean: the array sizes are written out (`56#usize`, `58#usize`, `224`, `60`, `56`) in about 70 proof files; `vtx_bound <= 28` in `Red/Reducer.lean`. |
| Cell box (`search.rs`: `abs(x), abs(y) <= 27`, `z <= 24`; tau ray `x <= 27`) | 56 for `x, y` (`N/2 - 1`); 149 for `z` (`N/6`) | Rust: the box and the two `x <= 27`.  Lean: `boxXY`, `boxZ` (used by `allowedB`, `allowedR`); `27`/`24` written out in `Refine/StartNode`, `Tau/Upd`, `Tau/Node`, `Plane/Step`, `Refine/Top`, `SP/Basic`. |
| Coordinate offset 32 (`ob.cm[a] |= 1u64 << (c + 32)`, `crs`, `badl`; grid `64 x 64 x 32`) | 64 (`N/2 - 1 <= 31`) | Rust: wider masks and grid (`NS`, `ORG`, `DELTA`, packing of a cell).  Lean: the packing (`L42.pk`, `cx`, `cy`, `cz`, `mv`) and every `-32 <= _ <= 31`.  A redesign. |

`driver.rs` `MAX_SPLIT = 21` (prefixes packed at 3 bits per letter in a `u64`) limits the split depth, not `N`.

## What was tried
Building the Mathlib-free proofs (`L42.SP.Main`, `L42.SP.GW.Gap`, `L42.Final`) with `maxN` changed:
- 54: builds.
- 56: fails in `L42/SP/Walk.lean` at `VB.inB_add` / `VB.inB_sub` (the `InB` margin).

The `u2rs` proofs, the bridge and `L42.MathPath` have **not** been built at any other value.  Expect at least the
`maxWalkHi` check in `U2rs/Proofs/Limits.lean` (a statement about `rcFast`'s default, which can then be removed or
changed with the walk).  The rows for arrays, box and offset are read from the code, not tried.

## Order of work for N = 54
1. `main.rs`: allow 54.  Pass `-walk 32` or less (or widen the counters).
2. `maxN := 54`; adjust the `walk_hi` check in `U2rs/Proofs/Limits.lean`.
3. `lf.py sweep`, repair what fails.
4. The volunteer system and `check42` were not examined for limits on `N`.
