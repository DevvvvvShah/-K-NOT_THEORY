import U2rs.Proofs.WalkGap.Part1
import U2rs.Proofs.WalkGap.Part2
import U2rs.Proofs.WalkGap.Part3

/-! # (D1) The gap walk of a surviving word `w` and its admissibility for Rust's `gwalk3`

At a node `(st, occ)` of a `Survive` word `w` (`w.length ≤ L42.maxN`, `Good w occ st`, `Rel s occ st w.length`),
let `r1 = w.length - st.H - st.T` be the number of unplaced letters. The *gap walk* consists of:
* vertices `gapV w st j = Pv w (st.H + j)` for `j = 0, ..., r1` (`q_0 = st.hdE`, `q_{r1} = st.tlE`),
* letters  `gapK w st j = dir w (st.H + j)` for `j = 0, ..., r1 - 1`.

This file establishes all gap-walk properties needed by D3 (`WalkTables.lean`) and D4 (`WalkDfs.lean`):
1. Every vertex lies in `Box` (including `q_{r1}` when `st.T = 0`), consecutive vertices are at
   Manhattan distance 1 (`gapV_adj`), interior vertices (`1 ≤ j < r1`) are distinct from `hd` and `tl`,
   free in L42 (`freeC`) and unblocked in Rust (`cinf & 0x80 = 0`).
2. `legD` and `legHalf` lower bounds along the gap walk, lifted from L42's `fmask` (`allowedB`) to
   Rust's wider free-neighbor mask `w_f` (`allowedR`).
3. Letter rules across both joins (head join `rustH1`/`rustH2`, interior steps, tail join
   `rustT0`/`rustT1`), showing Rust's `blocked` test at the closing step is false.
4. Admissibility of `q_{r1-1}` for `gw_entry1`, of `q_{r1-2}` (when `r1 ≥ 2`) for `gw_entry2` /
   `gw_entry2_from`, and the `ent_dist` lower bound `mdist q_j q_{r1-2} + 2 ≤ r1 - j`.
5. Pending-obligation reachability for `gw_collect` / `gw_dominate`: every Rust pending obligation has
   a gap-walk site `q_j` (`1 ≤ j < r1`) with `mdist hd q_j + mdist q_j tl ≤ r1`.
6. Per-axis counts along the gap walk, `trav` lower bounds (`trav_le` + `trav_mono`) for `wc_l`/`wc_h`,
   and under `AotLow` both the remaining-step bound `j + fut ≤ r1` and the DMON5 sorted test.
-/
