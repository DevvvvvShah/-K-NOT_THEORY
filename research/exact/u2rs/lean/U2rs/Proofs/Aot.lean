import U2rs.Proofs.Aot.Part1
import U2rs.Proofs.Aot.Part2
import U2rs.Proofs.Aot.Part3
import U2rs.Proofs.Aot.Part4
import U2rs.Proofs.Aot.Part5
import U2rs.Proofs.Aot.Part6

/-! # (B) The travel bound `aot_ok` of the Rust search against L42 `aotOk`

This file proves that the Rust travel need on each axis is at most the L42 `axNeed`, so that the Rust
test `x + y + z <= n` is implied by the L42 test (`aotOk`), which is the direction the refinement needs.

Part 1 (this section, no Rust): integer and list lemmas about the L42 travel functions.

* `trav ca cb l h` is the least number of steps of a walk on a line from `ca` to `cb` that visits `l` and `h`.
  It is monotone: a larger interval `[l, h]` never gives a smaller travel (`trav_mono`).
* `sglRange co pl lo hi` widens `[lo, hi]` by the one-site obligations of `pl` (`sglRange_cover`).
* `minTrav co ca cb lo hi C` is the least travel over the choice of one site `s` of `C`, the interval being
  widened by `co s` (`le_minTrav`, `minTrav_le_term`).
* `multiNeed co ca cb lo hi pl` is the travel `trav` raised (max) to `minTrav` of each obligation with two or
  more sites (`base_le_multiNeed`, `minTrav_le_multiNeed`).
* `axis_le` puts these together: a Rust-side need built from the one-site coordinates `rs` and the multi-site
  obligations `rm` (each with its coordinates `p.2` and its bound `p.1`) is at most `multiNeed`, provided each
  multi-site Rust obligation has an L42 obligation whose sites are among its sites (`hrm`), and each one-site
  Rust coordinate is the site of an L42 one-site obligation (`hrs`).
-/
