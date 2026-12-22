# Audit of the two walk-search tables in `src/gw3.rs` (issue #1)

Question: can a hash collision make the search treat a state as dead when it is not?
Answer: no. Both tables are open-addressing tables that store the whole key and compare it.

**`ghh` (heuristic cache, `w_hc`).** `key = r * 64 + m2` with `r < NS = 131072` and `m2 < 64`, so
`key < 2^23` and `(r, m2)` is recovered from it. An entry is `ep << 40 | key << 8 | hv`; a hit needs the
current epoch and an equal key. `hv` is the heuristic capped at 255, which can only lower the bound.
At most `GHC / 4 + 1` entries are inserted per call into `GHC / 2` slots, so probing ends.

**`gct` (memo, `w3c_memo`).** `key = ((r * 37 + lk + 1) << 6) | m2` with `lk < 36`, which is below
`2^32` and injective in `(r, lk, m2)`. An entry holds `(ep, key, dm)` and a hit needs both `ep` and `key`.

Two points that are not collisions:

* `lk` uses `0` for "no previous letter" (`l1 >= 6`), so that state shares a key with "previous letter 0".
  The Lean model covers this with the domination slack `l2Dom` (`Proofs/WalkDfs/Common.lean`); the proof
  that uses it is part of the unfinished u2rs proofs.
* `gct` compares the full `u32` epoch and is not cleared when the 24-bit epoch of `ghh` wraps. A stale
  entry could only match after `gh_ep` wraps around `2^32`, that is after 2^32 walk searches in one
  thread. No run is near this, but nothing enforces it.
