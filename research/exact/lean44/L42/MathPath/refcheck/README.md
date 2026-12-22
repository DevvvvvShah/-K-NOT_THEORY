Reference colour counts, checked by evaluation (`lake env lean`; not a kernel proof).

For each target with a known word and each of its quandles: all 6 directions, 48 lattice symmetries and both
orientations (576 diagrams) are regular and give an allowed count. Result of 2026-12-22: 43 targets, 99 pairs of target and
quandle, all 576 of 576. The composite 3_1#-5_2 has no word yet and is not covered.
To rerun: copy RefCheck.lean.txt to a .lean file outside the library and run it with `lake env lean`.

Also evaluated for all 101 pairs of target and quandle: T is invertible mod p, and every allowed count is greater than p^k
(QuandleCheck.lean.txt).
