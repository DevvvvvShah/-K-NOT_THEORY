# Required scope (user, 2026-12-23): all rules proven, no cost cutting

Target: `chai314/-K-NOT_THEORY` main @ `a5a24329`, `research/exact/u2rs/src/{cfg,driver,gw3,main,reducer,search}.rs`,
`--preset rcFast -range LO HI -perm affine-phi-v1`.
`u2rs/src` now is that source, and the U2rs and L42 cell boxes are equal.

Keep generic: `gwk` in 1..=10; even N in 36..52 (top bounds cover L = 52, 54); `split` symbolic in 1..MAX_SPLIT.
(User, later the same day: only N >= 36 matters. Skip any work that only serves smaller N.)

Prove (P = 1): prime, stair, plane4, aot, aotm, aotc, aotp, face, crank, cycleaf, tau = 1, tauz, tauax, ax1d, pre1,
reduce, tour, lib; gwsel 2; walk, walk_lo 8, walk_hi N/2+6, gwlim 100000, gwv 1, walkc 2, w3ent 2, w3nb 4, w3inc 2;
hkk 5, hkw; mstonly, adapt 1, alt 4; the range driver with AffinePhiV1 is a bijection, so disjoint ranges covering
[0, total) cover every prefix.

Skip: gwsel 0/1/3, non-prime modes, lib/reduce/tour off, adapt 0, tau 0, walk off, `-part R M`.
