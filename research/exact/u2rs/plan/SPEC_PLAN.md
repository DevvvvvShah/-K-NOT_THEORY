# Plan for the required scope (target a5a24329, rcFast, all even N from 4 to 52)

Replaces the order and staffing of HIGH_LEVEL.md. Route A (fewer rules) and the "no primality" component are dropped.
"Measured": I built and ran both sources today, with overflow checks on. "Read": from the code. Scope text: SPEC.md in the repo's plan folder.

## Answers
**(a) Source.** Switch the translated source to a5a24329, once, at the first merge point (after any-N and prime phases 1-3, before prime phase 4). Not now, not at the end.
z <= 24 is sound at N = 52.
**(b) Small N.** The failure of the walk lemma is a proof artifact, not a kernel problem. It concerns N = 10, 12, 14 only. For N = 4 to 22 no word satisfies the hypotheses anyway (measured).
**(c) N = 52.** No real overflow: a count can reach 31 but not 32. The proof needs one more fact about the heuristic (h >= 1).
**(d) Tau.** Yes, small changes: tau = 1 and prime = true are pinned, no case for "off". `03_tau.md` is written for that.

## (a) The source
Differences in the translated files (read, full diff): no `selfc` field, functions and tests; `Stats.kh` with one increment in `gw_dominate`; box `z <= 24` instead of 26. Everything else in
cfg, gw3, search is the same, and reducer and libtab are identical. `main.rs` and `driver.rs` are not translated.
Measured: same words and same node counts for rcFast at N = 4 to 30 (11 lengths), same task counts at N = 50 (326,566) and N = 52 (327,409).

**Why at the merge point.** The generated code spells out all fields of `Cfg` and `Stats` in many loops, so removing `selfc` and adding `kh` changes statements in about 17 proof files
(more after each wiring step). Doing it now would collide with both running agents. Doing it last would mean redoing the finished wiring. Regeneration needs about 10 GB of memory, so no other Lean job may run beside it.

**z <= 24.** A survivor has `count z <= count y <= count x`, so at most N/3 letters are vertical and its height is at most 8 at N = 52. The box never cuts it.
The proof does change: L42's own box is |x|, |y|, z <= 25, and the Rust table was assumed to be wider in every direction. With z <= 24 it is not.
**Recommendation: make L42's box equal to the target's** (`allowedB` in lean44/L42/Search.lean: 27, 27, 24). Then `allowedR = allowedB`, and `box_arith`, `geo_core` and their bound on N disappear. This also solves a problem
at N = 52: `box_arith` gives only |x| <= 26 there, one more than L42's 25, so the present argument fails.
It touches lean44 (`Search.allowedB`, `SP/Basic.allowed_pk`, `SP/Walk`, `SP/GW/Cell`), which agents were told not to edit; the coordinator must allow it. It needs one new lemma: `Survive w` gives `z <= 24` for every vertex, from the letter counts.
The published check42 binary is not affected; it stays the one built from its own commit.

## (b) Small N
- The walk runs at depth 1, before the first tail letter, only if `8 <= N - 1 <= N/2 + 6`: N = 10, 12, 14. The kernel handles this case (`w3_t0 = -1`, no test against a tail letter). `WalkGap.rustT0_neg` already
  covers it; the proof used `1 <= T` for convenience.
- Fix: `AtWalk.ends` becomes `1 <= st.H`. `1 <= T` is used in two places of GapWalk.lean (`ht0lt`, `gap_inj`); `gap_inj` follows from `1 <= H` alone. Then drop `Opts.walk_hi_n`. About 50 lines.
- N = 4 and 6 with `-lib` and `-reduce` on: their lemmas need 8 and 6 letters. Prove `Survive w -> 8 <= w.length`: by `noU1`, `noU2` a 4-letter word is impossible, and a 6-letter word has the form
  a b c a' b' c' on three axes, 48 words, `decide`. Then `Opts` needs no lower bound on N, and `-lib` needs no exception. About 60 lines.
- Measured: with only the normal-form rules on, the search prints no word for N = 4 to 22 (56 at N = 24). An independent enumeration of the definition gives none for N = 4, 6, 8, 10. So the theorem is true but empty there, as it should be: shorter polygons are unknots.

## (c) N = 52
- `walk_hi = 32`. Counts are packed in 5 bits per axis. A child is made only if `d + 1 + h <= w_r = 32`, and `h` is at least 1 for a cell other than the tail end: `ent_dist` returns 1 or at least 2, the scalar version returns a distance
  between different cells, and the cache stores these values. So `d + 1 <= 31`, and no count exceeds 31. The closing step does not touch the packed counts.
- Measured: a copy with `assert!(h >= 1 && d + 1 < w_r)` ran 200 s of N = 52 tasks without a failure. The checked build ran 5 tasks (94,152 walks with R1 = 32) without a panic.
- Proof change: `DfsEnv.hwr_le : w_r <= 32`; `ValidNode.hdepth : depth < w_r`; `w_h_frame_nonneg` strengthened to `1 <= h` when the cell is not `tl`; the cache invariant "every live entry is at least 1". Files: WalkDfs/Common, WalkDfs/Sound,
  WalkFinish/WhNonneg, Finish2, GapWalk. About 200 to 350 lines. **Overflow checks would not catch a 5-bit overflow, so this lemma is really needed.**
- Other tables are large enough (read): `dirs` 57, `pos` 58, walk rows 58, `w3r` 57, obligation subsets 1024 for `gwk` <= 10, the u32 heuristic key (17 + 10 bits), the u64 memo key.
- Word hypotheses `<= 50` in Face, Lib, Tau, Travel (13 places) become `<= 52`. The geometry lemma behind them (`vtx_VB`) is already proved for 52.
- `lean44/L42/Final.lean`: `no_short2/3` have `t.L <= 52`; for L = 54 use that lengths are even. Few lines. It is not used by our chain, whose top theorem is in the bridge; do it because the spec asks for it.

## The range driver
- Proved already (lean44/L42/RangePerm.lean): for `gcd(A, T) = 1`, `i -> A*i mod T` is a bijection on `Fin T`; `coversCheck` is sound; `verifyRangeCert_sound` turns "ranges cover [0, T) and P holds on each permuted index" into
  "P holds for every task". `U2rs/Proofs/RangeCover.lean` is a generated copy of the first parts; it lacks `permuted_interval_cover` and `verifyRangeCert_sound`.
- **`driver.rs` is not translated.** It has threads, atomics, a lock and a floating-point golden ratio, which the toolchain cannot take. Split the work:
  1. Copy the pure functions verbatim into a small extra crate and translate them: `gcd_u128`, the search loop of `affine_multiplier` with the float result as an argument `base`, `map_task_idx`, `Prefixes::new` and the unpacking in `Prefixes::run`. A script checks that the copied text equals the target's.
  2. Prove: for **every** `base`, the returned A has `gcd(A, T) = 1` when `T >= 2` (the loop returns only coprime values, or 1); `map_task_idx` is `A*i mod T`, without u128 overflow; packing and unpacking at 3 bits is the identity for `split <= 21`.
     So the float needs no proof, but all runs must use the same A.
  3. Extend `gen_range_cover.py` to copy the two missing theorems, and state the campaign theorem with a range certificate.
- Stays trusted: threads and the atomic counter (every claimed index below `hi` is run to the end), and the ledger. `perm_a` is printed by the binary, but the ledger stores only the name of the permutation: the certificate must recompute A and compare it with the logs.

## Statement changes at the top
- One `Opts` for exactly the spec: `prime = stair = plane4 = face = crank = cycleaf = lib = reduce = tour = .. = true`, `tau = 1`, `gwk` in 1..10, `walk_hi <= 32`, N <= 52. Keep fields free where the proof does not care (`gwsel`, `split`, `threads`).
  `gwsel` 0, 1, 3 are proved already at no extra cost; leave them.
- The prefix list and each run get their own `Cfg` (they differ in `threads`), both satisfying `Opts`.
- The final theorem: for a prime knot, one finished range certificate for each even n with 6 <= n < L, L <= 54, gives the bound L.

## Work packages and order
| # | Package | Starts after | Exclusive files |
|---|---|---|---|
| W1 | any-N (running): finish as instructed, N <= 50 | | Refine, WalkFinish, bridge |
| W2 | prime phases 1-3 (running) | | Plane/Undo, Plane/NodeInv, Restore, TestsGw |
| W3 | tau, new files (`03_tau.md`) | now, as a third agent only if a build slot is free | Tau/ |
| W4 | driver: extra crate, lemmas | now; translation run only when nobody builds | new files |
| W5 | **source switch** and L42 box | W1, W2, W3 merged; nobody else builds | everything |
| W6 | prime phase 4 | W5 | Refine |
| W7 | N = 52 walk lemma, T = 0, `Survive -> 8 <= length`, bounds 52 | W5; parallel with W6 except for Node.lean, GapWalk.lean top | WalkDfs, WalkFinish, Face, Lib, Travel, Tau bounds |
| W8 | tau wiring | W6 | Refine |
| W9 | top theorem, bridge, range certificate, L = 54, removal of old corollaries | W7, W8, W4 | GapWalk end, bridge |

At most two Lean builders at once. W5 is the only step where everything stops; expect all proof files to rebuild.

**What to tell the running agents now**
- any-N: no change of course. Finish with N <= 50 and `walk_hi_n`; W7 replaces both. Do not polish `box_arith`; W5 removes it.
- prime: no change for phases 1 to 3. In phase 3 the prime-off halves of `planeAt_*` are short; keep them, because the tree must stay green until tau is wired. They go away in W9.

## Open question for the user
The deployed binaries are release builds without overflow checks. The theorem speaks about runs in which no integer overflowed. Two ways to close this:
1. Pin a binary from the same source built with `overflow-checks = true`. N50-prime had no finished task when I read the ledger today, so this is still cheap there. Cost measured at N = 30 and 34: about 2x CPU.
2. Prove that no reachable state overflows, for all subtrees. That is a large extra proof (thousands of lines) and is not in the spec.
Until one is chosen, "no overflow happened" is an assumption of the final result, next to the compiler, Charon and Aeneas, the driver's threads, `PlanePrime` for each target knot, and the compiled colour check.
Also: the finished 95 % of N48-prime ran on 3a41c4b4, which is not the target. It is not covered by this theorem.
