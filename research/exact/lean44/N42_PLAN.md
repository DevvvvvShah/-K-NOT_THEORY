# Plan: the n = 42 search in Lean (PanDMONium for the new DMONs)

Goal: a Lean theorem whose only computation is a Lean program run on GitHub Actions (as `checkPart` in the
5_2 proof), saying that no polygon of a target knot type has at most 42 edges unless it is in the output, and
then, with the quandle invariants of Phase 4, which knot types have length at most 42. The frozen 5_2 proof
(`research/exact/lean/`, about 4600 lines, one-ended search with DMON1-DMON7, run to n = 34) is the model;
it is not changed. New code goes in this project (`lean42/`, Lean v4.25.2 with Mathlib).

## 1. Which tests the Lean search needs (ablation, 28 Nov 2026)

Every test needs a soundness proof, so a test goes into Lean only if it pays for its proof. Ablation of the
exact search U2 (`dmon2/enum_u.cpp`) at n = 32, 4 threads, one test group removed at a time. Every variant
outputs a superset of U2's 248 words (the normal-form tests remove words, the bounds do not).

| variant | nodes | time (s) | words | verdict |
|---|---|---|---|---|
| U2 (all) | 6.90e6 | 6.4 | 248 | reference |
| no GW3 walk bound | 1.65e8 | 44.0 | 248 | **keep**: 24x nodes |
| GW3 without per-axis counts (`-walkc`) | 9.04e6 | 34.6 | 248 | **keep `-walkc`** |
| GW3 + `-walkc` only (no `-gwv -pre1 -w3ent -w3nb -w3inc`) | 6.91e6 | 22.7 | 248 | the rest is speed only (3.5x time, same nodes): later |
| no `-aotc -aotm` (axis-ordered travel, plane debt) | 2.08e7 | 25.3 | 248 | **keep**: 3x nodes |
| no `-stair` | 1.72e7 | 16.1 | 248 | **keep a replacement**: 2.5x nodes (section 3) |
| no tau | 9.16e6 | 9.8 | 422 | **keep**: 1.5x time |
| no `-face -plane4` | 8.22e6 | 8.9 | 287 | **keep**: 1.4x time |
| no `-adapt 1` | 7.82e6 | 9.4 | 248 | **keep**: 1.5x time, order only (cheap to prove) |
| no `-aotp` | 7.58e6 | 7.4 | 248 | keep if cheap (1.15x) |
| no `-crank` | 7.11e6 | 7.1 | 269 | **drop** (1.03x; needs the psi normal form) |
| no tour / MST / Held-Karp (`-tourcap 0 -nomst`) | 6.92e6 | 6.9 | 248 | **drop** (1.07x) |
| no `-hk -hkw` | 6.91e6 | 6.5 | 248 | drop |
| no `-ax1d` | 6.90e6 | 6.7 | 248 | drop |

So the Lean search L42 is: the two-ended search (E9) with fail-first end choice (`-adapt 1`), the 5_2 tests
(DMON1-DMON7: self-avoidance, canonical position, no U-turn, axis counts, curtain and corner obligations,
reach and two free neighbours), the axis-ordered travel test with plane debt (`-aot -aotc -aotm`, `-aotp`),
the GW3 walk bound with per-axis counts, tau, the face rules (`-face -plane4`, `-cycleaf` at the leaf), and
a primeness-free replacement of `-stair`. Dropped: crank, the tour, MST and Held-Karp tests, `-ax1d`, and
the speed-only parts of GW3 (they can be added later with their own small proofs).

Cost estimate at n = 42: U2 took 6.88 runner-hours (1.34e10 nodes). L42: x1.03 (no crank), x1.2-1.3 (no
primeness, section 3), x3.5 (no GW3 engineering), x3-10 (Lean against C++; the 5_2 Lean program matched
enum.cpp node for node and ran at a few times its cost). About 100-300 runner-hours for n = 42, plus about
25% for n <= 40: affordable on Actions in waves of 128 jobs. To be measured in stage A.

## 2. The theorem

As in `Len52.Main.no_short`, with T the knot type (`KnotType` of `Lean42/Knot.lean`, a theorem of
`KnotClass`, not a hypothesis) and the target's invariant:

  for every target K with a quandle Q (Phase 4): if every polygon of type K has a diagram whose Q-colouring
  count is c_Q(K), and no output word of length n <= 42 has that count, then every polygon of type K has at
  least 44 edges.

The hypothesis on the colouring count is Phase 3 (`PHASE3_PLAN.md`); until Phase 3 is done it stays a named
hypothesis, exactly like `TopHyp` in the 5_2 proof, and the computation and the normal form are complete.

## 3. Primeness

`-stair` uses Lemma 3 of PROOF.md (a twice-crossed mid-plane splits a prime knot as a connected sum, so one
side is trivial). Its proof needs the connected-sum decomposition and the uniqueness of unknotted ball-arc
pairs, which are far from what can be formalised here. The Lean search uses agent K's primeness-free rules
instead (`dmon2/wip_K/REPORT.md`): Lemma 3* (curtain disk: a side that projects injectively is a geodesic),
Lemma 5* (a certified computer lemma for arcs of at most L* = 17 edges, L = 18 running), Lemma M (one maximum:
level-by-level Delta-sweep), rules S4 (`-arcmin`) and S5 (`-onemax`). All three are statements about
Delta-moves, so they fit `Lean42/Delta.lean`. They recover 79-87% of `-stair` (all of it where N <= 2M).
They also remove the restriction to prime targets.

## 4. Stages

* **A. Executable port, no proofs.** Port L42 to Lean as a program (two-ended state, the tests above), check
  that it gives the same words as the C++ L42 variant at n <= 34 and the same node counts, and measure the
  cost per node. This fixes the cost of n = 42 before any proof is written. First build L42 in C++ (U2 with
  the dropped tests off and S4/S5 from `wip_K/enum_s3.cpp` in place of `-stair`) and measure it at n = 34-40.
* **B. Normal form (PanDMONium II).** Extend `Survive` by the face rules F1/F2, tau and S4/S5, and prove that
  every knot type has a shortest polygon in this normal form (the 5_2 proof does it for DMON1-DMON7 in
  `Len52/NF/`). Lemma 3*, Lemma M and the face rules are Delta-move constructions; Lemma 5* is a finite
  computation checked by a Lean program.
* **C. Completeness of the search.** Port `Len52/SP/` to the two-ended state, and prove each new prefix test
  sound: every word in normal form passes it. The bounds (travel, plane debt, GW3 with axis counts) are
  "the rest of the word is such a walk" arguments.
* **D. Runs.** All parts for n = 4, ..., 42 on Actions, with the provenance rules of the 5_2 proof
  (`run_local.sh`, `verify_comp.py`).
* **E. Leaf invariants.** The Phase 4 quandle counts on the output words, and the final theorem per target.

## 5. Paper

The n = 42 result goes in a second paper. The 5_2 paper is complete and reviewed. The second paper needs
new theory: the two-ended search, the face rules, tau, the primeness-free lemmas, the quandle invariants
and the Delta-move foundation of `Lean42/`. Its result is a table (which knot types have length at most 42,
with Len(8_19) = 42), not one value. It cites the first paper for DMON1-DMON7 and PanDMONium.

## 6. Progress log

**28 Nov 2026, stage A, program v1** (`L42/Search.lean`, executable `search42`, built by
`lake build search42`; usage `search42 N split M r gwLo gwHi gwLim`). Two-ended search with the 5_2
normal form DMON1-DMON7 (U-turns, curtains and the GW3 junctions read through the origin, as in
`enum_bidir.cpp`), reach and two-usable-neighbour tests, the two-ended travel bound, GW3 with entry cells,
site filtering, dominated obligations dropped and a Held-Karp bound over at most 6 obligations, and a
whole-word check of `Survive` at the leaf.
* Output equals the 5_2 Lean output (`out/lean/n*_check.txt`) at every n <= 26 tested (0, 0, ..., 56, 168
  words).
* Nodes against C++ `enum_u -alt 4 -adapt 1 -tourcap 0 -nomst -noreduce -walk 8 N/2+2` (same tests):
  GW3 kills exactly as many nodes at n = 12, 16, 20 (6, 313, 7940 dead calls); n = 26: 799 175 nodes
  against 883 168 (C++ counts nodes before its obligation tests).
* Cost, one thread: n = 22: 2.1 s, n = 24: 9.7 s, n = 26: 53.8 s (67 us per node, 56 GW3 states per
  call). Per-node cost grows about 1.2x per +2 in n.
* Next: the new DMONs (face rules, tau, primeness-free plane rules) to cut nodes as in U2 (U2 visits
  106 819 nodes at n = 26, 7.5x fewer), then the per-axis counts in GW3 (`-walkc`), then the proofs.

**Stage C for program v1: done (28 Nov 2026).** `L42.SP.shortest_found` (file `L42/SP/Main.lean`):
for every knot class T (`KnotClass`, e.g. `KnotType P` by `knotClass`), every word w0 of T with at most
46 letters, and every choice of split depth, number of parts M > 0, GW3 window [lo, hi] and state budget lim,
there is a word w of T, not longer than w0, that has 4 letters or lies in the output of one of the M parts of
`searchPart` for length |w|. Axioms: `propext`, `Classical.choice`, `Quot.sound` (`#print axioms`); no
hypothesis, no `sorry`. About 3700 lines in `L42/SP/` (no Mathlib; `lake build L42` checks all of them).
* `Basic`, `Walk`: packing, occupancy arrays, vertex bounds (ported from `Len52/SP`).
* `Leaf`: `leafOk_true`, the whole-word check accepts every `Survive` word.
* `Obl`: curtain and corner obligations, `fine`, the two-ended `spanNeed` bound.
* `State`: w's node (`hpW`, `hdW`, `tpW`, `tdW`, counts) and the invariant `Good`; the cyclic views
  `backL`, `backV`, `fwdL`, `fwdV` as letters and vertices of w (indices mod N); `noU1`, `noU2`.
* `Step`: `headStep_ok`, `tailStep_ok` (the search takes w's letter at either end and reaches w's next
  node), `headCheap_ok`, `tailCheap_ok`.
* `Dfs`: occupancy restoration, monotone output, the leaf, the side choice (depends only on H, T), the two
  inductions (below and above the part depth) and `search_complete`.
* `GW/Cell`, `GW/Walk`, `GW/Dfs`, `GW/Build`, `GW/Gap`: GW3. `RW` is the relaxed walk the memo search looks
  for; `h_adm`: the lower bound `GW.h` (entry cells, then the Held-Karp table) is admissible; `gwDfs_sound`:
  the memo search answers `false` only when no relaxed walk exists (memo invariant `MemoOK`); `gInv`: the data
  built by `gwOk` (entry cells, obligations, the table filled in decreasing mask order) satisfy `GWInv`;
  `gwOk_true`: the gap of w is a relaxed walk, so GW3 accepts every node of w.
* Program change for the proof: the obligations are sorted with `List.mergeSort` (it has a membership lemma)
  instead of `Array.qsort`; outputs unchanged at n = 12, ..., 26.

Still to do for n = 42: (1) the v1 tests are DMON1-DMON7 and GW3 only, and the v1 cost at n = 42 is about
2000-3000 runner-hours; the new DMONs (tau, face rules, primeness-free plane rules) and the bounds `aotm`,
`walkc` must be added to `Survive`/the search with their proofs (stages B, C); (2) the statement about the
runs (each part's output, as for `CompCert` in the 5_2 proof) and the Phase 4 invariants on the output words.

**29 Nov 2026, program v2 (proved).** Three changes, each with its soundness proof, `lake build L42` clean,
axioms of `shortest_found` still `propext, Classical.choice, Quot.sound`:
* `aotOk` (file `L42/SP/Aot.lean`, search tag DMON5 + travel): per axis, the gap walk travels at least the
  1-D tour over the single sites and one site of every other obligation (`trav`, `axNeed`); the final
  count of an axis is even (`count_even`: total variation and total change have the same parity) and the
  three counts are sorted with sum N. Halves the nodes (n = 24: 181 153 -> 89 115).
* GW3 lower bounds (files `GW/Leg.lean`, `GW/Walk.lean`, `GW/Build.lean`, `GW/Gap.lean`): the end distance
  goes through the cells two letters before Tl (`endD`, C++ `-w3ent 2`); a leg between two sites costs the
  distance plus two unless both ends have a free neighbour toward the other (`legD`, `legD_le`: parity plus
  the first and last step of a leg of exactly the distance, C++ `-w3nb 4`); the obligation bound is tested
  before the end distance (`GW.prune`). Paths of the relaxed walk now record exact unit steps, free cells
  and the cell two letters before b. Obligation bits come from a table (`bit`): `1 <<< i` on `Nat` ran
  through GMP.
* Outputs equal the C++ lists at every n tested (24: 56, 26: 168, 28: 712, 30: 2782 words, same sha256).

Cost (this container, 4 cores shared with a C++ job): n = 26: 317 509 nodes, 12.8 s; n = 28: 1 238 918 nodes,
57 s; n = 30: 6 423 740 nodes, 315 s (49 us per node, 40 GW3 states per call). The node counts track C++
`-aot -aotm` (ratio 3.6-5.2 per +2; the C++ c2 runs give 4.1 at 32 -> 34 and 5.0 at 34 -> 36). Projection
for n = 42: about 3.5e10 nodes at 50-70 us, i.e. 500-700 core-hours, 120-170 four-core runner-hours, plus
about a third for n <= 40. To be fixed by the first Actions run (workflow `lean42-enum.yml`).

Tried and not kept (measured at n = 26): primeness-free plane debt (`-aotc` with two crossings per plane:
0 extra nodes cut, the travel bound already implies it); per-axis counts in the walk (`-walkc`: 1.34x fewer
nodes but the same time, its per-state test costs what it saves); reuse of the parent's walk (`-w3inc`:
5% faster); trying children in heuristic order (14% fewer states, 2x slower). The next factor must come from
the normal-form DMONs (tau, face rules, S4/S5: U2 visits 3x fewer nodes at n = 26) or from engineering of
the GW3 set-up (27% of the time) and of `endD` (17%).

Actions: `research/exact/lean42/ci/` builds L42 and `search42` without Mathlib (L42 imports only core, Std and
`Lean42.Spec`). Job `proof` checks every proof and the axiom list; `run` jobs self-test at n = 22, 24 and
run parts; `collect` writes `research/exact/out/lean42/`.

**29 Nov 2026, DMON8 (tau) proved.** The normal form of the second paper is `Survive2 w := Survive w ∧
TauOK w` (`L42/Spec2.lean`). `TauOK`: if the bottom row of w (vertices with y = z = 0) is its initial run of
k = `leadE w` letters e, then w is not larger (base-6 `key`) than `tauWord w`, the canonical word of the
x-mirror of w.
* `L42/NF/Tau.lean`: the x-reflection keeps the class, the length, the sorted axis counts and psi_Z, psi_Y;
  `tauWord w` is in canonical position (`tau_lex`) and orientation (`tau_orient`) when the bottom row is
  ray-free.
* `L42/NormalForm2.lean`: `exists_survivor2`, every knot class has a shortest word with `Survive2`
  (the key-least canonical word of the minimiser class G).
* `L42/SP/Tau.lean`: the search compares the placed letters of both ends with the mirror (`tauCmp`); when they
  show w > tauWord w it adds the obligation "some cell of the ray y = z = 0, x > k is occupied" unless one is
  already occupied (`tauStep`); `tauStep_ok` proves this obligation true for every `Survive2` word.
* `shortest_found` now uses `exists_survivor2`; axioms unchanged (`propext, Classical.choice, Quot.sound`).
* Nodes (window 8..N/2+2): n = 26: 271 333 (was 317 509), 8.5 s; n = 28: 1 038 988 (was 1 238 918), 35 s.
  Self-test values in `lean42-enum.yml` updated (n = 22: 10 912 nodes, n = 24: 60 600 nodes, 37 words;
  the 19 removed words at n = 24 are x-mirrors of kept ones).

**29 Nov 2026, the final theorem and the paper.** `L42.no_short2` (file `L42/Final.lean`): for a knot class T and
a target t (bound L <= 52, quandles with the colouring counts of the knot), `TopHypQ T t` (colouring counts are
invariant; paper Theorem 5.2, proved there from the Wirtinger presentation, not in Lean) and `CompCert2 t rcMain`
(the computation) imply that every word of T has >= L letters. Axioms: propext, Classical.choice, Quot.sound.
* `L42/Col/Diagram.lean`: the diagram of the 5_2 proof with crossing signs; linear quandles ((Z/p)^k, T);
  `colCount` (number of solutions of the colouring rows modulo p).
* `L42/Col/Count.lean`: `count_cert`, a certificate (free coordinates, kernel basis, row combinations) shows
  that there are exactly p^m solutions. `L42/Col/Check.lean`: `elimCert` (Gaussian elimination, unproved),
  `countCert_sound`, `sepCheck_sound`.
* `L42/Targets.lean`: 18 targets 3_1 ... 8_20 (8_20 needs (Z/3)^3 with a Jordan block) and the run
  configuration `rcMain` (parts 1, ..., 4 at 30, 16 at 32, 64, 256, 1024, 4096, 16384 at 42).
  `L42/TargetsTest.lean`: the counts on representative polygons and the square case, by `#guard`.
* `check42 N R` (L42Check.lean) prints `checkPart2 t rcMain N R` for every target. Cost: about 10% on top of
  the search. Local runs n <= 32: `tools/run_local42.sh`, logs in `out/lean42/local/`.
* Nodes with DMON8, window 8..N/2+2: n = 28: 1.04e6, n = 30: 5.23e6 (198 s, one core). Projection for
  n = 42: about 5e10 nodes, 250-300 runner-hours; n = 40 about 55.
* Runs on Actions (workflow `lean42-enum.yml`, request entries with `"exe": "check42"`; at most 256 jobs per
  run): wave A = n = 34, 36, 38, 40 (240 jobs, pushed 29 Nov); wave B = n = 42 with per_job 64 (256 jobs),
  after wave A. The U2 n = 46 runs of `dmon2-validate` (512 parts) share the 20 concurrent runners.
* Paper: `research/exact/paper2/len44.tex` (build: pdflatex, bibtex, pdflatex x2; `python3 make_tables.py`
  regenerates the run and bound tables and `numbers.tex` from the logs).
