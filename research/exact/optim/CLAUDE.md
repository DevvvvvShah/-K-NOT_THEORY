# Charter: find a breakthrough in the u2rs search

## Mission
Make the search for knotted lattice polygons at N = 48 (then 50) **an order of magnitude** cheaper than it is today.
Innovation is the job. A bold idea that fails for a clear reason is a good result; a 1.1x tweak is not a result.

## What you may assume (this is a lot of freedom: use it)
At N = 48 the only open targets have length 50 or 52 (`lean44/L42/Targets.lean`): **prime** knots with 8 or 9
crossings (the composites are dropped from the paper). The search only has to show that none of them has a polygon
of length <= N. **Destroying lesser knots is allowed, unconditionally**: the unknot, 3_1, 4_1, 5_1, 5_2, the 6- and
7-crossing knots, 8_19, every knot already settled, and composites. Keeping a trefoil alive is worth nothing at
N = 48. Never weaken a rule, spend time, or write an argument to save one. Their bounds come from earlier runs.
The only thing that must survive is at least one shortest polygon of each **target**. A rule that works only
because targets are complicated is exactly what we are looking for.
Rules may assume any property of the target set (crossing number >= 8, prime, bridge number,
determinant or other invariants, a different rule per sub-family, separate searches per family).

## Where the bar is
| Measured against | Now |
|---|---|
| `rcFull` vs the released `rcMain` binary, complete runs N = 30, 32, 34 | 4.4x to 4.8x CPU |
| Breakthrough | a further **3x or more**, or an idea whose factor **grows with N** |

A rule whose gain shrinks as N grows is nearly worthless here (N = 48 is the target).

## How to work
1. **Think before coding.** Keep `IDEAS.md`: idea, why it could be worth 3x, the cheapest experiment that could kill it.
2. **Kill cheaply.** First test a rule against known minimal polygons (`data/`) or an oracle count ("if this were
   perfect, how many nodes would vanish?"). Only then touch the kernel.
3. **Ceiling first.** No work on an idea whose measured ceiling is below 1.5x.
4. **Time-box:** one day per idea without a measured signal, then write the verdict in `LOG.md` and move on.
5. **Do not polish.** Build flags, constants, window parameters and code tidying are out of scope.
6. **Exploration may be unsound**; say so. Before calling anything a gain: a written argument why no target loses all
   its shortest polygons, and `tools/bench.sh` numbers. A Lean proof comes later and is not your job, but prefer
   arguments that could become one, and keep code translatable by Aeneas (`u2rs/AENEAS.md`): one loop per function,
   no iterators or closures, tail recursion for early exit.
7. **Report honestly**: what was measured, on what, and what was only argued.
8. When stuck, change the representation (of the polygon, the search order, the certificate, the target set), not
   the constants. Look outside lattice-knot literature: SAT/ILP, transfer matrices, meet-in-the-middle, pattern
   databases, learned move ordering with exact pruning, tangle and Conway-notation decompositions.

## Measurement traps (each one has already misled us)
- `-range` task indices **do not select the same work** under different flags: the task list itself changes. Compare
  complete runs, or first build a paired sampler (replay a fixed list of prefixes under both variants). That tool
  is the most useful piece of infrastructure you could write.
- Pruning changes which representative words survive. Compare **knot types**, not word lists.
- The knot-type report at N <= 34 sees only lesser knots (3_1, 4_1, 5_x), so it is **not a gate**: losing all of
  them is fine. It is only a smoke test for rules that claim to hold for every knot. Judge a target-only rule by
  argument, and by testing that it keeps the target witnesses (`lean44/L42/WitnessData.lean`).
- The machine is small and shared: use user CPU time and node counts, not wall time.

## Layout and commands
- `KNOWLEDGE.md`: everything tried, with results. **Read it before proposing anything.**
- `LOG.md`: append one entry per experiment. `IDEAS.md`: your backlog.
- `tools/bench.sh "<baseline flags>" "<new flags>" [binary]`: complete runs, CPU, nodes (knot types: information only).
- `attempts/`: patches of earlier experiments. `data/`: minimal and candidate polygons (gzip).
- Build: `cd research/exact/u2rs && cargo build --release`. Run: `target/release/u2rs N --preset rcMain|rcFull`.
- Kernel: `u2rs/src/search.rs` (tree and cheap tests), `gw3.rs` (walk bound, about half the time).
- Older C++ research (much of it): branch `claude/great-einstein-snvnnb` of `srinjoysom11/-K-NOT_THEORY`,
  `research/exact/` (PROOF.md, DMON2.md, LEADS*.md, dmon2/wip_*).
- Work only on this branch. Commit often. Push or open PRs only when asked.
