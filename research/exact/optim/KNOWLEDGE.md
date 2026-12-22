# What we know (state of 2026-12-22)

Figures are from one loaded 4-core VM. "Confirmed" = complete runs; everything from `-range` samples is marked
*(sample)* and may be wrong by a large factor.

## Where the time goes
- About 95% of nodes are doomed (no polygon below them). Doomed subtrees are shallow: 40 to 55% of all nodes are
  children of nodes with no surviving child. At N = 36, 98.5% of nodes passing all tests at remaining length 16 have
  no completion. A perfect one-step lookahead gives at most about 2x.
- The walk bound (GW3, `gw3.rs`) is about half the CPU; about 25,000 instructions per node in `rcFull`.
- Growth is about 4x per +2 in N (rcMain: 29 s, 116 s, 453 s at N = 30, 32, 34).

## In the kernel now (worked)
| Idea | Effect | Status |
|---|---|---|
| Two-ended search, fail-first side choice | large, historic | Lean |
| GW3 walk bound | about 24x nodes | Lean spec |
| Plane-crossing lemma for prime knots (a mid-plane is crossed >= 4 times) | the largest prime-only gain | paper proof; not in Lean (needs sphere decomposition) |
| `-lib`: 232 short patterns that a shortest polygon cannot contain | 1.6x nodes on top of the C++ stack *(sample)* | table proved in Lean, all knot types |
| `rcFull` = all C++ prunes + `-lib` | 4.4x to 4.8x CPU over released rcMain, N = 30..34 (confirmed) | mostly unproved |

## Tried, weak or failed
| Idea | Result |
|---|---|
| Obstacle BFS, group MST, 1-tree, joint tour+debt bound | fewer nodes, 1.5x to 7x more time |
| Transposition table; parity budget; extra height functions; child ordering | nothing |
| Exact count-class split; other normal-form push axes | more nodes |
| Larger reduction tables (8 letters, 3 flips) | about 7% nodes, more time |
| Box lemma, local-face lemma, bridge lemma (at least one plane crossed 4 times) | <= 1% |
| Walk self-consistency (`-selfc`: corners made by the walk need their sites) | 5 to 22% nodes, no CPU, shrinks with N *(sample)* |
| Stronger self-consistency (`SELF=2`) | unsound: loses words |
| Choosing the extended end by lookahead (`attempts/lookahead_side_choice`) | **4.4x to 5.7x fewer nodes, identical words, no CPU gain** (confirmed) |
| Six cheap scores to predict that choice | no node gain |
| `-alt` values, tie-break rules, wider walk window | at most 15 to 30% nodes, no CPU |
| `-alt 8` "1.5x" | an artifact of unpaired `-range` samples |
| Dropping "costly" rules (`-crank`, `-plane4`, ...) | looked like 1.2x *(sample)*; complete runs show `rcFull` is better |
| Faster build (native, PGO) | 10 to 20% |

## Never tried or only proposed (from older notes and this project)
- Meet-in-the-middle over the last 2k steps; endgame tables.
- A walk that charges the obligations its own first step creates.
- Predicting the lookahead choice (the 4x node gain is sitting there if the choice can be made cheaply).
- Multi-gap search anchored at the highest vertex.
- Conditional crank obligations; rational-tangle tables across 4-crossed planes.
- `-onemax` (a side whose height has one plateau is straightenable): 2x composite-safe; irrelevant for primes.
- Len(K) >= 16 b(K) - 8 (conjecture only).

## Directions opened by "targets only" (all unexplored; verify every knot-theoretic fact before relying on it)
- Targets have crossing number >= 8: **every** generic projection of a target polygon has >= 8 crossings. To prune a
  partial walk one needs an upper bound on the crossings still obtainable with the remaining steps.
- Some targets have bridge number 3 (check KnotInfo): then in every direction there are >= 3 maxima, so some planes
  are crossed >= 6 times. Search 2-bridge and 3-bridge targets separately with different rules.
- 2-bridge targets: 4-plat structure; a lattice "4-plat normal form" might enumerate them directly instead of
  searching all polygons.
- Invariants (determinant, Alexander polynomial mod p) accumulated along the walk in a transfer-matrix or
  meet-in-the-middle scheme, to discard families of completions at once.
- Arcs of up to 18 edges in a half-space are unknotted: constraints on how the complexity can be distributed.
