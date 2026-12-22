# Speed-ups of the walk search: what was tried (issue #7)

The issue asks for at least 5x at N = 44 with identical surviving words. **That was not reached**, and no
kernel change is made. Times below are one thread on a loaded 4-core cloud machine.

## Existing switches (full runs, CPU s; words compared with rcMain as sets)

| flags | N=30 | N=32 | words |
|---|---|---|---|
| `--preset rcMain` | 17.2 | 63.2 | baseline |
| `--preset rcPlane` | 12.6 | 59.0 | same |
| `--preset rcPlane -aotp` | 8.2 | 36.3 | same |
| rcMain `+ -face` | 14.0 | 62.1 | words missing |
| rcMain `+ -tau 1` | 11.8 | 51.9 | words missing |

`rcPlane -aotp` (about 2x) is the only real gain found. It assumes the knot is prime (`PlaneHyp`), so it
is not a drop-in replacement for rcMain.

## Build flags (best of 3, user CPU s, `--preset rcMain`, `-range` samples)

| sample | x86-64-v2 | v3 | PGO v2 | PGO v3 |
|---|---|---|---|---|
| N=34, 150 tasks | 23.28 | 21.59 | 22.12 | 20.55 |
| N=40, 12 tasks | 2.71 | 2.53 | 2.47 | 2.38 |
| N=44, 4 tasks | 3.76 | 3.74 | 3.79 | 3.68 |

## From the profile and the issue's list

* The walk bound and its per-call set-up are about 85% of instructions (callgrind, N = 40).
* `GHC = 8192`: same words on samples, but the walk state limit starts to be hit and counters change.
* A rewrite of `wc_pass`: identical counters, no gain.
* Grid: a finished word of length <= 50 has z extent at most 8 and y at most 12. Partial walks can stray
  further, so a small grid still needs bounds handling. Not implemented.
* Any new cut that uses minimality (face test, Dehn cuts) removes words the baseline reports.
* Earlier work in the branches of srinjoysom11/-K-NOT_THEORY (their figures, not re-measured) found no
  large gain from obstacle BFS, Held-Karp walks, move ordering, a coupled bound or local cuts:
  `research/exact/dmon2/LEADS3.md`, `DMON2.md`, `lean42/N42_PLAN.md`.

## Not tried

* The endgame solver for few remaining steps.
* The plane rule without primeness ("Lemma M", `-onemax` in `dmon2/wip_K`): C++ only and unproved in Lean.
