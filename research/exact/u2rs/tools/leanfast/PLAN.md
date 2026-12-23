# lf.py improvements: plan and tests

Status: **changes 0 to 6 are implemented** in `lf.py`; `test_lf.py` passes 13/13 (the old tool passed 5 of 12 and the
new `stop` test was not run on it). Both holes below were reproduced by T5 and T6 before being fixed. A third was found:
`sweep` skipped an up-to-date file that contained `sorry`.
**Still open:** T11 on the real tree (serial against `-j 3`, with times). Until then keep `-j` and `--cache` opt-in.
T9 samples process counts on files that check in under a second, so it is a weak test of the slot limit.

## The one rule
`lf.py` may be slow, noisy or wrong in the direction "not OK". It must **never report OK, or skip a file, when a real
`lake build` would fail**. `lake build` plus the axiom check stays the gate for anything merged.

## Existing holes (found by reading the code; reproduce with a test first)
1. `ready` takes every module outside `Proofs/` (`Funs`, `Types`, ...) from its built `.olean` **without any staleness
   check**. After regenerating the translation without rebuilding, checks run against the old code and can pass.
2. Freshness is by file time. An `.olean` copied from another worktree (`cp -a`, which our guards recommend) can be
   newer than a source it was not built from; `sweep` then skips that file as fresh.

Work merged so far is not affected: each merge was checked with `lake build`.

## Changes, in this order (all in `lf.py`)
| # | Change | How | Safety |
|---|---|---|---|
| 0 | `test_lf.py` | tiny Lean project (no Mathlib): `Defs.lean` outside `Proofs/`, proofs `A <- B <- C` and a leaf `D`; built in a temp dir, `--root` points at it | tests for holes 1 and 2 must fail before change 1 |
| 1 | Content-based freshness | a built `.olean` counts only if Lake agrees it is up to date (`lake build --no-build <module>`; confirm its exit codes first), for every module including non-`Proofs` ones | stale means "stop, build this", never "use it" |
| 2 | Separate scratch dirs | stubs and checks write to different directories (today both write `work/src/<file>`) | needed before anything runs in parallel |
| 3 | `sweep -j N` | parent stubs serially, **releases its slot**, then runs child processes `lf.py file X`, each taking its own slot | processes, not threads: the slot list is per process, so threads would share one slot |
| 4 | Memory guard | default `-j 3`; a file whose last peak was over 2 GB runs alone; `CRASH`, `MEMORY`, `TIMEOUT` rerun once, serially | a child with no result counts as failed |
| 5 | Pass cache (`--cache`) | store only `OK`; key = toolchain, lakefile, manifest, `lean44/ci` sources, all non-`Proofs` sources, the file, and the **full text** of every transitive import | conservative: a change in a base file rechecks everything above it; skipped files print `CACHED`, not `OK` |
| 6 | Messages | `[i/N, elapsed]` per file; `verify` first says how many imports are stale | information only, changes no result |

`verify` keeps its build and axiom check unchanged. Splitting `WsGen.lean` (in `gwframes.py`) is a separate change.

## Tests that must pass
"Not OK" means a non-`OK` line **and** exit code 1.

| Test | Setup | Required result |
|---|---|---|
| T1 broken proof | wrong tactic in `B` | not OK, serial and `-j 3` |
| T2 broken statement | type error in `A`'s statement | `A` fails, `B`, `C` listed as not checked, exit 1 |
| T3 cheats | `sorry`, `admit`, `sorryAx` in a proof; `native_decide` under `verify` | not OK |
| T4 dead child | timeout, tiny `--mem`, `kill -9` of a child | not OK; other files still reported |
| T5 stale translation | edit `Defs` so that `B` breaks, do not rebuild | never OK for `B` (hole 1) |
| T6 copied build | newer `.olean` built from other source | never skipped as fresh (hole 2) |
| T7 cache | pass all, then edit: a base file, a leaf, `Defs`, the toolchain file | exactly the dependents are rechecked; a failure is never cached; a damaged cache means recheck |
| T8 parallel = serial | 20 runs of `-j 3` with random failures injected | same set of results as serial every time |
| T9 concurrency | two sweeps in one worktree; a sweep beside `verify` | no deadlock, never more than `LF_SLOTS` `lean` processes, same results |
| T10 agreement with Lake | on the real tree, inject 10 mutations (statement, proof, definition, import) | every module `lake build` rejects is not OK or listed as not checked |
| T11 real tree | `sweep -j 3` against serial `sweep` on a clean checkout | identical results; record both times and peak memory |

## Rollout
New behaviour stays behind `-j` and `--cache` (defaults: serial, no cache) until T1 to T11 pass. Change 1 is a fix
and applies at once. Then make `-j 3` the default; keep the cache opt-in until it has been used on one item without a
disagreement with `lake build`.
