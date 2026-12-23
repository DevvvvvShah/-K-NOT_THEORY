# Resuming the rcFast code proof (note written 2026-12-23)

All work is on `srinjoysom11/-K-NOT_THEORY`. Start from `claude/issues` (= `claude/ship-fast`), read
`PROOF_STATUS.md`, then this file.

## Branches still being worked (each has a PROGRESS.md in its proof folder once it has one)
| branch | task | folder |
|---|---|---|
| claude/uproof-walkfinish | discharge `TableHyps` (last step to remove `WalkFinish`) | Proofs/WalkFinish |
| claude/uproof-travel | -aotc -aotp -pre1 -ax1d -tour -hk code proofs | Proofs/Travel |
| claude/uproof-red | -gwsel/-gwk selection, then the -reduce leaf reducer | Proofs/Select, Proofs/Red |
Merge each into `claude/ship-fast` after `lake build` and `#print axioms` on its top theorems.

## Merged and checked
-lib, -face, -crank, -cycleaf, -prime, -stair, -plane4, -tau 1, -tauz, -tauax (node/leaf level lemmas).

## Then: wiring (not started)
One theorem for the rcFast options: thread the new lemmas through Update2, Main, Refine/* (they assume the
default options via `Campaign`), N other than 48, walk_hi = N/2+6, and the copied MathPath definitions
(`OuterRulesP` checked in a scratch file only, `Plane4OK` unchecked). Each agent report lists the side conditions
its lemmas need (e.g. `224 <= obs.length` for -lib).

## Tools
`tools/leanfast/lf.py sweep` (all errors in one pass), `check File decl -g` (seconds), `verify --one`.
At most two `lake build`s at once on a 4-core, 15 GB machine.
