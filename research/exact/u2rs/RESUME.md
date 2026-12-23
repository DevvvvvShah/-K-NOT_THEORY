# Resuming the code proof

1. Branch `claude/issues` of `srinjoysom11/-K-NOT_THEORY` holds the last checked state. Read `PROOF_STATUS.md`,
   then `lean/U2rs/Proofs/Refine/PROGRESS.md`.
2. In progress: `claude/uproof-wire3` (deployed campaign flags: walk_hi 31, then the plane rules, tau, N = 50).
3. Set-up of a fresh worktree: copy `u2rs/lean/.lake` and `lean44/ci/.lake` from a built one.
4. Tools: `tools/leanfast/lf.py` (`sweep`, `check File decl -g`, `verify --one`). `lake build U2rs` builds every
   proof file; it takes many minutes on 4 cores, so build single modules while working.
