# Agent & Engineering Conventions

## 1. Formal Verification & TCB Boundaries
- **Aeneas Kernel (`u2rs/src/{cfg,search,gw3,reducer}.rs`)**:
  - Must remain safe, loop-clean Rust: zero `unsafe`, zero `HashMap`, zero closures, zero `break`/`continue`/early returns inside kernel loops, fixed-size arrays/bitmasks only (see `research/exact/u2rs/AENEAS.md`).
  - Never modify these 4 files in a PR without re-running Aeneas and updating the Lean 4 proofs.
- **Lean 4 Proofs (`research/exact/lean44/` & `research/exact/u2rs/lean/`)**:
  - Zero `sorry`, zero `admit`, zero `native_decide` (`Lean.ofReduceBool`). Final theorems must print only `[propext, Classical.choice, Quot.sound]` under `#print axioms`.
  - **Shared `.lake` junction trap (Windows)**: `.wt-proofs/research/exact/lean44/ci/.lake` may be junction-linked to the root repo's `.lake`. Building `check42` on `main` can overwrite `L42.SP.State.olean`; rebuild `lake build L42.SP.Main` inside `.wt-proofs/research/exact/lean44/ci` if switching between `main` and `u2rs-proofs`.
  - Run at most **2 concurrent `lake` processes** on local Windows hosts (~1.3 GB RAM each).

## 2. Live-Fleet & Cloudflare D1 Rules
- **Never break running forks**:
  - Forks run `vol-run.yml` on `main` and upload `result.json` to `vol-collect.yml` on `main`.
  - Always maintain backwards compatibility when adding fields to `result.json`, `campaign.json`, `status.json`, or `/collected` payloads so in-flight 5-hour runs do not get rejected mid-sprint.
  - Whenever `u2rs/src/` or `L42Check.lean`/`Targets.lean` changes on `main`, trigger `vol-build.yml` immediately so `campaign.json` re-pins the new binary hashes.
- **D1 Free Tier (5M reads / 100k writes / 100k Worker requests per day, resets 00:00 UTC / 05:30 IST)**:
  - Keep `workflow_job` webhook unsubscribed / 200 no-op; never re-introduce per-part `progress` rows in range mode.
  - Every column added to `controller/schema.sql` MUST also have an idempotent `ALTER TABLE ... ADD COLUMN` inside `controller/infra/db.mjs` `ensureIndexes()` (and `ensureIndexes` must NOT mark `indexedDbs` cached if a non-duplicate-column D1 error occurs).
  - Always run `node research/exact/volunteer/controller/bundle.mjs` after editing any file under `controller/` so `dist/pandmonium-worker.mjs` never drifts.

## 3. Standard Verification Commands

```powershell
# 1. Controller unit tests (source ESM + pure libs)
node --test research/exact/volunteer/controller/lib/intervals.test.mjs research/exact/volunteer/controller/lib/velocity.test.mjs research/exact/volunteer/controller/worker.test.mjs

# 2. Controller bundled Worker tests
$env:BUNDLE='1'; node --test research/exact/volunteer/controller/worker.test.mjs

# 3. Rebuild & verify single-file bundle
node research/exact/volunteer/controller/bundle.mjs

# 4. Python volunteer unit tests (note -t top-level dir!)
python -m unittest discover -s research/exact/volunteer/py/tests -t research/exact/volunteer/py

# 5. Full automated Merge-Safety Gate (runs 1–4 + YAML contracts + D1 migration parity + TCB diff check)
python research/exact/volunteer/scripts/check_merge_safety.py
```

## 4. Git, Branch & Issue Hygiene
- **Never commit** scratch/local files: `aistudio*.txt`, `aitsudio*.txt`, `*.bundle`, `.wt-proofs/`, `.wrangler/`.
- **Branch naming**: `patch/<topic>` for staging/integration branches, `feat/<ticket>-<topic>` or `fix/<ticket>-<topic>` for issue PRs.
- **Issue & PR Definition of Done (DoD)**:
  - Every issue must specify: Priority (`P0`/`P1`/`P2`), Target Branch, Exact File Paths (and line anchors where applicable), Architectural Contract / Constraints, and objective verifiable Acceptance Criteria (exact test commands & expected outcomes).
  - Never merge to `main` without passing `check_merge_safety.py` and following `.agents/MERGE_SAFETY.md`.
