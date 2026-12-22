# Merge-to-`main` Safety Protocol

Because volunteer GitHub Actions forks (`chai314`, `theoryknot69`, `Hrishikesh1104`, `DevvvvvShah`, etc.) auto-sync from `origin/main` and run 5-hour attested sprints against pinned binaries on `vol/ledger`, **every merge from a `patch/*` branch into `main` must pass this two-part gate**.

---

## Part 1 — Automated Verification Gate (`check_merge_safety.py` & `patch-safety.yml`)

Run locally before opening or merging a PR (also enforced automatically by `.github/workflows/patch-safety.yml`):

```powershell
python research/exact/volunteer/scripts/check_merge_safety.py --base origin/main
```

The gate verifies:
1. **Controller ESM + Pure Lib Tests**: `intervals.test.mjs`, `velocity.test.mjs`, `worker.test.mjs` all pass.
2. **Bundled Worker Parity**: `node bundle.mjs` produces zero diff on `dist/pandmonium-worker.mjs`, and `BUNDLE=1 node --test worker.test.mjs` passes 100%.
3. **Python Ledger / Attestation / Epoch Tests**: `python -m unittest discover -s research/exact/volunteer/py/tests -t research/exact/volunteer/py` passes 100%.
4. **Workflow YAML & Input Contracts**: All `.github/workflows/vol-*.yml` parse cleanly and retain required `workflow_dispatch` inputs (`vol-run.yml`: `campaign`, `assignment`, `wus`; `vol-collect.yml`: `campaign`, `fork`, `run_id`, `assignment`, `wus`).
5. **D1 Auto-Migration Parity**: Every column added in `controller/schema.sql` (`forks`, `assignments`) is covered by an idempotent `ALTER TABLE ... ADD COLUMN` in `controller/infra/db.mjs` `ensureIndexes()`.
6. **TCB & Live-Fleet Impact Report**: Detects whether `u2rs/src/` (kernel vs. driver), `lean44/L42*`, `controller/`, or `vol-*.yml` changed relative to `--base`, and prints the exact post-merge rollout actions required.

---

## Part 2 — Live-Fleet Rollout Checklist (When Merging to `main`)

1. **Check Active Sprints**: Open `/admin` and verify whether any forks are mid-sprint (or wait for a quiet window / pause scheduler briefly if changing `result.json` required fields).
   - *Backwards-compatibility rule*: Make any newly required `result.json` fields optional/fallback-safe in `attest.py` for 1 sprint if forks are already running older `vol-run.yml`!
2. **Merge PR into `main`** (squash or fast-forward; never force-push `main`, which breaks fork `merge-upstream`).
3. **If `u2rs/src/`, `L42Check.lean`, or `L42/Targets.lean` changed**:
   - Immediately trigger `.github/workflows/vol-build.yml` on `main` and wait for it to finish green so `u2rs` + `check42` SHA-256 hashes and `min_commit` are re-pinned on `origin/vol/ledger`.
   - Verify `origin/vol/ledger:research/exact/volunteer/campaigns/N48/campaign.json` still has `mode: "range"`, `open: true`, `P: 0`, `total_tasks: 349447`, and 44 targets.
4. **If `research/exact/volunteer/controller/` changed**:
   - Deploy via `npx wrangler deploy` from `research/exact/volunteer/controller/`.
   - Hit `/status` and `/admin` Self-Check to confirm `ensureIndexes()` migrated cleanly with zero D1 errors.
5. **Verify Fork Fast-Forward Readiness**:
   - Confirm external forks are `ahead=0` relative to `origin/main` so the controller's automatic `merge-upstream` succeeds on the next schedule pass.
