#!/usr/bin/env python3
"""
check_merge_safety.py — Automated pre-merge safety gate for merging patch branches into `main`.

Verifies:
  1. Controller pure lib + ESM worker tests (`node --test`)
  2. Controller bundle freshness (`bundle.mjs` -> zero diff on `dist/pandmonium-worker.mjs`)
     and bundled Worker tests (`BUNDLE=1 node --test worker.test.mjs`)
  3. Python volunteer unit tests (`unittest discover`)
  4. GitHub Actions workflow YAML validity & required `workflow_dispatch` input contracts
  5. D1 auto-migration parity (`schema.sql` new columns vs `infra/db.mjs` `ensureIndexes`)
  6. Live-fleet & TCB diff advisory relative to `--base` (default `origin/main`)

Exit code 0 = safe to merge (subject to Part 2 rollout steps in `.agents/MERGE_SAFETY.md`).
Exit code 1 = gate failed; do NOT merge to `main`.
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
CTRL = ROOT / "research" / "exact" / "volunteer" / "controller"
PY_DIR = ROOT / "research" / "exact" / "volunteer" / "py"
WF_DIR = ROOT / ".github" / "workflows"

AENEAS_KERNEL_FILES = {
    "research/exact/u2rs/src/cfg.rs",
    "research/exact/u2rs/src/search.rs",
    "research/exact/u2rs/src/gw3.rs",
    "research/exact/u2rs/src/reducer.rs",
}


def run(cmd: list[str], cwd: Path = ROOT, env: dict[str, str] | None = None, label: str = "") -> bool:
    print(f"\n==> {label or ' '.join(cmd)}")
    proc = subprocess.run(cmd, cwd=str(cwd), env=env)
    if proc.returncode != 0:
        print(f"[FAIL] {label or cmd[0]} exited with code {proc.returncode}")
        return False
    print(f"[PASS] {label or cmd[0]}")
    return True


def check_workflows() -> bool:
    print("\n==> Checking .github/workflows/vol-*.yml syntax & dispatch contracts")
    try:
        import yaml  # type: ignore
    except ImportError:
        yaml = None

    required_inputs = {
        "vol-run.yml": {"campaign", "assignment", "wus"},
        "vol-collect.yml": {"campaign", "fork", "run_id", "assignment", "wus"},
    }
    ok = True
    for wf in sorted(WF_DIR.glob("vol-*.yml")):
        text = wf.read_text(encoding="utf-8")
        if yaml is not None:
            try:
                data = yaml.safe_load(text)
            except Exception as exc:
                print(f"[FAIL] {wf.name}: YAML parse error: {exc}")
                ok = False
                continue
            on_block = data.get("on") or data.get(True) or {}
            if wf.name in required_inputs:
                wd = (on_block.get("workflow_dispatch") or {}) if isinstance(on_block, dict) else {}
                inputs = set((wd.get("inputs") or {}).keys())
                missing = required_inputs[wf.name] - inputs
                if missing:
                    print(f"[FAIL] {wf.name}: missing required workflow_dispatch inputs: {sorted(missing)}")
                    ok = False
        else:
            if wf.name in required_inputs:
                for inp in sorted(required_inputs[wf.name]):
                    if not re.search(rf"^\s+{re.escape(inp)}:\s*$", text, re.MULTILINE):
                        print(f"[FAIL] {wf.name}: missing required input `{inp}`")
                        ok = False
    if ok:
        print("[PASS] Workflow YAML & dispatch input contracts")
    return ok


def check_d1_migrations() -> bool:
    print("\n==> Checking D1 schema.sql <-> infra/db.mjs auto-migration parity")
    schema_text = (CTRL / "schema.sql").read_text(encoding="utf-8")
    db_text = (CTRL / "infra" / "db.mjs").read_text(encoding="utf-8")

    # Columns introduced post-initial-schema that must exist in ensureIndexes() ALTER TABLEs
    expected_alters = [
        ("forks", "ewma_campaign"),
        ("forks", "ewma_tasks_ch"),
        ("forks", "ewma_mnodes_cs"),
        ("forks", "ewma_cv"),
        ("forks", "ewma_eff"),
        ("forks", "ewma_samples"),
        ("assignments", "vms_done"),
        ("assignments", "tasks_done"),
        ("assignments", "nodes_done"),
        ("assignments", "cpu_secs"),
    ]
    # db.mjs also adds columns in a loop: for (const col of ['name TYPE', ..]) { ALTER TABLE t ADD COLUMN ${col} }
    looped = {
        (table.lower(), item.split()[0].lower())
        for items, table in re.findall(
            r"for \(const col of \[([^\]]*)\]\)\s*\{\s*try\s*\{[^}]*?ALTER TABLE (\w+) ADD COLUMN \$\{col\}", db_text)
        for item in re.findall(r"'([^']+)'", items)
    }
    ok = True
    for table, col in expected_alters:
        if col in schema_text:
            pat = rf"ALTER\s+TABLE\s+{table}\s+ADD\s+COLUMN\s+{col}\b"
            if (table, col) not in looped and not re.search(pat, db_text, re.IGNORECASE):
                print(f"[FAIL] Column `{table}.{col}` is in schema.sql but missing ALTER TABLE in infra/db.mjs")
                ok = False
    if ok:
        print("[PASS] D1 auto-migration parity")
    return ok


def check_bundle_freshness() -> bool:
    dist_path = CTRL / "dist" / "pandmonium-worker.mjs"
    before = dist_path.read_bytes() if dist_path.exists() else b""
    if not run(["node", str(CTRL / "bundle.mjs")], label="Rebuild dist/pandmonium-worker.mjs"):
        return False
    after = dist_path.read_bytes() if dist_path.exists() else b""
    if before != after:
        print("[FAIL] dist/pandmonium-worker.mjs was out of date! Commit the rebuilt bundle.")
        return False
    print("[PASS] dist/pandmonium-worker.mjs is up to date")
    return True


def print_diff_advisory(base: str) -> bool:
    print(f"\n==> Live-fleet & TCB diff advisory vs `{base}`")
    proc = subprocess.run(
        ["git", "diff", "--name-only", f"{base}...HEAD"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        print(f"[WARN] Could not diff against `{base}` ({proc.stderr.strip()}); skipping advisory.")
        return True
    changed = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    if not changed:
        print("No committed diff vs base.")
        return True

    kernel_touched = [f for f in changed if f in AENEAS_KERNEL_FILES]
    if kernel_touched:
        print(f"[FAIL] Aeneas-verified kernel files modified without explicit override: {kernel_touched}")
        return False

    needs_build = any(
        f.startswith("research/exact/u2rs/src/")
        or f.startswith("research/exact/lean44/L42")
        or f == "research/exact/u2rs/Cargo.toml"
        for f in changed
    )
    needs_deploy = any(f.startswith("research/exact/volunteer/controller/") for f in changed)
    needs_ledger_care = any(
        f.startswith("research/exact/volunteer/py/") or f.startswith(".github/workflows/vol-")
        for f in changed
    )
    print(f"  Changed files vs {base}: {len(changed)}")
    if needs_build:
        print("  [ACTION ON MERGE] Trigger `.github/workflows/vol-build.yml` on `main` to rebuild & re-pin binaries on `vol/ledger`.")
    if needs_deploy:
        print("  [ACTION ON MERGE] Run `npx wrangler deploy` in `research/exact/volunteer/controller/`.")
    if needs_ledger_care:
        print("  [ACTION ON MERGE] Verify in-flight forks' `result.json` remains backwards-compatible with `attest.py` & `vol-collect.yml`.")
    return True


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", default="origin/main", help="Git ref to diff against for TCB/rollout advisory")
    args = ap.parse_args()

    ok = True
    ok &= run(
        [
            "node",
            "--test",
            str(CTRL / "lib" / "intervals.test.mjs"),
            str(CTRL / "lib" / "velocity.test.mjs"),
            str(CTRL / "worker.test.mjs"),
        ],
        label="Controller ESM & pure lib tests",
    )
    ok &= check_bundle_freshness()
    env_bundle = dict(os.environ, BUNDLE="1")
    ok &= run(
        ["node", "--test", str(CTRL / "worker.test.mjs")],
        env=env_bundle,
        label="Controller bundled Worker tests (BUNDLE=1)",
    )
    env_py = dict(os.environ, PYTHONPATH=str(PY_DIR))
    if os.name == "nt":
        py_mods = [
            f"tests.{p.stem}"
            for p in sorted((PY_DIR / "tests").glob("test_*.py"))
            if p.stem != "test_workflows"
        ]
        ok &= run(
            [sys.executable, "-m", "unittest", *py_mods],
            env=env_py,
            label="Python volunteer unit tests (Windows pure subset)",
        )
    else:
        ok &= run(
            [sys.executable, "-m", "unittest", "discover", "-s", str(PY_DIR / "tests"), "-t", str(PY_DIR)],
            env=env_py,
            label="Python volunteer unit tests (full suite)",
        )
    ok &= check_workflows()
    ok &= check_d1_migrations()
    ok &= print_diff_advisory(args.base)

    print("\n" + ("=== MERGE SAFETY GATE: PASS ===" if ok else "=== MERGE SAFETY GATE: FAIL ==="))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
