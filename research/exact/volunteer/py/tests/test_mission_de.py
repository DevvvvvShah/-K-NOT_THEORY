"""Comprehensive tests for Mission D (perm_a, telemetry, stratified audits, offline verifier)
and Mission E Part 2 (Merkle-epoch compaction, sharded attestations, seen_runs dedup)."""
from __future__ import annotations

import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import unittest
from datetime import datetime, timezone
from pathlib import Path

from tests.util import NOW, TempDirCase
from volunteer import attest, audit, campaign as camp, epochs, transition
from volunteer.ledger import Ledger

SCRIPTS_DIR = Path(__file__).resolve().parents[2] / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))
import verify_paper_bundle as vpb  # noqa: E402

LEAN_CI = Path(__file__).resolve().parents[3] / "lean44" / "ci"


def compile_cert(test: unittest.TestCase, cert: Path, namespace: str, expect_ok: bool = True) -> None:
    """Compile a generated certificate with Lean (skips the test without lake)."""
    home_bin = Path.home() / ".elan" / "bin"
    env = dict(os.environ, PATH=f"{os.environ.get('PATH', '')}{os.pathsep}{home_bin}")
    lake = shutil.which("lake", path=env["PATH"])
    if lake is None:
        test.skipTest("lake not installed")
    run = lambda *args: subprocess.run([lake, *args], cwd=LEAN_CI, env=env, capture_output=True, text=True, timeout=600)
    built = run("build", "L42.RangePerm")
    test.assertEqual(built.returncode, 0, built.stdout + built.stderr)
    checked = cert.with_name(cert.stem + "Axioms.lean")
    names = ["range_cert_ok", "cover_complete", "all_tasks"]
    checked.write_text(cert.read_text("utf-8") + "".join(f"#print axioms {namespace}.{n}\n" for n in names), "utf-8")
    res = run("env", "lean", str(checked))
    out = res.stdout + res.stderr
    if not expect_ok:
        test.assertNotEqual(res.returncode, 0, out)
        return
    test.assertEqual(res.returncode, 0, out)
    for n in names:
        test.assertIn(f"'{namespace}.{n}'", out)
    test.assertNotIn("sorryAx", out)
    test.assertNotIn("ofReduceBool", out)  # what native_decide would leave

SHA_A = "a" * 64
SHA_B = "b" * 64
SHA_C = "c" * 64
COMMIT = "1" * 40


def _make_range_campaign(total_tasks: int = 1000, perm: str = "affine-phi-v1") -> camp.Campaign:
    return camp.Campaign(
        id="TEST-RANGE",
        N=48,
        P=0,
        M=16384,
        wu_size=4,
        targets=[{"name": "8_1", "L": 50}, {"name": "8_2", "L": 50}],
        quorum=2,
        range_quorum=1,  # these tests cover single-pass sealing
        audit_rate=0.05,
        audit_parts=2,
        ringer_rate=0.01,
        min_account_age_days=30,
        repo="chai314/-K-NOT_THEORY",
        ledger_branch="vol/ledger",
        open=True,
        mode="range",
        total_tasks=total_tasks,
        runner={
            "source_commit": COMMIT,
            "min_commit": COMMIT,
            "max_jobs": 20,
            "assignment_wus": 20,
            "deadline_hours": 6,
            "perm": perm,
            "check42": {
                "url": "https://github.com/chai314/-K-NOT_THEORY/releases/download/c42-1/c42-1",
                "sha256": SHA_A,
            },
            "u2rs": {
                "url": "https://github.com/chai314/-K-NOT_THEORY/releases/download/u2rs-1/u2rs-1",
                "sha256": SHA_B,
            },
        },
    )


def _make_att(result_bytes: bytes, fork: str = "alice/-K-NOT_THEORY", run_id: str = "1001", commit: str = COMMIT) -> list[dict]:
    digest = hashlib.sha256(result_bytes).hexdigest()
    return [{
        "verificationResult": {
            "statement": {"subject": [{"digest": {"sha256": digest}}]},
            "signature": {
                "certificate": {
                    "sourceRepositoryURI": f"https://github.com/{fork}",
                    "buildConfigURI": f"https://github.com/{fork}/.github/workflows/vol-run.yml@refs/heads/main",
                    "buildSignerURI": f"https://github.com/{fork}/.github/workflows/vol-run.yml@refs/heads/main",
                    "runnerEnvironment": "github-hosted",
                    "runInvocationURI": f"https://github.com/{fork}/actions/runs/{run_id}",
                    "sourceRepositoryDigest": commit,
                }
            },
        },
        "attestation": {"bundle": {"mediaType": "application/vnd.dev.sigstore.bundle+json", "run": run_id}},
    }]


class TestEpochs(TempDirCase):
    def test_merkle_root_and_proof_odd_leaf_promotion(self) -> None:
        rows = [{"lo": i, "hi": i + 1, "nodes": 10 + i} for i in range(5)]
        hashes = [epochs.leaf_hash(r) for r in rows]
        root, _ = epochs.merkle_root_and_proof(hashes)
        # Verify proof for every index including unpaired trailing leaf
        for idx, row in enumerate(rows):
            r2, proof = epochs.merkle_root_and_proof(hashes, proof_idx=idx)
            self.assertEqual(r2, root)
            self.assertTrue(epochs.verify_merkle_proof(row, proof, root))
        # Tampered row fails proof
        _, proof0 = epochs.merkle_root_and_proof(hashes, proof_idx=0)
        self.assertFalse(epochs.verify_merkle_proof({"lo": 0, "hi": 1, "nodes": 999}, proof0, root))
        # Odd leaf promotion must NOT duplicate trailing leaf
        dup_hashes = list(hashes) + [hashes[-1]]
        dup_root, _ = epochs.merkle_root_and_proof(dup_hashes)
        self.assertNotEqual(root, dup_root)

    def test_insert_interval_bisect(self) -> None:
        merged: list[list[int]] = []
        self.assertEqual(epochs.insert_interval_bisect(merged, 10, 20), 10)
        self.assertEqual(epochs.insert_interval_bisect(merged, 30, 40), 10)
        self.assertEqual(epochs.insert_interval_bisect(merged, 15, 35), 10)
        self.assertEqual(merged, [[10, 40]])
        self.assertEqual(epochs.insert_interval_bisect(merged, 12, 18), 0)
        self.assertEqual(epochs.subtract_from_total(50, merged), [[0, 10], [40, 50]])

    def test_seal_decide_verify_and_tamper_detection(self) -> None:
        c = _make_range_campaign(total_tasks=50)
        ldir = Path(self.tmp) / "ledger" / c.id
        ldir.mkdir(parents=True)
        # Write 11 rows; seal with epoch_size=4 -> 2 epochs (8 rows) + 3 active rows
        rows = [
            {
                "lo": i * 4, "hi": i * 4 + 4, "account": "alice" if i % 2 == 0 else "bob",
                "nodes": 1000 + i * 100, "elapsed_s": 10.0, "threads": 4, "core_s": 40.0,
                "check42_s": 1.2, "words_count": 2, "gw_calls": 50, "gw_dead": 20, "gw_states": 300,
                "u2rs_sha256": SHA_B, "check42_sha256": SHA_A, "words_sha256": SHA_C,
                "perm": "affine-phi-v1", "perm_a": attest.affine_multiplier(50),
            }
            for i in range(11)
        ]
        # Place 2 rows in legacy ranges.ndjson to verify migration
        (ldir / "ranges.ndjson").write_text("\n".join(json.dumps(r) for r in rows[:2]) + "\n", encoding="utf-8")
        (ldir / "active.ndjson").write_text("\n".join(json.dumps(r) for r in rows[2:]) + "\n", encoding="utf-8")

        sealed = epochs.seal_epoch_if_needed(ldir, epoch_size=4)
        self.assertEqual(len(sealed), 2)
        self.assertFalse((ldir / "ranges.ndjson").exists())
        self.assertEqual(len(epochs._read_ndjson(ldir / "active.ndjson")), 3)

        # Deterministic gzip: epoch file decompresses cleanly and hashes match
        total_leaves, head_sha, covered = epochs.verify_all_epochs(ldir)
        self.assertEqual(total_leaves, 11)
        self.assertEqual(head_sha, sealed[-1]["epoch_sha256"])
        self.assertEqual(covered, [[0, 44]])

        # decide_compacted agrees exactly with decide_ranges
        _, st_flat = transition.decide_ranges(c, rows, NOW)
        st_comp = epochs.decide_compacted(
            ldir,
            {"id": c.id, "total_tasks": 50, "open": True, "quorum": 2, "perm": "affine-phi-v1"},
            now=NOW,
        )
        self.assertEqual(st_comp["done"], st_flat["done"])
        self.assertEqual(st_comp["remaining"], st_flat["remaining"])
        self.assertEqual(st_comp["credit"], st_flat["credit"])
        self.assertEqual(st_comp["nodes"], st_flat["nodes"])
        self.assertEqual(st_comp["core_s"], st_flat["core_s"])
        self.assertEqual(st_comp["total_gw_calls"], 550)

        # Tamper with gzip file -> verify_all_epochs fails
        gz1 = ldir / "epochs" / "epoch-0001.ndjson.gz"
        orig = gz1.read_bytes()
        gz1.write_bytes(orig[:-1] + bytes([orig[-1] ^ 0xFF]))
        with self.assertRaises(AssertionError):
            epochs.verify_all_epochs(ldir)
        gz1.write_bytes(orig)

    def test_sharded_attestations_and_seen_runs_dedup(self) -> None:
        c = _make_range_campaign(total_tasks=100)
        ledger = Ledger(Path(self.tmp) / "ledger", c.id)
        pa = attest.affine_multiplier(100)
        result = {
            "v": 1, "mode": "range", "campaign": c.id, "assignment": "a" * 32,
            "fork": "alice/-K-NOT_THEORY", "run_id": "1001", "source_commit": COMMIT,
            "check42_sha256": SHA_A, "u2rs_sha256": SHA_B, "total_tasks": 100,
            "perm": "affine-phi-v1", "perm_a": pa,
            "telemetry": {"tasks": 20, "nodes": 5000, "core_s": 80.0, "vm_cv": 0.08, "mean_eff": 0.94},
            "ranges": [{
                "N": 48, "P": 0, "lo": 0, "hi": 20, "exit": 0,
                "nodes": 5000, "elapsed_s": 20.0, "threads": 4, "core_s": 80.0,
                "check42_s": 1.5, "gw_calls": 100, "gw_dead": 40, "gw_states": 600,
                "perm": "affine-phi-v1", "perm_a": pa, "runner_cpu": "AMD EPYC 7763",
                "words_count": 0, "words_sha256": SHA_C,
                "stderr": (
                    "RESULT n=48 lo=0 hi=20 total=100 target=8_1 ok=true\n"
                    "RESULT n=48 lo=0 hi=20 total=100 target=8_2 ok=true\n"
                ),
                "stdout": "",
            }],
        }
        rb = json.dumps(result).encode("utf-8")
        att = _make_att(rb)
        out1 = attest.collect(
            c, ledger, result_bytes=rb, attestation=att, fork="alice/-K-NOT_THEORY",
            run_id="1001", assignment="a" * 32, compare_status="identical", min_status="identical",
            assigned_wus=[], assigned_ranges=[(0, 20)], expected_campaign=c.id,
        )
        self.assertTrue(out1.accepted)
        self.assertEqual(out1.tasks_accepted, 20)
        self.assertEqual(out1.telemetry["core_s"], 80.0)
        self.assertEqual(out1.telemetry["vm_cv"], 0.08)

        # Sharded attestation exists
        bhash = attest.bundle_hash(att[0]["attestation"]["bundle"])
        self.assertTrue((ledger.dir / "attestations" / bhash[:2] / f"{bhash}.json").exists())
        self.assertTrue(ledger.has_attestation(bhash))

        # Seal epoch so active.ndjson is empty -> dedup MUST still work via seen_runs.ndjson!
        sealed = epochs.seal_epoch_if_needed(ledger.dir, epoch_size=1)
        self.assertEqual(len(sealed), 1)
        self.assertEqual(ledger.ranges(), [])
        out2 = attest.collect(
            c, ledger, result_bytes=rb, attestation=att, fork="alice/-K-NOT_THEORY",
            run_id="1001", assignment="a" * 32, compare_status="identical", min_status="identical",
            assigned_wus=[], assigned_ranges=[(0, 20)], expected_campaign=c.id,
        )
        self.assertTrue(out2.accepted)
        self.assertEqual(out2.tasks_accepted, 20)
        self.assertIn("idempotent", out2.reason)

    def test_perm_a_mismatch_rejected(self) -> None:
        c = _make_range_campaign(total_tasks=100)
        ledger = Ledger(Path(self.tmp) / "ledger", c.id)
        bad_a = attest.affine_multiplier(100) + 1
        result = {
            "v": 1, "mode": "range", "campaign": c.id, "assignment": "b" * 32,
            "fork": "alice/-K-NOT_THEORY", "run_id": "1002", "source_commit": COMMIT,
            "check42_sha256": SHA_A, "u2rs_sha256": SHA_B, "total_tasks": 100,
            "perm": "affine-phi-v1", "perm_a": bad_a, "ranges": [],
        }
        rb = json.dumps(result).encode("utf-8")
        out = attest.collect(
            c, ledger, result_bytes=rb, attestation=_make_att(rb, run_id="1002"),
            fork="alice/-K-NOT_THEORY", run_id="1002", assignment="b" * 32,
            compare_status="identical", min_status="identical",
            assigned_wus=[], assigned_ranges=[(0, 20)], expected_campaign=c.id,
        )
        self.assertFalse(out.accepted)
        self.assertIn("perm_a", out.reason)

    def test_other_permutation_than_the_campaigns_is_rejected(self) -> None:
        c = _make_range_campaign(total_tasks=100)
        ledger = Ledger(Path(self.tmp) / "ledger", c.id)
        result = {
            "v": 1, "mode": "range", "campaign": c.id, "assignment": "b" * 32,
            "fork": "alice/-K-NOT_THEORY", "run_id": "1003", "source_commit": COMMIT,
            "check42_sha256": SHA_A, "u2rs_sha256": SHA_B, "total_tasks": 100,
            "perm": "identity", "ranges": [],
        }
        rb = json.dumps(result).encode("utf-8")
        out = attest.collect(
            c, ledger, result_bytes=rb, attestation=_make_att(rb, run_id="1003"),
            fork="alice/-K-NOT_THEORY", run_id="1003", assignment="b" * 32,
            compare_status="identical", min_status="identical",
            assigned_wus=[], assigned_ranges=[(0, 20)], expected_campaign=c.id,
        )
        self.assertFalse(out.accepted)
        self.assertIn("is not the campaign's", out.reason)

    def test_stratified_audit_and_conflict(self) -> None:
        c = _make_range_campaign(total_tasks=1000)
        ledger = Ledger(Path(self.tmp) / "ledger", c.id)
        rows = [
            {"lo": i * 10, "hi": i * 10 + 10, "nodes": 1000 + i, "words_count": 1, "words_sha256": f"{i:064x}"}
            for i in range(30)
        ]
        # Inject one massive >3-sigma outlier
        rows[29]["nodes"] = 500000
        sample = audit.select_range_audit_sample(rows, rate=0.1, seed=42)
        strata = {s for s, _ in sample}
        self.assertIn("outlier", strata)
        self.assertIn("pps", strata)
        outlier_los = [r["lo"] for s, r in sample if s == "outlier"]
        self.assertIn(290, outlier_los)

        # Record matching audit
        rec_ok = audit.record_range_audit(
            c, ledger, rows[0], stratum="pps",
            audit_words_sha256=rows[0]["words_sha256"], audit_nodes=rows[0]["nodes"],
            audit_words_count=rows[0]["words_count"], audit_cpu="Intel Xeon", audit_run_id="99",
        )
        self.assertTrue(rec_ok["match"])
        self.assertEqual(len(ledger.conflicts()), 0)

        # Record mismatching audit -> writes conflict
        rec_bad = audit.record_range_audit(
            c, ledger, rows[1], stratum="pps",
            audit_words_sha256="f" * 64, audit_nodes=rows[1]["nodes"],
            audit_words_count=rows[1]["words_count"], audit_cpu="Intel Xeon", audit_run_id="100",
        )
        self.assertFalse(rec_bad["match"])
        self.assertEqual(len(ledger.conflicts()), 1)

    def test_verify_paper_bundle_and_lean_cert(self) -> None:
        c = _make_range_campaign(total_tasks=40)
        camp_path = Path(self.tmp) / "campaign.json"
        camp.save(c, camp_path)
        ldir = Path(self.tmp) / "ledger" / c.id
        ldir.mkdir(parents=True)
        pa = attest.affine_multiplier(40)
        rows = [
            {
                "lo": i * 10, "hi": i * 10 + 10, "account": "alice",
                "nodes": 2000, "elapsed_s": 5.0, "threads": 4, "core_s": 20.0,
                "words_count": 0, "words_sha256": SHA_C,
                "u2rs_sha256": SHA_B, "check42_sha256": SHA_A,
                "perm": "affine-phi-v1", "perm_a": pa,
            }
            for i in range(4)
        ]
        (ldir / "active.ndjson").write_text("\n".join(json.dumps(r) for r in rows) + "\n", encoding="utf-8")
        epochs.seal_epoch_if_needed(ldir, epoch_size=2)
        cert_out = Path(self.tmp) / "CertTEST_RANGE.lean"
        res = vpb.verify_bundle(ldir, camp_path, emit_cert=cert_out, lambda_sdc=1e-7)
        self.assertTrue(res["ok"])
        self.assertTrue(res["complete"])
        self.assertEqual(res["covered_tasks"], 40)
        self.assertEqual(res["perm_a"], pa)
        self.assertLess(res["quorum2_sdc_bound"], 1e-10)
        compile_cert(self, cert_out, "L42.CertTEST_RANGE")

    def test_lean_cert_with_a_gap_does_not_compile(self) -> None:
        cert = Path(self.tmp) / "CertGAP.lean"
        vpb.emit_lean_cert("GAP", 40, attest.affine_multiplier(40), [[0, 10], [11, 40]], cert)
        compile_cert(self, cert, "L42.CertGAP", expect_ok=False)


if __name__ == "__main__":
    unittest.main()
