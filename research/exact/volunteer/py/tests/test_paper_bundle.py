"""verify_paper_bundle.py and paper_tables.py on a SYNTHETIC small-N bundle made from real u2rs and
check42 output (see scripts/make_synthetic_ledger.py). Skipped without the two binaries or zstd; set
U2RS and CHECK42 to use binaries from elsewhere."""
from __future__ import annotations

import json
import os
import shutil
import sys
import unittest
from pathlib import Path

from tests.util import TempDirCase

VOL = Path(__file__).resolve().parents[2]
if str(VOL / "scripts") not in sys.path:
    sys.path.insert(0, str(VOL / "scripts"))
import make_synthetic_ledger  # noqa: E402
import paper_tables  # noqa: E402
import verify_paper_bundle as vpb  # noqa: E402

U2RS = Path(os.environ.get("U2RS") or VOL.parent / "u2rs/target/release/u2rs")
CHECK42 = Path(os.environ.get("CHECK42") or VOL.parent / "lean44/ci/.lake/build/bin/check42")


@unittest.skipUnless(U2RS.is_file() and CHECK42.is_file() and shutil.which("zstd"),
                     "needs built u2rs and check42, and zstd")
class SyntheticBundleTest(TempDirCase):
    def setUp(self) -> None:
        super().setUp()
        info = make_synthetic_ledger.make(self.tmp / "syn", U2RS, CHECK42, n=24, chunks=5, epoch_size=2)
        self.ledger = Path(info["ledger_dir"])
        self.campaign = Path(info["campaign_json"])
        self.archives = Path(info["archives"])

    def verify(self, **kw):
        return vpb.verify_bundle(self.ledger, self.campaign, words_archive_dir=self.archives, **kw)

    def test_verify_rerun_and_tables(self) -> None:
        res = self.verify(check42=CHECK42)
        self.assertEqual(res["errors"], [])
        self.assertTrue(res["complete"])
        self.assertIsNone(res["hypergeometric_min_k_1e6"])  # no audit ran
        w = res["words"]
        self.assertEqual((w["epochs_checked"], w["rows_checked"], w["rows_unchecked"]), (2, 4, 1))
        self.assertTrue(w["check42_matches_pin"])
        self.assertGreater(w["words_checked"], 0)
        status = json.loads((self.ledger / "status.json").read_text("utf-8"))
        out = self.tmp / "figs"
        argv, sys.argv = sys.argv, ["paper_tables", "--ledger-dir", str(self.ledger), "--out", str(out)]
        try:
            paper_tables.main()
        finally:
            sys.argv = argv
        summary = (out / "summary.tex").read_text("utf-8")
        self.assertIn(f"{status['done']} of {status['total_tasks']}", summary)
        self.assertIn(r"\addplot", (out / "scaling.tex").read_text("utf-8"))

    def test_missing_or_tampered_archive(self) -> None:
        first = self.archives / "epoch-0001-words.bin.zst"
        second = self.archives / "epoch-0002-words.bin.zst"
        first.write_bytes(second.read_bytes())
        second.unlink()
        errors = self.verify()["errors"]
        self.assertTrue(any("epoch 1: words archive hash mismatch" in e for e in errors), errors)
        self.assertTrue(any("epoch 2" in e and "missing" in e for e in errors), errors)

    def test_failed_separation_is_reported(self) -> None:
        targets = json.loads(self.campaign.read_text("utf-8"))["targets"]
        fake = self.tmp / "check42-fake"
        fake.write_text("#!/bin/sh\ncat\n" + "".join(
            f"echo 'RESULT n=24 lo=0 hi=1 total=1 target={t['name']} ok=false' >&2\n"
            for t in targets if 24 < t["L"]))
        fake.chmod(0o755)
        res = self.verify(check42=fake)
        self.assertFalse(res["ok"])
        self.assertTrue(any("separation FAILS" in e for e in res["errors"]), res["errors"])
        self.assertFalse(res["words"]["check42_matches_pin"])


if __name__ == "__main__":
    unittest.main()
