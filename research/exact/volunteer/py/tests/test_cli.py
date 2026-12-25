"""Tests of the command line (cli.py)."""
import contextlib
import io
import json
import os
import unittest
from pathlib import Path
from unittest import mock

from tests.util import SECRET, TEST_TARGETS, TempDirCase, make_campaign, make_part, make_result
from volunteer import campaign as camp
from volunteer.cli import main
from volunteer.ledger import Ledger


def run_cli(*argv, env=None):
    out, err = io.StringIO(), io.StringIO()
    with mock.patch.dict(os.environ, env or {}, clear=True), contextlib.redirect_stdout(out), \
            contextlib.redirect_stderr(err):
        code = main(list(argv))
    return code, out.getvalue(), err.getvalue()


class TestCli(TempDirCase):
    def setUp(self):
        super().setUp()
        self.c = make_campaign(M=4, wu_size=2)
        self.camp_file = self.tmp / "TEST-N24" / "campaign.json"
        camp.save(self.c, self.camp_file)
        self.ledger_root = self.tmp / "ledger"

    def test_campaign_pin_makes_one_campaign_per_length_with_a_target(self):
        pin_file = Path(__file__).resolve().parents[2] / "pins" / "rcfast.json"
        pin = json.loads(pin_file.read_text())
        fake = lambda kind: {"url": f"https://github.com/chai314/-K-NOT_THEORY/releases/download/{kind}-x/{kind}-x",
                             "sha256": "b" * 64}
        pin["by_n"]["54"] = {"u2rs": fake("u2rs"), "check42": fake("check42")}
        pin["by_n"]["56"] = {"u2rs": fake("u2rs"), "check42": fake("check42")}
        pin_file = self.tmp / "rcfast.json"
        pin_file.write_text(json.dumps(pin))
        pin_no_c42 = self.tmp / "rcfast-no-c42.json"
        pin_copy = json.loads(json.dumps(pin))
        pin_copy["runner"]["check42"] = {"url": None, "sha256": None}
        pin_no_c42.write_text(json.dumps(pin_copy))
        no_check42 = ["campaign-pin", "--pin", str(pin_no_c42), "--repo", "chai314/-K-NOT_THEORY", "--out", str(self.tmp / "no")]
        self.assertEqual(run_cli(*no_check42)[0], 1)   # a pin without check42 is refused
        out = self.tmp / "out"
        args = ["campaign-pin", "--pin", str(pin_file), "--repo", "chai314/-K-NOT_THEORY", "--out", str(out)]
        code, stdout, err = run_cli(*args)
        self.assertEqual(code, 0, err)
        res = json.loads(stdout)
        # the targets of length 54 give N = 52 something to search
        want = ["N36-rc", "N38-rc", "N40-rc", "N42-rc", "N44-rc", "N46-rc", "N48-rc", "N50-rc", "N52-rc", "N54-rc", "N56-rc"]
        self.assertEqual(res["queue"], ",".join(want))
        made = [camp.load(out / cid / "campaign.json") for cid in want]
        self.assertEqual(len({c.runner["u2rs"]["sha256"] for c in made}), 2)   # N = 54 has its own binaries
        # the shared checker knows targets up to 54; only the campaign with its own checker lists longer ones
        self.assertEqual({c.N: max(t["L"] for t in c.targets) <= 54 for c in made}[52], True)
        self.assertEqual(max(t["L"] for t in made[-1].targets), 58)
        self.assertEqual([c.N for c in made], list(range(36, 57, 2)))
        self.assertTrue(all(c.P == 1 and c.mode == "range" and c.runner["preset"] == "rcFast" for c in made))
        # up to N = 46 the split is 10, about 22k tasks; above it the preset's 12
        self.assertEqual({c.N: c.runner.get("split") for c in made},
                         {36: None, 38: None, 40: 10, 42: 10, 44: 10, 46: 10, 48: None, 50: None, 52: None, 54: 13, 56: 14})
        # a second run changes nothing
        self.assertEqual(json.loads(run_cli(*args)[1])["made"], [])
        # a campaign on another binary is refused, and nothing else is written
        old = camp.load(out / "N36-rc" / "campaign.json")
        old.runner["source_commit"] = "d" * 40
        camp.save(old, out / "N36-rc" / "campaign.json")
        (out / "N38-rc" / "campaign.json").unlink()
        self.assertEqual(run_cli(*args)[0], 1)
        self.assertFalse((out / "N38-rc" / "campaign.json").exists())

    def test_campaign_new_writes_file_with_runner_block(self):
        lean = self.tmp / "Targets.lean"
        lean.write_text('def targets : List Target := [\n  ⟨"4_1", 30, x⟩, ⟨"3_1", 24, y⟩,\n  ⟨"5_1", 34, z⟩, ⟨"8_20", 44, w⟩ ]\ndef rcMain := 0\n')
        out_dir = self.tmp / "out"
        args = ["campaign-new", "--id", "NEW-1", "--N", "24", "--wu-size", "1", "--targets", str(lean),
                "--repo", "o/r", "--out", str(out_dir)]
        code, out, _ = run_cli(*args, "--source-commit", "d" * 40)
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(out)["runner"], True)
        c = camp.load(out_dir / "NEW-1" / "campaign.json")
        self.assertEqual(c.targets, TEST_TARGETS)
        self.assertEqual((c.runner["min_commit"], c.runner["assignment_wus"]), ("d" * 40, 8))
        self.assertIsNone(c.engine)
        self.assertNotIn("engine", json.loads((out_dir / "NEW-1" / "campaign.json").read_text()))
        self.assertEqual(run_cli(*args)[0], 1)   # exists already

    def test_campaign_update_moves_min_commit_and_drops_a_stale_pin(self):
        url = "https://github.com/owner/repo/releases/download/t/f"
        code, _, err = run_cli("campaign-update", "--campaign", str(self.camp_file), "--min-commit", "b" * 40)
        self.assertEqual(code, 1, err)   # no runner block yet
        code, _, err = run_cli("campaign-update", "--campaign", str(self.camp_file), "--source-commit", "d" * 40,
                               "--check42-url", url, "--check42-sha256", "e" * 64)
        self.assertEqual(code, 0, err)
        r = camp.load(self.camp_file).runner
        self.assertEqual((r["min_commit"], r["check42"]["url"], r["assignment_wus"]), ("d" * 40, url, 8))
        self.assertEqual(run_cli("campaign-update", "--campaign", str(self.camp_file), "--min-commit", "b" * 40)[0], 0)
        r = camp.load(self.camp_file).runner
        self.assertEqual((r["min_commit"], r["source_commit"], "check42" in r), ("b" * 40, "d" * 40, True))
        self.assertEqual(run_cli("campaign-update", "--campaign", str(self.camp_file), "--source-commit", "c" * 40, "--open", "no")[0], 0)
        c = camp.load(self.camp_file)
        self.assertEqual(("check42" in c.runner, c.open), (False, False))
        self.assertEqual(run_cli("campaign-update", "--campaign", str(self.camp_file), "--min-commit", "XYZ")[0], 1)

    def test_transition_writes_state_and_status(self):
        Ledger(self.ledger_root, self.c.id).append_result(make_result(self.c, "alice", 0))
        code, out, _ = run_cli("transition", "--campaign", str(self.camp_file), "--ledger", str(self.ledger_root))
        self.assertEqual(code, 0)
        ledger = Ledger(self.ledger_root, self.c.id)
        self.assertEqual(ledger.read_state()["wus"][0]["status"], "need")
        self.assertEqual(json.loads(out)["need1"], [[0, "alice"]])

    def test_audit_queue_needs_secret_and_prints_parts(self):
        code, _, _ = run_cli("audit-queue", "--campaign", str(self.camp_file), "--ledger", str(self.ledger_root), env={})
        self.assertEqual(code, 2)
        code2, out, _ = run_cli("audit-queue", "--campaign", str(self.camp_file), "--ledger", str(self.ledger_root),
                                env={"VOL_SECRET": SECRET})
        self.assertEqual(code2, 0)
        from volunteer.secrets_ import is_ringer
        expected = [R for R in range(self.c.M) if is_ringer(SECRET, self.c.id, R, self.c.ringer_rate)]
        self.assertEqual([int(x) for x in out.split()], expected)

    def test_audit_record_writes_trusted(self):
        part = make_part(self.c, 2)
        stdout, stderr = self.tmp / "o.txt", self.tmp / "e.txt"
        stdout.write_text(part.stdout, encoding="utf-8", newline="\n")
        stderr.write_text(part.stderr, encoding="utf-8", newline="\n")
        code, _, _ = run_cli("audit-record", "--campaign", str(self.camp_file), "--ledger", str(self.ledger_root),
                             "--R", "2", "--stdout", str(stdout), "--stderr", str(stderr), "--exit", "0",
                             "--run-id", "42", env={"VOL_SECRET": SECRET})
        self.assertEqual(code, 0)
        from volunteer.secrets_ import is_ringer
        ledger = Ledger(self.ledger_root, self.c.id)
        if is_ringer(SECRET, self.c.id, 2, self.c.ringer_rate):
            self.assertEqual(len(ledger.ringers()), 1)
            self.assertEqual(ledger.trusted(), {})
        else:
            self.assertEqual(ledger.trusted(), {2: part.canon()})


if __name__ == "__main__":
    unittest.main()
