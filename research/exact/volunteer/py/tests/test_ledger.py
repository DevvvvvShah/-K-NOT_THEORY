"""Tests of ledger.py."""
import json
import unittest

from tests.util import TempDirCase
from volunteer.ledger import Ledger


class TestLedger(TempDirCase):
    def setUp(self):
        super().setUp()
        self.L = Ledger(self.tmp / "ledger", "TEST-N24")

    def test_results_append_and_read(self):
        self.assertEqual(self.L.results(), [])
        self.L.append_result({"wu": 0, "account": "alice"})
        self.L.append_result({"wu": 1, "account": "bob"})
        self.assertEqual([r["account"] for r in self.L.results()], ["alice", "bob"])
        line = (self.tmp / "ledger" / "TEST-N24" / "results.ndjson").read_text().splitlines()[0]
        self.assertEqual(line, json.dumps({"wu": 0, "account": "alice"}, sort_keys=True, separators=(",", ":")))

    def test_trusted_last_line_wins(self):
        self.L.append_trusted(3, "aa", "run1")
        self.L.append_trusted(3, "bb", "run2")
        self.assertEqual(self.L.trusted(), {3: "bb"})

    def test_ringers_set_and_read(self):
        self.assertEqual(self.L.ringers(), {})
        self.L.set_ringer("h1", "c1")
        self.L.set_ringer("h2", "c2")
        self.assertEqual(self.L.ringers(), {"h1": "c1", "h2": "c2"})

    def test_blob_round_trip_and_reproducible(self):
        p1 = self.L.write_blob(0, "Alice", {"a": 1})
        first = p1.read_bytes()
        self.L.write_blob(0, "alice", {"a": 1})
        self.assertEqual(first, p1.read_bytes())
        self.assertEqual(self.L.read_blob(0, "alice"), {"a": 1})
        self.assertTrue(p1.as_posix().endswith("blobs/0/alice.json.gz"))

    def test_bad_account_names_raise(self):
        for bad in ("bad_name", "bad name", "", "x" * 40):
            with self.assertRaises(ValueError, msg=bad):
                self.L.write_blob(0, bad, {})

    def test_state_none_until_written(self):
        self.assertIsNone(self.L.read_state())
        self.L.write_state({"wus": [], "struck": {}})
        self.assertEqual(self.L.read_state(), {"wus": [], "struck": {}})
        self.L.write_status({"campaign": "TEST-N24"})
        self.assertTrue((self.tmp / "ledger" / "TEST-N24" / "status.json").exists())


if __name__ == "__main__":
    unittest.main()
