"""range_quorum = 2: confirmation by exact ends or by additive sums, sealing, status, credit, attest."""
import hashlib
import json
import unittest
import zipfile

from tests.test_mission_de import _make_att, _make_range_campaign, COMMIT, SHA_A, SHA_B
from tests.util import NOW, TempDirCase
from volunteer import attest, campaign as camp, epochs, quorum, transition, words_archive
from volunteer.ledger import Ledger


def word(t):
    return "".join("ewnsud"[(t // 6 ** i) % 6] for i in range(8))


def row(owner, lo, hi, *, sums=True, nodes_off=0, drop=()):
    ws = sorted(word(t) for t in range(lo, hi) if t % 5 == 0 and t not in drop)
    r = {"account": owner, "lo": lo, "hi": hi, "words_sha256": words_archive.words_sha256(ws),
         "words_count": len(ws), "nodes": sum(t % 7 + 1 for t in range(lo, hi)) + nodes_off,
         "elapsed_s": 1.0, "threads": 4}
    if sums:
        r["words_sum256"] = words_archive.words_sum256(ws)
    return r


class JudgeTiling(unittest.TestCase):
    def test_u2rs_sum(self):
        h = lambda w: int.from_bytes(hashlib.sha256(w).digest(), "big")
        self.assertEqual(int(words_archive.words_sum256(["ab", "cd"]), 16), (h(b"ab") + h(b"cd")) % 2 ** 256)
        self.assertEqual(words_archive.words_sum256([]), "0" * 64)

    def test_another_owner_tiles_it_exactly(self):
        ok, pending, bad = quorum.judge([row("a", 0, 100), row("b", 0, 30), row("b", 30, 100)])
        self.assertEqual((ok, pending, bad), ([[0, 100]], [], []))

    def test_tiles_of_two_other_owners(self):
        self.assertEqual(quorum.judge([row("a", 0, 100), row("b", 0, 30), row("c", 30, 100)])[0], [[0, 100]])

    def test_own_tiles_do_not_confirm(self):
        ok, pending, _ = quorum.judge([row("a", 0, 100), row("a", 0, 30), row("a", 30, 100)])
        self.assertEqual((ok, pending), ([], [{"lo": 0, "hi": 100, "owner": "a"}]))

    def test_nodes_or_words_that_disagree_are_a_conflict(self):
        for other in (row("b", 30, 100, nodes_off=1), row("b", 30, 100, drop=(50,))):
            ok, pending, bad = quorum.judge([row("a", 0, 100), row("b", 0, 30), other])
            self.assertEqual((ok, pending, [(c["lo"], c["hi"]) for c in bad]), ([], [], [(0, 100)]))
            # a later agreeing run does not clear it
            self.assertEqual(quorum.judge([row("a", 0, 100), row("b", 0, 30), other, row("c", 0, 100)])[0], [])

    def test_a_gap_is_left_for_another_owner(self):
        ok, pending, bad = quorum.judge([row("a", 0, 100), row("b", 0, 30)])
        self.assertEqual((ok, pending, bad), ([], [{"lo": 30, "hi": 100, "owner": "a"}], []))

    def test_rows_without_sums_confirm_by_ends_only(self):
        a, b, c = row("a", 0, 10, sums=False), row("b", 0, 5), row("b", 5, 10)
        self.assertEqual(quorum.judge([a, b, c])[0], [])
        self.assertEqual({p["owner"] for p in quorum.judge([a, b, c])[1]}, {"b"})
        self.assertEqual(quorum.judge([a, b, c, row("a", 0, 5), row("c", 5, 10)])[0], [[0, 10]])
        self.assertEqual(quorum.judge([a, row("b", 0, 10, sums=False)])[0], [[0, 10]])

    def test_a_row_without_a_hash_is_still_run_again(self):
        a = dict(row("a", 0, 10), words_sha256="")
        self.assertEqual(quorum.judge([a])[1], [{"lo": 0, "hi": 10, "owner": "a"}])
        self.assertEqual(quorum.judge([a, row("b", 0, 10)])[1], [{"lo": 0, "hi": 10, "owner": "b"}])

    def test_a_gap_that_is_confirmed_elsewhere_is_still_asked_for(self):
        # [50, 100) is confirmed by c and d, but the row of a still needs a tiling from 50 to 100
        rows = [row("a", 0, 100), row("b", 0, 50), row("c", 50, 70), row("c", 70, 100), row("d", 70, 100),
                row("d", 50, 70)]
        ok, pending, _ = quorum.judge(rows)
        self.assertEqual((ok, pending), ([[0, 100]], []))
        ok, pending, _ = quorum.judge([row("a", 0, 100), row("b", 0, 50), row("c", 40, 100), row("d", 40, 100)])
        self.assertEqual((ok, pending), ([[40, 100]], [{"lo": 50, "hi": 100, "owner": "a"}]))

    def test_credit_for_the_first_two_owners(self):
        rows = [row("a", 0, 10), row("a", 0, 10), row("b", 0, 6), row("c", 4, 10)]
        self.assertEqual(quorum.credit(rows, []), [10, 0, 6, 4])
        self.assertEqual(quorum.credit(rows, [[0, 5]]), [5, 0, 1, 4])


class SealAndStatus(TempDirCase):
    CAMP = {"id": "TEST-RANGE", "total_tasks": 100, "open": True, "quorum": 2, "perm": "identity",
            "range_quorum": 2}

    def put(self, rows):
        d = self.tmp / "c"
        d.mkdir(exist_ok=True)
        with (d / "active.ndjson").open("a") as f:
            for r in rows:
                f.write(json.dumps(r) + "\n")
        return d

    def status(self, d, **over):
        return epochs.decide_compacted(d, {**self.CAMP, **over}, now=NOW)

    def test_done_only_when_confirmed(self):
        d = self.put([row("a", 0, 60), row("a", 60, 100)])
        st = self.status(d)
        self.assertEqual((st["done"], st["covered_tasks"], st["pending_tasks"], st["complete"], st["remaining"]),
                         (0, 100, 100, False, []))
        self.assertEqual(st["pending"], [[0, 60, "a"], [60, 100, "a"]])
        self.put([row("b", 0, 25), row("b", 25, 60)])
        st = self.status(d)
        self.assertEqual((st["done"], st["pending"], st["credit"]), (60, [[60, 100, "a"]], {"a": 100, "b": 60}))
        self.put([row("b", 60, 100)])
        self.assertTrue(self.status(d)["complete"])
        # without the field nothing changes
        old = self.status(d, range_quorum=None)
        self.assertEqual((old["done"], old["complete"], old["credit"]), (100, True, {"a": 100}))
        self.assertNotIn("pending", old)

    def test_only_confirmed_rows_are_sealed_and_runs_stay_together(self):
        d = self.put([row("a", 0, 50), row("a", 50, 100), row("b", 0, 20), row("b", 20, 50)])
        self.assertEqual(epochs.sealable(d, 2), 3)
        self.assertEqual(epochs.sealable(d, 1), 4)
        self.assertEqual(epochs.seal_epoch_if_needed(d, epoch_size=4, range_quorum=2), [])
        heads = epochs.seal_epoch_if_needed(d, epoch_size=2, range_quorum=2)
        self.assertEqual([(h["leaf_count"], h["covered"], h["range_quorum"]) for h in heads], [(3, [[0, 50]], 2)])
        self.assertEqual(heads[0]["delta_credit"], {"a": 50, "b": 50})
        left = [json.loads(ln) for ln in (d / "active.ndjson").read_text().splitlines()]
        self.assertEqual([(r["account"], r["lo"]) for r in left], [("a", 50)])
        epochs.verify_all_epochs(d)
        st = self.status(d)
        self.assertEqual((st["done"], st["pending"], st["credit"]), (50, [[50, 100, "a"]], {"a": 100, "b": 50}))
        # a late run of a sealed range that disagrees takes the range back
        self.put([row("c", 0, 50, nodes_off=1)])
        st = self.status(d)
        self.assertEqual((st["done"], st["conflict_count"] > 0), (0, True))

    def test_epochs_sealed_without_quorum_still_need_a_second_run(self):
        d = self.put([row("a", 0, 100)])
        epochs.seal_epoch_if_needed(d, epoch_size=1)
        st = self.status(d)
        self.assertEqual((st["done"], st["covered_tasks"]), (0, 100))
        self.put([row("b", 0, 100)])
        st = self.status(d)
        self.assertEqual((st["done"], st["credit"]), (100, {"a": 100, "b": 100}))


class PaperBundle(TempDirCase):
    def test_complete_needs_two_owners(self):
        import sys
        from pathlib import Path
        sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
        import verify_paper_bundle as vpb
        d = self.tmp / "ledger"
        d.mkdir()
        cj = self.tmp / "campaign.json"
        cj.write_text(json.dumps({"id": "Q", "N": 48, "total_tasks": 100, "range_quorum": 2}))
        for rows, complete, confirmed, ok in (([row("a", 0, 100)], False, 0, True),
                                              ([row("a", 0, 100), row("b", 0, 100)], True, 100, True),
                                              ([row("a", 0, 100), row("b", 0, 100, nodes_off=1)], False, 0, False)):
            (d / "active.ndjson").write_text("".join(json.dumps(r) + "\n" for r in rows))
            rep = vpb.verify_bundle(d, cj)
            self.assertEqual((rep["complete"], rep["confirmed_tasks"], rep["ok"]), (complete, confirmed, ok))


class AttestAndCampaign(TempDirCase):
    def test_words_sum256_is_optional_and_recorded(self):
        c = _make_range_campaign(total_tasks=100)
        ledger = Ledger(self.tmp / "ledger", c.id)
        def rec(lo, hi, **extra):
            err = "".join(f"RESULT n=48 lo={lo} hi={hi} total=100 target={t} ok=true\n" for t in camp.expected_targets(c))
            return {"N": 48, "P": 0, "lo": lo, "hi": hi, "exit": 0, "perm": "affine-phi-v1", "stderr": err,
                    "stdout": "", "nodes": 5, "words_sha256": "a" * 64, **extra}
        def collect(ranges, run_id):
            body = json.dumps({"v": 1, "campaign": c.id, "assignment": "a" * 32, "fork": "alice/-K-NOT_THEORY",
                               "run_id": run_id, "source_commit": COMMIT, "check42_sha256": SHA_A,
                               "u2rs_sha256": SHA_B, "total_tasks": 100, "perm": "affine-phi-v1",
                               "ranges": ranges}).encode()
            return attest.collect(c, ledger, result_bytes=body, attestation=_make_att(body, run_id=run_id),
                                  fork="alice/-K-NOT_THEORY", run_id=run_id, assignment="a" * 32,
                                  compare_status="identical", min_status="identical", assigned_wus=[],
                                  assigned_ranges=[(0, 100)])
        self.assertTrue(collect([rec(0, 10), rec(10, 20, words_sum256=""), rec(20, 30, words_sum256="c" * 64)], "1").accepted)
        self.assertEqual([r.get("words_sum256") for r in ledger.ranges()], [None, None, "c" * 64])
        self.assertFalse(collect([rec(30, 40, words_sum256="zz")], "2").accepted)

    def test_campaign_field(self):
        c = _make_range_campaign()
        c.range_quorum = None
        p = self.tmp / "campaign.json"
        camp.save(c, p)
        self.assertNotIn("range_quorum", p.read_text())
        self.assertIsNone(camp.load(p).range_quorum)
        c.range_quorum = 2
        camp.save(c, p)
        self.assertEqual(camp.load(p).range_quorum, 2)
        c.range_quorum = 3
        self.assertRaises(ValueError, camp.save, c, p)

    def test_transition_reports_and_records_a_conflict(self):
        c = _make_range_campaign(total_tasks=100)
        c.range_quorum = 2
        path = self.tmp / "campaign.json"
        camp.save(c, path)
        ledger = Ledger(self.tmp / "ledger", c.id)
        ledger.dir.mkdir(parents=True)
        (ledger.dir / "active.ndjson").write_text(
            "".join(json.dumps(r) + "\n" for r in (row("a", 0, 100), row("b", 0, 100, nodes_off=1))))
        from volunteer import cli
        import contextlib, io
        for _ in range(2):
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(cli.main(["transition", "--campaign", str(path), "--ledger", str(self.tmp / "ledger")]), 0)
        self.assertEqual([(x["lo"], x["hi"]) for x in ledger.conflicts()], [(0, 100)])
        self.assertEqual(json.loads((ledger.dir / "status.json").read_text())["conflict_count"], 1)


class WordsFiles(TempDirCase):
    def test_only_files_that_match_the_attested_hashes_are_kept(self):
        good, other = ["ewns", "nsew"], ["udud"]
        sha, sha2 = words_archive.words_sha256(good), words_archive.words_sha256(other)
        z = self.tmp / "w.zip"
        with zipfile.ZipFile(z, "w") as f:
            f.writestr(f"{sha}.txt", "".join(w + "\n" for w in sorted(good)))
            f.writestr(f"{sha2}.txt", "tampered\n")
            f.writestr("../evil.txt", "x")
        rng = [{"words_sha256": sha, "words_count": 2, "words_sum256": words_archive.words_sum256(good)},
               {"words_sha256": sha2}]
        self.assertEqual(words_archive.collect_words(rng, z, self.tmp / "kept"), (1, 1))
        self.assertEqual([p.name for p in (self.tmp / "kept").iterdir()], [f"{sha}.txt"])
        self.assertEqual(words_archive.collect_words([dict(rng[0], words_count=3)], z, self.tmp / "k2"), (0, 1))
        self.assertEqual(words_archive.collect_words([dict(rng[0], words_sum256="0" * 64)], z, self.tmp / "k3"), (0, 1))
        self.assertEqual(words_archive.collect_words(rng, None, self.tmp / "k4"), (0, 2))
        self.assertEqual(words_archive.pack_dir(self.tmp / "kept", self.tmp / "p.zip"), 1)
        self.assertEqual(words_archive.unpack_zip(self.tmp / "p.zip", self.tmp / "u"), 1)



class QuorumDefault(unittest.TestCase):
    def test_range_campaign_with_quorum_2_is_not_single_pass_by_omission(self):
        from volunteer.campaign import range_quorum_of
        self.assertEqual(range_quorum_of({"mode": "range", "quorum": 2}), 2)
        self.assertEqual(range_quorum_of({"mode": "range", "quorum": 2, "range_quorum": 1}), 1)
        self.assertEqual(range_quorum_of({"mode": "range", "quorum": 1}), 1)
        self.assertEqual(range_quorum_of({"quorum": 2}), 1)


if __name__ == "__main__":
    unittest.main()
