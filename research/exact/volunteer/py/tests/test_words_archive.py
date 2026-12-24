import hashlib
import json
import random
import shutil
import tempfile
import unittest
import zipfile
from pathlib import Path

from tests.test_mission_de import COMMIT, SHA_A, SHA_B, _make_att, _make_range_campaign
from tests.util import TempDirCase
from volunteer import attest, campaign as camp, epochs, words_archive as wa
from volunteer.ledger import Ledger


def words(rng, n, k):
    return ["".join(rng.choice(wa.LETTERS) for _ in range(n)) for _ in range(k)]


class PackTest(unittest.TestCase):
    def test_round_trip(self):
        rng = random.Random(1)
        for n in (4, 7, 24, 48, 50):
            for w in words(rng, n, 50):
                p = wa.pack_word(w)
                self.assertEqual(len(p), (3 * n + 7) // 8)
                self.assertEqual(wa.unpack_word(p, n), w)

    def test_rejects_bad_input(self):
        with self.assertRaises(ValueError):
            wa.pack_word("ex")
        with self.assertRaises(ValueError):
            wa.unpack_word(b"\x06", 1)


@unittest.skipUnless(shutil.which("zstd"), "zstd not installed")
class ArchiveTest(unittest.TestCase):
    def test_round_trip_and_hash(self):
        rng = random.Random(2)
        chunks = [words(rng, 48, 20), [], words(rng, 48, 3)]
        got = wa.decode(wa.encode(chunks, level=3))
        self.assertEqual([w for _, w in got], [sorted(c) for c in chunks])
        self.assertEqual(got[0][0], hashlib.sha256("".join(w + "\n" for w in sorted(chunks[0])).encode()).hexdigest())

    def test_seal_10000_rows_and_tamper(self):
        rng = random.Random(3)
        with tempfile.TemporaryDirectory() as d:
            camp, wdir, adir = Path(d, "camp"), Path(d, "words"), Path(d, "archives")
            camp.mkdir(), wdir.mkdir()
            rows = []
            for i in range(10000):
                ws = words(rng, 24, 2)
                sha = wa.words_sha256(ws)
                if i % 1000:  # a few chunks have no words file
                    (wdir / f"{sha}.txt").write_text("".join(w + "\n" for w in ws))
                rows.append({"lo": i, "hi": i + 1, "words_sha256": sha, "account": "a", "nodes": 1})
            (camp / "active.ndjson").write_bytes(b"".join(epochs.canon_bytes(r) + b"\n" for r in rows))
            heads = epochs.seal_epoch_if_needed(camp, words_dir=wdir, archive_dir=adir)
            self.assertEqual(len(heads), 5)
            self.assertEqual(sum(h["words_missing"] for h in heads), 10)
            leaves, _, covered = epochs.verify_all_epochs(camp)
            self.assertEqual((leaves, covered), (10000, [[0, 10000]]))
            blob = (adir / "epoch-0001-words.bin.zst").read_bytes()
            self.assertEqual(epochs.verify_words_archive(heads[0], rows[:2000], blob), 2 * heads[0]["words_chunks"])
            with self.assertRaises(ValueError):
                epochs.verify_words_archive(heads[0], rows[:2000], blob[:-1] + bytes([blob[-1] ^ 1]))
            with self.assertRaises(ValueError):
                epochs.verify_words_archive(heads[0], rows[2000:4000], blob)


class WordsFiles(TempDirCase):
    def test_only_files_that_match_the_attested_hashes_are_kept(self):
        good, other = ["ewns", "nsew"], ["udud"]
        sha, sha2 = wa.words_sha256(good), wa.words_sha256(other)
        z = self.tmp / "w.zip"
        with zipfile.ZipFile(z, "w") as f:
            f.writestr(f"{sha}.txt", "".join(w + "\n" for w in sorted(good)))
            f.writestr(f"{sha2}.txt", "tampered\n")
            f.writestr("../evil.txt", "x")
        rng = [{"words_sha256": sha, "words_count": 2, "words_sum256": wa.words_sum256(good)},
               {"words_sha256": sha2}]
        self.assertEqual(wa.collect_words(rng, z, self.tmp / "kept"), (1, 1))
        self.assertEqual([p.name for p in (self.tmp / "kept").iterdir()], [f"{sha}.txt"])
        self.assertEqual(wa.collect_words([dict(rng[0], words_count=3)], z, self.tmp / "k2"), (0, 1))
        self.assertEqual(wa.collect_words([dict(rng[0], words_sum256="0" * 64)], z, self.tmp / "k3"), (0, 1))
        self.assertEqual(wa.collect_words(rng, None, self.tmp / "k4"), (0, 2))
        self.assertEqual(wa.pack_dir(self.tmp / "kept", self.tmp / "p.zip"), 1)
        self.assertEqual(wa.unpack_zip(self.tmp / "p.zip", self.tmp / "u"), 1)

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

    def test_u2rs_sum(self):
        h = lambda w: int.from_bytes(hashlib.sha256(w).digest(), "big")
        self.assertEqual(int(wa.words_sum256(["ab", "cd"]), 16), (h(b"ab") + h(b"cd")) % 2 ** 256)
        self.assertEqual(wa.words_sum256([]), "0" * 64)


if __name__ == "__main__":
    unittest.main()
