import hashlib
import json
import random
import shutil
import tempfile
import unittest
from pathlib import Path

from volunteer import epochs, words_archive as wa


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


if __name__ == "__main__":
    unittest.main()
