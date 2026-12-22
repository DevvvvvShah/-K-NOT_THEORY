import unittest

from volunteer.quorum import judge


def row(owner, lo=0, hi=4, sha="a", nodes=7):
    return {"account": owner, "lo": lo, "hi": hi, "words_sha256": sha, "nodes": nodes}


class JudgeTest(unittest.TestCase):
    def test_two_owners_confirm(self):
        self.assertEqual(judge([row("x"), row("y")]), ([[0, 4]], [], []))

    def test_one_owner_twice_is_pending(self):
        ok, pending, bad = judge([row("x"), row("X")])
        self.assertEqual((ok, bad), ([], []))
        self.assertEqual(pending, [{"lo": 0, "hi": 4, "owner": "x"}])

    def test_one_flipped_bit_conflicts(self):
        for other in (row("y", sha="b"), row("y", nodes=8), row("x", sha="b")):
            ok, pending, bad = judge([row("x"), row("z"), other])
            self.assertEqual((ok, pending, len(bad)), ([], [], 1))

    def test_different_ends_do_not_confirm(self):
        ok, pending, bad = judge([row("x", 0, 4), row("y", 0, 5)])
        self.assertEqual((ok, len(pending), bad), ([], 2, []))


if __name__ == "__main__":
    unittest.main()
