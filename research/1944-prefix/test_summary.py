import unittest

from summarize import fit, signals, transfer, winner


class PrefixTest(unittest.TestCase):
    def test_censoring(self):
        fast = dict(status="digest", wall=8)
        self.assertIs(winner(fast, dict(status="stop wall", wall=10)), fast)
        self.assertIsNone(winner(fast, dict(status="stop memory", wall=3)))
        self.assertIsNone(winner(fast, fast))

    def test_equality(self):
        with self.assertRaises(AssertionError):
            winner(dict(status="x", wall=4, name="test", workers=1), dict(status="y", wall=7))

    def test_fold(self):
        # Opposite orientations. Mixing team sizes across folds would leak labels.
        samples = [("a", 0, False), ("a", 2, True), ("b", 0, True), ("b", 2, False)]
        self.assertEqual(transfer(samples), "4/4")
        self.assertEqual(fit([(2, True), (6, False)]), (4, False))
        self.assertEqual(transfer(samples[:2]), "-")
        self.assertEqual(transfer(samples + [("c", 1, False)], single=True).split("/")[1], "10")

    def test_deltas(self):
        first = dict(live=10, leads=4)
        second = dict(live=8, leads=7, zero=1, rows=4, columns=5, entries=11, degree=2,
                      selected=2, pending=3, reducers=0, reused=0, product=2, pairs=8,
                      koszul=1, syzygy=0, rewrite=0, duplicate=0, gm=0, chain=0)
        s = signals(dict(arm="sig", cuts=[first, second]), 2)
        self.assertEqual((s["growth"], s["leads"], s["product"], s["zero"]), (-2, 3, .25, .25))
        self.assertIsNone(s["gm"])
        f = signals(dict(arm="f4", cuts=[first, second]), 2)
        self.assertEqual(f["leads"], 7)
        self.assertIsNone(f["reuse"])


if __name__ == "__main__":
    unittest.main()
