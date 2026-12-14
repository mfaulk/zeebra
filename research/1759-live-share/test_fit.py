"""Boundary and archive checks for the #1759 analysis."""
from contextlib import redirect_stdout
from io import StringIO
import unittest

from fit import CEILING, ENTRY, Sample, compare_peak, forced, mq15, package_a, signature


class LiveShare(unittest.TestCase):
    def test_entry_truncation(self):
        n = CEILING // 8 // ENTRY
        at = signature('rounded', 8, 100, n)
        self.assertEqual((at.low, at.high), (CEILING // 8, CEILING // 8 + 15))
        self.assertEqual(compare_peak(at, 8), 'ambiguous')
        self.assertEqual(compare_peak(Sample('exact', 8, 100, at.low, at.low), 8), 'within')
        self.assertEqual(compare_peak(signature('up', 8, 100, n + 1), 8), 'exceeds')
        self.assertEqual(compare_peak(signature('down', 8, 100, n - 1), 8), 'within')

    def test_archive(self):
        with redirect_stdout(StringIO()):
            train = package_a('records')
            guards = package_a('guard-records')
            target = mq15()
            groups = forced()
        self.assertEqual((len(train), len(guards)), (52, 144))
        bound = max(s.ratio() for s in train)
        self.assertEqual(sum(s.rss > bound*s.high for s in guards), 12)
        self.assertGreater(bound*target.low, CEILING)
        self.assertLess(target.rss, CEILING)
        self.assertEqual(compare_peak(target, 8), 'exceeds')
        self.assertEqual(compare_peak(target, 7), 'within')
        sig, f4 = groups['sig'], groups['f4']
        self.assertEqual((len(sig), len(f4)), (334, 258))
        self.assertEqual(sum(s.low == 0 for s in f4), 42)
        self.assertEqual(sum(s.low > CEILING // 8 for s in sig), 7)
        self.assertTrue(all(s.high <= CEILING // 8 for s in f4))

    def test_invalid_samples(self):
        for low, high in [(-1, 0), (4, 3)]:
            with self.assertRaises(ValueError):
                Sample('bad', 1, 1, low, high)


if __name__ == '__main__':
    unittest.main()
