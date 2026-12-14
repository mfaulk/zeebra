import json
import unittest
from itertools import product
from pathlib import Path

from hilbert import compare, degree, forecast, hilbert, peaks, pivots_at


class HilbertTest(unittest.TestCase):
    def test_exhaustive_three_unequal_blocks(self):
        sizes = (1, 2, 3)
        leads = [(1, 1, 0, 0, 0, 0), (0, 1, 0, 1, 0, 0), (0, 0, 1, 0, 0, 2)]
        standard = {}
        for m in product(range(3), repeat=sum(sizes)):
            if any(all(x >= y for x, y in zip(m, g)) for g in leads):
                continue
            d = degree(m, sizes)
            standard[d] = standard.get(d, 0) + 1
        for target in product(range(3), repeat=3):
            self.assertEqual(hilbert(leads, sizes, target), standard.get(target, 0))

    def test_unit_duplicate_and_redundant_generators(self):
        for target in product(range(4), repeat=2):
            self.assertEqual(hilbert([], (1, 2), target), target[1] + 1)
            self.assertEqual(hilbert([(0, 0, 0)], (1, 2), target), 0)
            leads = [(1, 0, 0), (1, 0, 0), (1, 1, 0)]
            self.assertEqual(hilbert(leads, (1, 2), target), 0 if target[0] else target[1] + 1)

    def test_model_misses_four_blocks(self):
        case = json.loads(Path(__file__).with_name('cases.jsonl').read_text().splitlines()[3])
        sizes = (2,) * 4
        target = (1, 3, 3, 3)
        self.assertEqual(forecast(sizes, target, case['degree'], 5), 0)
        self.assertEqual(hilbert(case['leads'], sizes, target), 3)
        self.assertEqual(len(pivots_at(case, (0, 2, 2, 2))), 125)

    def test_mutated_basis_is_rejected(self):
        case = json.loads(Path(__file__).with_name('cases.jsonl').read_text().splitlines()[0])
        case['leads'].pop()
        with self.assertRaises(ValueError):
            list(compare(case))

    def test_peaks_are_independent(self):
        case = dict(degree=[1, 1], blocks=[[0, 3, 4, 4, 1, 2], [0, 3, 4, 4, 2, 1],
                                          [1, 4, 5, 5, 2, 2]])
        self.assertEqual(peaks(case), ((64, 3), (25, 4)))


if __name__ == '__main__':
    unittest.main()
