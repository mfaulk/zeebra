"""Run with python3 -B test_minors.py /path/to/pivot."""
from itertools import permutations, product
import subprocess
import sys
import unittest

import numpy as np

from collect import parse
from minors import classify, determinants, matrix
from report import counts


class Census(unittest.TestCase):
    def test_rank_profile(self):
        # Cancellation of two equal leads exposes the third column.
        columns = bytes([2, 3, 4, 6, 5, 7, 0, 0])
        answer = subprocess.check_output([binary, '2'], input=columns)
        self.assertEqual(answer.split(), [b'0', b'2'])

    def test_minors_by_evaluation(self):
        a = np.random.default_rng(1987).integers(31, size=(3, 5, 2), dtype=np.int32)
        rows, powers, values = determinants(a)
        for point in product(range(4), repeat=2):
            b = a @ point
            as_values = [np.prod([point[i] for i in p]) for p in powers]
            for s, i in rows.items():
                expected = 0
                for perm in permutations(s):
                    parity = sum(u > v for j, u in enumerate(perm) for v in perm[j+1:])
                    expected += (-1)**parity * np.prod([b[j, u] for j, u in enumerate(perm)])
                self.assertEqual(values[i] @ as_values % 31, expected % 31)

    def test_affine_column(self):
        # xy+1 and xz have no derivative-only relation (the residual is z).
        # Adding xy+y gives a genuine augmented relation with leading term y² on the second coordinate.
        data = dict(n=3, k=1, system=[
            [[1, [1, 1, 0]], [1, [0, 0, 0]]],
            [[1, [1, 0, 1]]],
            [[1, [1, 1, 0]], [1, [0, 1, 0]]],
        ], zeros=[[1, 1, [1, 1, 1]], [1, 2, [1, 2, 1]], [1, 3, [2, 2, 1]]])
        self.assertEqual(matrix(data, True, True)[0][-1].tolist(), [[0, 0], [0, 0], [1, 0]])
        self.assertEqual(classify(binary, 'toy-a', data), ['miss', 'hit', 'hit'])

    def test_reconciliation_and_denominator(self):
        lines = ['input 2 1', 'p 2 11', 'z 0 4 [1, 1]']
        with self.assertRaises(ValueError):
            parse(lines + ['end 1 1 4 14'])
        data = parse(lines + ['end 1 1 4 15'])
        self.assertEqual(list(counts(data, ['hit'])), [(2, [1, 1, 4, 0, 0, 15])])


if __name__ == '__main__':
    binary = sys.argv.pop()
    unittest.main()
