"""Exercise the projection and lift over every assignment in a small field."""
import unittest
from itertools import product
from sweep import evaluate, parse, recover, sweep


class TestProjection(unittest.TestCase):
    def test_nested(self):
        # 2x = y^2 + 1, y = z^2, x^2 = 1 in F5.
        rows = [parse(s) for s in ["2*x_0 + 4*x_1^2 + 4,", "x_1 + 4*x_2^2", "x_0^2 + 4"]]
        expected = {x for x in product(range(5), repeat=3)
                    if not any(evaluate(r, x, 5) for r in rows)}
        self.assertTrue(expected)
        for cap, removed in [(3, 0), (5, 1), (7, 1), (9, 2)]:
            reduced, lift = sweep(rows, 3, 5, cap, 2)
            self.assertEqual(len(lift), removed)
            keep = list(range(removed, 3))
            found = set()
            for x in product(range(5), repeat=len(keep)):
                if not any(evaluate(r, dict(zip(keep, x)), 5) for r in reduced):
                    point = recover(rows, keep, lift, x, 5)
                    found.add(tuple(point[i] for i in range(3)))
            self.assertEqual(found, expected)

    def test_ambiguous_and_recursive(self):
        for equations in [["x_0 + x_1^2", "x_0 + 2*x_1^2"], ["x_0 + x_0*x_1"]]:
            rows = list(map(parse, equations))
            self.assertEqual(sweep(rows, 2, 5, 9, 2), (rows, []))

    def test_merge_and_fill(self):
        rows = [parse("x_0 + x_1^2 + x_2^2 + 1"), parse("x_0^4")]
        self.assertFalse(sweep(rows, 3, 5, 9, 2)[1])
        self.assertTrue(sweep(rows, 3, 5, 9, 4)[1])
        self.assertEqual(sweep(rows, 3, 2, 9, 2)[0], [{(): 1, (1,)*8: 1, (2,)*8: 1}])


if __name__ == "__main__":
    unittest.main()
