"""Small exact models and corrupt-record checks."""
import unittest

from collect import staircase
from summarize import HERE, compressed, iter_jsonl, metrics, semiregular, validate


class Degrees(unittest.TestCase):
    def test_staircase(self):
        # (x^2, xy, y^3) leaves 1, x, y, y^2.
        self.assertEqual(staircase([(2, 0), (1, 1), (0, 3)], 4), [1, 2, 1])
        with self.assertRaises(AssertionError):
            staircase([(2, 0)], 4)

    def test_predictions(self):
        self.assertEqual(compressed(4, 50), [1, 4, 10, 20, 15])
        self.assertEqual(compressed(7, 1), [1])
        # Two cubics in two variables give (1+t+t^2)^2.
        self.assertEqual(semiregular(2, 2, 3), 5)
        self.assertEqual(semiregular(2, 4, 2), 2)

    def test_empty_round_and_distinct_peaks(self):
        row = {"sig": [[2, 40, 10], [3, 5, 20], [4, 0, 0]]}
        self.assertEqual(metrics(row, "sig"), (3, 40, 10))

    def test_records(self):
        records = list(iter_jsonl(HERE / "runs.jsonl.gz"))
        validate(records)
        for changes in ({"hilbert": [1, 1]}, {"digest": "0"*64}, {"sig": [[2, -1, 4]]}):
            with self.assertRaises(AssertionError):
                validate([dict(records[0], **changes), *records[1:]])
        with self.assertRaises(AssertionError):
            validate(records[1:])


if __name__ == "__main__":
    unittest.main()
