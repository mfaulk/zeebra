"""Negative controls for replaying the committed record."""
import unittest

from summarize import HERE, check, iter_jsonl


class TestSummary(unittest.TestCase):
    def setUp(self):
        self.rows = list(iter_jsonl(HERE / 'runs.jsonl.gz'))

    def test_complete(self):
        self.assertEqual(len(check(self.rows)), 18)

    def test_missing_last(self):
        with self.assertRaisesRegex(ValueError, 'missing'):
            check(self.rows[:-1])

    def test_corruption(self):
        for key, value in [('basis', 'bad'), ('pin', 'bad'), ('checked', False),
                           ('peak', 0), ('words', -1), ('commit', 'bad')]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                check([{**self.rows[0], key: value}, *self.rows[1:]])


if __name__ == '__main__':
    unittest.main()
