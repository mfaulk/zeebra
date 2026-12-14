import json
import unittest

import panel
from report import HERE, peaks


class CensusTests(unittest.TestCase):
    def test_separate_peaks(self):
        first = [3, 10, 10, 12, 0, 5, 6, [1, 2]]
        second = [4, 8, 10, 10, 8, 8, 10, [2, 2]]
        self.assertEqual(peaks([first, second]), (3, 4, 1.25))

    def test_input_identity(self):
        record = dict(id='sample', normalized_input_digest='changed', variables=['x'],
                      order='grevlex')
        with self.assertRaises(ValueError):
            panel.encode(record, [0], dict(normalized_input_digest='pinned'))
        with self.assertRaises(ValueError):
            panel.encode(record, [0, 1], record)

    def test_archived_counts(self):
        records = [json.loads(line) for line in (HERE / 'counts.jsonl').read_text().splitlines()]
        self.assertEqual(len(records), 52)
        self.assertEqual(len({r['id'] for r in records}), 52)
        for record in records:
            self.assertEqual(not record['batches'], record['family'] == 'feistel', record['id'])
            for _, rows, cols, regrouped, homogeneous, br, bc, bound in record['batches']:
                self.assertEqual(len(bound), len(record['widths']))
                self.assertLessEqual(homogeneous, rows)
                self.assertGreaterEqual(regrouped, cols)
                self.assertTrue(0 < br <= rows)
                self.assertTrue(0 < bc <= cols)


if __name__ == '__main__':
    unittest.main()
