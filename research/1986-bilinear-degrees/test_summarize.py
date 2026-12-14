import unittest

from summarize import HERE, analyze, matrices, ratio, read


class DegreeTests(unittest.TestCase):
    def test_replay_and_mutation(self):
        lines = (HERE / 'blocks.tsv').read_text().splitlines()
        self.assertEqual({k: len(v) for k, v in analyze(lines).items()}, {6: 18, 7: 18})
        fields = lines[0].split('\t')
        fields[11] = str(int(fields[11]) + 1)
        lines[0] = '\t'.join(fields)
        with self.assertRaisesRegex(ValueError, 'total_area'):
            analyze(lines)

    def test_two_peaks_in_different_batches(self):
        # Peak matrix 10 x 10, peak block 8 x 8 in a smaller matrix.
        ms = list(matrices({0: {(1, 2): (5, 5), (2, 1): (5, 5)}, 1: {(2, 2): (8, 8)}}))
        self.assertEqual(ratio(ms), 100 / 64)
        self.assertEqual(ms[0]['total'], 50)

    def test_reject_incomplete_or_invalid_input(self):
        row = 'block 6 6 homogeneous 31 1000 1 0 2 1 1 10 36 360 7'.replace(' ', '\t')
        with self.assertRaisesRegex(ValueError, 'panel mismatch'):
            analyze([row])
        with self.assertRaisesRegex(ValueError, 'bad batch'):
            read([row, row])
        with self.assertRaisesRegex(ValueError, 'wrong degree'):
            read([row.replace('\t2\t', '\t3\t')])
        with self.assertRaisesRegex(ValueError, 'invalid block'):
            read([row.replace('360', '361')])


if __name__ == '__main__':
    unittest.main()
