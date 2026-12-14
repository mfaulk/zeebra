import unittest

from panel import system
from report import summarize


class RoundTests(unittest.TestCase):
    def test_variants_have_common_source(self):
        for shape in ['poseidon2-rf2-rp2-s0@koalabear', 'feistel-mimc-r7@w59']:
            base = system(shape, 'target', 0)
            self.assertEqual(base, system(shape, 'round', 0))
            variants = {system(shape, v, i) for v in ['target', 'round'] for i in range(1, 7)}
            self.assertNotIn(base, variants)
            self.assertEqual(len(variants), 12)

    def test_restart_charge(self):
        row = dict(full_forward=70, full_backward=30, apply_forward=8, apply_backward=7,
                   check=5, divergence='None', fallback='ok')
        failed = dict(row, divergence='Support', fallback='Term { round: 0 }')
        self.assertEqual(summarize([row, failed]), (1, 1, 200, 140, '0.7000', '0.0714'))

    def test_empty_schedule(self):
        row = dict(full_forward=0, full_backward=0, apply_forward=0, apply_backward=0,
                   check=5, divergence='None', fallback='ok')
        self.assertEqual(summarize([row]), (1, 1, 0, 5, '—', '1.0000'))


if __name__ == '__main__':
    unittest.main()
