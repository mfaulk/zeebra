"""Tests for harness.py: the fixtures and the totals over synthetic records, plus one live run of
driver.jl on the cancellation fixture when Julia and Groebner.jl are installed (skipped otherwise).

    python3 -B research/2002-groebner-jl-apply/test_harness.py
"""
import gzip
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import harness  # noqa: E402


class Fixtures(unittest.TestCase):
    def test_target_moves_only_the_last_constant(self):
        p, _, base, _ = harness.catalog_row('feistel-mimc-r7@w59')
        moved = harness.target(p, base, 5)
        self.assertEqual(moved[:-1], base[:-1])
        zero = tuple([0] * len(next(iter(base[-1]))))
        self.assertEqual(moved[-1][zero], (base[-1].get(zero, 0) - 5) % p)

    def test_target_drops_a_seed_that_zeroes_the_constant(self):
        eqs = [{(1, 0): 1, (0, 0): 7}]
        self.assertIsNone(harness.target(11, eqs, 7))
        self.assertEqual(harness.target(11, eqs, 0), eqs)

    def test_every_fixture_keeps_the_support(self):
        for name in ('cancel', 'feistel-mimc-r7@w59/target', 'poseidon2-rf2-rp2-s0@koalabear/target',
                     'poseidon2-rf2-rp2-s0@goldilocks/generic'):
            _, _, systems, _, _ = harness.fixture(name, 12)
            shape = harness.support(systems[0][1])
            self.assertEqual(len(systems), 12)
            self.assertTrue(all(harness.support(e) == shape for _, e in systems), name)
            self.assertEqual(len({harness.encode(e) for _, e in systems}), 12, name)

    def test_a_row_without_a_last_constant_learns_on_seed_one(self):
        _, _, systems, _, skipped = harness.fixture('poseidon2-rf2-rp2-s0@koalabear/target', 3)
        self.assertEqual(skipped, [0])
        self.assertEqual([label for label, _ in systems], ['s1', 's2', 's3'])

    def test_cancel_sets_b_to_a_every_tenth_seed(self):
        for seed in range(1, 31):
            eqs = harness.cancel(seed)
            a, b = eqs[0][(1, 1, 0, 0)], eqs[1][(1, 1, 0, 0)]
            self.assertEqual(a == b, seed % harness.CANCEL_EVERY == 0, seed)
        self.assertNotEqual(harness.cancel(0)[0][(1, 1, 0, 0)], harness.cancel(0)[1][(1, 1, 0, 0)])

    def test_encode_is_1990_layout(self):
        self.assertEqual(harness.encode([{(0, 0): 3, (1, 2): 5}]), '1 2 5 1 2 3 0 0')

    def test_msolve_output_digest_matches_basis_digest(self):
        text = ('#field characteristic: 7\n#variable order: x, y\n'
                '[1*x^1+3*y^1,\n2*y^2+1]:\n')
        self.assertEqual(harness.parse_msolve_digest(text, 7, ['x', 'y']),
                         harness.basis_digest.basis_digest(['x+3*y', '2*y^2+1'], 7, ['x', 'y']))


def synthetic(fail=()):
    records = [{'event': 'harness'}]
    for route, ns in (('deterministic', 100), ('randomized', 40)):
        records += [{'event': 'cold', 'route': route, 'ns': ns} for _ in range(3)]
    records.append({'event': 'learn', 'ns': 110})
    for i in range(1, 12):
        ok = i not in fail
        records.append({'event': 'apply', 'label': f's{i}', 'ns': 10, 'success': ok, 'wrong': False,
                        'cold_deterministic_ns': 100, 'cold_randomized_ns': 40, 'validation_ns': 101,
                        'certificate': ok, 'certificate_ns': 5 if ok else 0})
    for start in (1, 9):
        records.append({'event': 'batch', 'size': 8, 'ns': 40,
                        'success': not any(start <= f < start + 8 for f in fail)})
    return records


class Totals(unittest.TestCase):
    def test_learn_counts_as_the_first_solve(self):
        rows = harness.totals(synthetic(), ns=(1, 10))
        self.assertEqual(rows[1]['apply'], 110)
        self.assertEqual(rows[1]['cold-deterministic'], 100)
        self.assertEqual(rows[10]['apply'], 110 + 9 * 10)
        self.assertEqual(rows[10]['cold-randomized'], 400)
        self.assertEqual(rows[10]['certified'], 110 + 9 * 15)
        self.assertEqual(rows[10]['batch-8'], 110 + 40 + 10)

    def test_a_failure_pays_its_fallback(self):
        rows = harness.totals(synthetic(fail=(3,)), ns=(10,))
        self.assertEqual(rows[10]['failures'], 1)
        self.assertEqual(rows[10]['apply'], 110 + 9 * 10 + 100)
        self.assertEqual(rows[10]['certified'], 110 + 9 * 10 + 8 * 5 + 100)
        self.assertEqual(rows[10]['batch-8'], 110 + 40 + 8 * 100 + 10)

    def test_a_refused_batch_size_has_no_column(self):
        records = synthetic() + [{'event': 'batch', 'size': 32, 'ns': 1, 'success': False, 'error': 'x'}]
        self.assertNotIn('batch-32', harness.totals(records, ns=(10,))[10])

    def test_crossover(self):
        self.assertEqual(harness.crossover(synthetic()), 2)
        self.assertEqual(harness.crossover(synthetic(), 'cold-randomized'), 4)


@unittest.skipUnless(shutil.which('julia') and os.environ.get('JULIA_DEPOT_PATH'),
                     'julia not on PATH; source tools/external/env.sh')
class Live(unittest.TestCase):
    def test_cancellation_fails_apply_and_nothing_is_wrong(self):
        with tempfile.TemporaryDirectory() as tmp:
            records = harness.run_fixture('cancel', 21, (8,), Path(tmp), shutil.which('julia'),
                                          None, 0, 1, certificates=12)
            with gzip.open(Path(tmp) / 'cancel.jsonl.gz', 'rt') as f:
                self.assertEqual(len([json.loads(x) for x in f]), len(records))
        self.assertEqual(records[0]['returncode'], 0)
        applies = [r for r in records if r['event'] == 'apply']
        self.assertEqual([r['label'] for r in applies if not r['success']], ['s10', 's20'])
        self.assertFalse(any(r['wrong'] for r in applies))
        self.assertTrue(all(r['match'] for r in applies if r['success']))
        held = [r['certificate'] for r in applies if r['success']]
        self.assertEqual(held, [True] * 12 + [None] * 6)
        learn = next(r for r in records if r['event'] == 'learn')
        self.assertTrue(learn['match'])
        batches = [r['success'] for r in records if r['event'] == 'batch']
        self.assertEqual(batches, [True, False])


if __name__ == '__main__':
    unittest.main()
