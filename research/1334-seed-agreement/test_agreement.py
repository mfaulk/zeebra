#!/usr/bin/env python3
"""#1334: what makes the seed-agreement set fail, and that its catalog is #1333's."""
import json
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import agreement  # noqa: E402

REFS = agreement.references()


def green(rid='katsura-12@m31', arm='f4-monte-carlo'):
    """One complete, agreeing attempt per seed and worker count for one row and arm."""
    return [dict(id=rid, arm=arm, seed_asked=s, seed=str(s), seed_source='Fixed', workers=w, status='complete',
                 basis_sha256=REFS[rid], failure_bound='1e-40') for s in agreement.SEEDS for w in agreement.WORKERS]


def failures(records, rid='katsura-12@m31'):
    return agreement.failures(records, REFS, rows=(rid,), arms=('f4-monte-carlo',))


class Failures(unittest.TestCase):
    def test_every_seed_agreeing_is_green(self):
        self.assertEqual(failures(green()), [])

    def test_a_different_basis_fails(self):
        records = green()
        records[2] = dict(records[2], basis_sha256='00' * 32)
        [line] = failures(records)
        self.assertIn('is not the exact', line)

    def test_an_incomplete_attempt_fails(self):
        records = green()
        records[0] = dict(records[0], status='stopped', error='TooManyNonzeros')
        self.assertEqual(failures(records), ['katsura-12@m31 f4-monte-carlo seed=1 workers=1: stopped TooManyNonzeros'])

    # Plan §6: 2^-32 at the 64-bit primes, 2^-30 at the 31-bit one; a missing bound is no bound.
    def test_a_bound_weaker_than_the_target_fails(self):
        at31 = green()
        at31[1] = dict(at31[1], failure_bound=str(2 ** -31))
        self.assertEqual(failures(at31), [])
        at31[1] = dict(at31[1], failure_bound=str(2 ** -29))
        self.assertIn('weaker than the target', failures(at31)[0])
        at64 = green('katsura-12@w59')
        at64[1] = dict(at64[1], failure_bound=str(2 ** -31))
        self.assertIn('weaker than the target', failures(at64, 'katsura-12@w59')[0])
        at64[1] = dict(at64[1], failure_bound=None)
        self.assertIn('no failure_bound', failures(at64, 'katsura-12@w59')[0])

    # An attempt that drew its own seed is not the seed the set asked for.
    def test_an_unasked_seed_fails(self):
        records = green()
        records[3] = dict(records[3], seed='99', seed_source='Entropy')
        [line] = failures(records)
        self.assertIn('not the fixed seed asked', line)

    def test_a_missing_cell_fails(self):
        [line] = failures(green()[:-1])
        self.assertEqual(line, 'katsura-12@m31 f4-monte-carlo seed=3 workers=4: not run')


class Catalog(unittest.TestCase):
    # The committed rows are #1333's records, development rows only, each with an exact reference.
    def test_catalog_is_the_panel_rows(self):
        records = json.loads((HERE / 'catalog.json').read_text())
        self.assertEqual([r['id'] for r in records], list(agreement.ROWS))
        self.assertEqual(agreement.catalog_digests_agree(records), [])
        self.assertTrue(all(r['lineage']['split'] == 'development' for r in records))
        self.assertTrue(all(rid in REFS for rid in agreement.ROWS))

    # Every arm is a fixed argument list; seed and workers are the harness's.
    def test_arms_leave_seed_and_workers_to_the_harness(self):
        for argv in agreement.ARMS.values():
            self.assertNotIn('--seed', argv)
            self.assertNotIn('--workers', argv)

    # The committed laptop run is green.
    def test_committed_run_is_green(self):
        records = agreement.read_records(HERE / 'records' / 'laptop.jsonl.gz')
        self.assertEqual(agreement.failures(records, REFS), [])


if __name__ == '__main__':
    unittest.main()
