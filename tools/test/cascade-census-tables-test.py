#!/usr/bin/env python3
"""Tests for research/2443-census/tables.py over a synthetic reply."""
import contextlib
import gzip
import importlib.util
import io
import json
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[2] / 'research/2443-census/tables.py'
_spec = importlib.util.spec_from_file_location('census_tables', SCRIPT)
tables = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(tables)

STATES = ['out', 'taking', 'idle_spin', 'idle_yield', 'compute', 'announcement_spin', 'announcement_yield',
          'final_spin', 'final_yield']


def batch():
    """Two workers over 100 ns: one computes throughout, the other computes 20 and waits 80."""
    first = dict(ns=[0, 0, 0, 0, 100, 0, 0, 0, 0], claims=1, rows=4, waits=[0, 0, 0], rounds=[0, 0, 0])
    second = dict(ns=[0, 0, 0, 0, 20, 10, 50, 0, 20], claims=1, rows=4, waits=[0, 1, 1], rounds=[0, 900, 300])
    return dict(targets=8, columns=50, workers=2, promoted=0, phase_a_ns=40, cascade_ns=100, wall_ns=100,
                events=12, tally_ns=1, holders_ns=[0, 0, 100], computing_ns_drained=[0, 60, 0],
                computing_ns_unclaimed=[0, 20, 20], held_wait_ns_drained=60, held_wait_ns_unclaimed=20,
                idle_wait_ns_drained=0, idle_wait_ns_unclaimed=0, unclaimed_row_ns=160, per_worker=[first, second])


def reply():
    return dict(call_ns=200, call_cpu_ns=390, basis_sha256='ab' * 32,
                cascade_census=dict(states=STATES, waits=['idle', 'announcement', 'final'], batches=[batch()]))


class Tables(unittest.TestCase):
    def test_a_batch_row_sums_states_over_workers_and_adds_the_two_histograms(self):
        """A batch's thread-seconds by state are summed over its workers and its two computing histograms added."""
        row = tables.batch_row(batch())
        self.assertEqual(row['by_state'], [0, 0, 0, 0, 120, 10, 50, 0, 20])
        self.assertEqual(row['computing'], [0, 80, 20])
        self.assertEqual(sum(row['by_state']), row['team'] * row['wall'])
        self.assertEqual((row['open_wall'], row['waits'], row['rounds']), (40, [0, 1, 1], [0, 900, 300]))

    def test_the_quantile_is_the_least_count_covering_the_share(self):
        """The quantile of a time-weighted histogram is the least count with that share of the time at or under it."""
        self.assertEqual(tables.quantile([10, 50, 40], 0.5), 1)
        self.assertEqual(tables.quantile([10, 50, 40], 0.9), 2)
        self.assertEqual(tables.quantile([], 0.5), 0)

    def test_the_rendered_census_states_the_mean_and_the_bound(self):
        """The rendered census gives the mean computing workers and the bound a full team would reach."""
        out = []
        tables.census_tables('row', reply(), out)
        text = '\n'.join(out)
        self.assertIn('Computing: 1.20 of 2 workers', text)
        self.assertIn('**1.67×** on the cascade', text)
        self.assertIn('| compute | 0.00 | 60.0% |', text)

    def test_records_round_trip_through_the_tables_command(self):
        """The tables command renders one section for each record of a records file."""
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'records.jsonl.gz'
            record = dict(instance='babybear/x', workers=2, arm='census', rep=0, flagged=False, reasons=[],
                          reply=dict(reply(), status='complete'))
            with gzip.open(path, 'wt') as f:
                f.write(json.dumps(record) + '\n')
            seen = io.StringIO()
            with contextlib.redirect_stdout(seen):
                tables.tables(type('A', (), dict(records=str(path)))())
            self.assertIn('### babybear/x, 2 workers, `census`, repetition 0', seen.getvalue())
            self.assertIn('| babybear/x | 2 | `census` | 1 (1) | 0.00 |', seen.getvalue())


if __name__ == '__main__':
    unittest.main()
