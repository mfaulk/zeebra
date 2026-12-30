#!/usr/bin/env python3
"""Tests for research/2627-one-thread/tables.py over synthetic replies."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[2] / 'research/2627-one-thread/tables.py'
_spec = importlib.util.spec_from_file_location('one_thread_tables', SCRIPT)
tables = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(tables)


def stage(name, wall, levels, root=0):
    return dict(stage=name, wall_ns=wall, busy_ns=0, levels_ns=levels, alone_root_ns=root, alone_tail_ns=0,
                alone_waits_ns=[0] * 6, alone_guarded_ns=0, tail_only_ns=0, tail_compute_ns=0, guarded_ns=0)


def record(arm, call, rep=0):
    stages = [stage('select', 100, [0, 100, 0, 0, 0], root=100),
              stage('symbolic_scan', 30, [0, 10, 20, 0, 0]), stage('symbolic_search', 20, [0, 20, 0, 0, 0], 20),
              stage('cascade', 50, [5, 25, 10, 10, 0])]
    reply = dict(status='complete', call_ns=call, basis_sha256='ab', counters={},
                 team_idle=dict(workers=3, stages=stages))
    return dict(arm=f'bb-{arm}', flagged=False, instance='row', workers=3, rep=rep, job='j', reply=reply)


class Tables(unittest.TestCase):
    def test_stage_sums_group_the_recordings_stages_and_weight_levels_by_count(self):
        """Stage sums add the recording's stages into the issue's groups and weight each level by its count."""
        sums = tables.stage_sums(record('levels', 200)['reply'])
        self.assertEqual(sums['symbolic']['wall_ns'], 50)
        self.assertEqual(sums['symbolic']['levels'][:3], [0, 30, 20])
        self.assertEqual(sums['symbolic']['computing_ns'], 70)
        self.assertEqual(sums['symbolic']['alone_root_ns'], 20)
        self.assertNotIn('setup', sums)

    def test_the_mean_cell_is_in_seconds_over_clean_attempts(self):
        """A cell's figures are means over its clean, complete attempts, in seconds."""
        records = [record('levels', 2e9, 0), record('levels', 4e9, 1)]
        records.append(dict(record('levels', 9e9, 2), flagged=True))
        cell = tables.summary(records)['row@3']
        self.assertEqual((cell['attempts'], cell['call']), (2, 3.0))
        self.assertAlmostEqual(cell['stages']['ranked pass']['levels'][1], 25e-9)

    def test_ratios_pair_arms_by_repetition(self):
        """The arm ratio pairs attempts of the same job and repetition only."""
        records = [record('base', 10, 0), record('levels', 11, 0), record('levels', 50, 1)]
        self.assertEqual(tables.ratio(records, 'levels', 'base'), {('row', 3): [1.1]})

    def test_the_table_names_the_one_thread_wall_of_the_call(self):
        """The rendered table gives each stage's one-thread wall and the call's total."""
        text = tables.tables([record('base', 200), record('levels', 200)])
        self.assertIn('| select | 0.00 | 50.0% |', text)
        self.assertIn('**0.00**', text)


if __name__ == '__main__':
    unittest.main()
