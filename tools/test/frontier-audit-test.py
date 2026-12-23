#!/usr/bin/env python3
"""Offline frontier audit against synthetic attempts and a frozen integration job."""
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / 'tools/frontier-audit.py'
sys.path.insert(0, str(SCRIPT.parent))
spec = importlib.util.spec_from_file_location('frontier_audit', SCRIPT)
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


def manifest():
    return dict(schema='bench-job-manifest-v1', mode='dev', context={'job': 'm43-frontier'},
                instances=[dict(name='bb/rung', params=dict(id='rung@bb', normalized_input_digest='abc'))],
                arms=[dict(name=name, library=name, contract='T-GB', guarantee='exact',
                           argv=['--tier', 'selected', '--wall-s', '90', '--rss-bytes', '1024'])
                      for name in ('zeebra', 'grobx')],
                run=dict(workers=[8], repetitions=1, retries=1, seeds=[7],
                         limits=dict(wall_seconds=100, rss_bytes=1024, memory_max_bytes=1088)))


def attempt(arm='grobx', **changes):
    row = dict(instance='bb/rung', arm=arm, seed=7, rep=0, workers=8, kind='T-GB',
               tier='selected', guarantee='exact', normalized_input_digest='abc',
               limits=dict(wall_seconds=90, rss_bytes=1024), status='complete', verified=True)
    row['try'] = 0
    row.update(changes)
    return row


class AuditTest(unittest.TestCase):
    def inspect(self, *rows):
        return audit.audit(manifest(), [attempt('zeebra'), *rows])

    def test_missing_competitor_and_duplicate(self):
        self.assertEqual(self.inspect(attempt())['findings'], 0)
        report = self.inspect()
        self.assertEqual(report['findings'], 1)
        self.assertEqual(report['cells'][1]['arm'], 'grobx')
        self.assertEqual(report['cells'][1]['problems'], ['missing'])
        self.assertIn('duplicate', self.inspect(attempt(), attempt())['cells'][-1]['problems'])

    def test_retry_is_distinct_and_cannot_mask_a_gap(self):
        retry = attempt(**{'try': 1})
        result = self.inspect(attempt(status='timeout'), retry)
        self.assertEqual(result['findings'], 0)
        self.assertEqual([c['try'] for c in result['cells']], [0, 0, 1])
        self.assertGreater(self.inspect(retry)['findings'], 0)

    def test_changed_identity_and_limits(self):
        for key, value in [('workers', 16), ('rep', 1), ('seed', 9), ('kind', 'T-PT1'),
                           ('normalized_input_digest', 'changed'), ('guarantee', 'probabilistic'),
                           ('tier', 'discovery'), ('limits', dict(wall_seconds=91, rss_bytes=512))]:
            with self.subTest(key=key):
                result = self.inspect(attempt(**{key: value}))
                self.assertGreater(result['findings'], 0)
                self.assertTrue(all(c['arm'] == 'grobx' for c in result['cells'] if c['problems']))

    def test_missing_seed_cannot_fill_multiple_cells(self):
        m = manifest()
        m['run']['seeds'] = [7, 8]
        row = attempt()
        del row['seed']
        report = audit.audit(m, [row])
        self.assertEqual(report['findings'], 5)
        self.assertEqual(report['cells'][-1]['problems'], ['unexpected'])

    def test_outcomes_are_not_holes(self):
        for status in ('timeout', 'output-unfinished', 'memory-stop', 'unsupported', 'refused', 'invalid', 'unverified'):
            with self.subTest(status=status):
                report = self.inspect(attempt(status=status, verified=False))
                self.assertEqual(report['findings'], int(status in ('invalid', 'unverified')))
                self.assertEqual(report['cells'][1]['outcome'], status)

    # A derived-limit refusal is its own outcome; the engine's resident stop and a kill are memory stops.
    def test_internal_refusal_is_not_a_memory_stop(self):
        for error, expected in [
                ('Budget(TooManyLiveBytes { bytes: 9, limit: 8 })', 'internal-limit-refusal'),
                ('TooManyNonzeros { nonzeros: 9, limit: 8 }', 'internal-limit-refusal'),
                ('Budget(MemoryCeilingExceeded { resident_bytes: 61, limit: 60, ceiling: 64 })', 'memory-stop')]:
            with self.subTest(error=error):
                report = self.inspect(attempt(status='stopped', error=error, verified=None))
                self.assertEqual(report['cells'][1]['outcome'], expected)
                self.assertEqual(report['findings'], 0)
        killed = dict(attempt(), process='rss-limit')
        self.assertEqual(audit.outcome(killed), 'memory-stop')

    def test_kill_and_heartbeat_are_independent(self):
        for elapsed, label in [(95, 'last'), (10, 'stale'), (None, 'absent')]:
            beat = None if elapsed is None else dict(elapsed_ns=elapsed * 10**9, open_stage='pairs')
            result = self.inspect(attempt(status='timeout', process_wall_ns=100 * 10**9, heartbeat=beat))
            self.assertEqual(result['cells'][1]['heartbeat']['state'], label)
            self.assertEqual(result['cells'][1]['outcome'], 'timeout')
            self.assertEqual(result['findings'], 0)
        self.assertGreater(self.inspect(attempt(status=None, heartbeat=dict(elapsed_ns=42)))['findings'], 0)

    def cli(self, code, *args):
        run = subprocess.run([sys.executable, SCRIPT, *args], capture_output=True, text=True)
        self.assertEqual(run.returncode, code, run.stdout[:500] + run.stderr)
        return run.stdout

    def test_saved_journal_without_solver_or_writes(self):
        job = audit.job
        m = manifest()
        plan = job['expand'](m)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / 'manifest.json').write_text(json.dumps(m))
            journal = job['aj'].StudyJournal.create(directory / 'journal', job['journal_header']('j', m),
                                                    plan, job['journal_limits'](m))
            meta = dict(process_wall_ns=100 * 10**9, wall_seconds=100, cpu_seconds=1,
                        observed_peak_rss_bytes=900, exit=137, stop=None,
                        guard=dict(wall_seconds=100, rss_bytes=1024),
                        cgroup=dict(memory_cap_bytes=1088), heartbeat=dict(elapsed_ns=99 * 10**9))
            journal.record_exit(0, plan[0], b'', b'', meta)
            journal.record_verdict(0, 'timeout', {})
            self.assertIn('arm=grobx', self.cli(1, directory))
            child = dict(task='gb', id='rung@bb', digest='other', workers=16, outcome='completed',
                         verified=True, tier='selected', guarantee='exact', arm='grobx')
            meta.update(exit=0, cgroup=dict(memory_cap_bytes=1200))
            journal.record_exit(1, plan[1], json.dumps(child).encode(), b'', meta)
            journal.record_verdict(1, 'ok', {})
            first, second = json.loads(self.cli(1, directory, '--json'))['cells']
            self.assertEqual(first['outcome'], 'timeout')
            self.assertEqual(first['heartbeat']['state'], 'last')
            self.assertEqual(first['problems'], [])
            self.assertEqual(second['problems'], ['reply.workers', 'input', 'cgroup.memory_max_bytes'])
            path = directory / 'journal' / job['aj'].JOURNAL
            torn = path.read_bytes() + b'{'
            path.write_bytes(torn)
            self.cli(2, directory)
            self.assertEqual(path.read_bytes(), torn)

    def test_frozen_job(self):
        root = ROOT / 'research/1807-integration'
        report = json.loads(self.cli(0, root / 'jobs/31a27610adfc.json', '--records',
                                     root / 'records.jsonl.gz', '--json'))
        self.assertEqual([c['workers'] for c in report['cells']], [16, 32])
        for cell in report['cells']:
            self.assertEqual(cell['outcome'], 'verified')
            self.assertIn('seed', cell['unknown'])
            self.assertIn('input', cell['unknown'])


if __name__ == '__main__':
    unittest.main()
