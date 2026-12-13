#!/usr/bin/env python3
"""Deterministic online policy controls, without running a solver."""
from pathlib import Path
import json
import subprocess
import tempfile
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import online_dispatch as od


class PolicyTest(unittest.TestCase):
    def setUp(self):
        self.plan = dict(rows={'a': 'eco'}, repetitions=1, budget_s=30, memory_bytes=100)
        self.rows = [dict(row='a', workers=w, rep=0, arm=arm, status='complete', elapsed_s=t,
                          guarantee='exact', equality_passed=True, basis_sha256='a'*64,
                          budget_s=30, memory_bytes=100, peak_workers=w, peak_bytes=80,
                          training_families=['noon'])
                     for w in od.WORKERS for arm, t in zip(od.ARMS, (1, 2, 3, 12))]

    def test_penalties_and_oracle(self):
        self.rows[3].update(status='timeout', elapsed_s=30, basis_sha256=None)
        self.rows[7].update(status='memory-stop', basis_sha256=None)
        report = od.score(self.plan, self.rows)
        policy = report['eco']['policy']
        self.assertEqual(policy['par2'], 36)
        self.assertEqual(policy['par10'], 156)
        self.assertEqual(policy['worst'], 60)
        self.assertEqual(policy['over'], [4, 4, 4])
        self.assertEqual(policy['stops'], 2)
        self.assertEqual(report['eco']['oracle']['gm'], 1)

    def test_disqualify(self):
        for change in [dict(training_families=['eco']), dict(equality_passed=False),
                       dict(guarantee='probabilistic'), dict(basis_sha256='b'*64),
                       dict(budget_s=40), dict(peak_workers=2), dict(peak_bytes=120),
                       dict(elapsed_s=31), dict(status='unknown')]:
            with self.subTest(change=change), self.assertRaises(od.Finding):
                od.score(self.plan, self.rows[:3] + [dict(self.rows[3], **change)] + self.rows[4:])

    def test_incomplete_or_duplicate(self):
        for rows in (self.rows[:-1], self.rows + self.rows[:1]):
            with self.assertRaises(od.Finding):
                od.score(self.plan, rows)

    def test_short_family(self):
        for row in self.rows:
            row['elapsed_s'] = 0.29
        self.assertIsNone(od.score(self.plan, self.rows)['eco'])

    def test_no_forced_completion(self):
        for row in self.rows[:2]:
            row.update(status='timeout', basis_sha256=None)
        result = od.score(self.plan, self.rows)['eco']
        self.assertEqual(result['policy']['paired'], 3)
        self.assertEqual(result['oracle']['stops'], 1)
        self.assertEqual(result['oracle']['par2'], 15.75)


    def test_folds_and_repetitions(self):
        self.plan.update(rows={'a': 'eco', 'b': 'noon'}, repetitions=3)
        attempts = []
        for name, training in [('a', ['noon']), ('b', ['eco'])]:
            for rep in range(3):
                for row in self.rows:
                    r = dict(row, row=name, rep=rep, training_families=training)
                    if r['arm'] == 'policy':
                        r['elapsed_s'] = [1, 2, 20][rep] if name == 'a' else 1
                    attempts.append(r)
        report = od.score(self.plan, attempts)
        self.assertEqual(report['eco']['policy']['over'], [4, 0, 0])
        self.assertEqual(report['noon']['policy']['over'], [0, 0, 0])
        attempts[-1]['training_families'] = []
        with self.assertRaises(od.Finding):
            od.score(self.plan, attempts)

    def test_cli_statuses(self):
        with tempfile.TemporaryDirectory() as tmp:
            plan, records = Path(tmp)/'plan', Path(tmp)/'rows'
            command = [sys.executable, od.__file__, plan, records]
            plan.write_text(json.dumps(self.plan))
            for data, code in [('bad json', 2), ('', 1), ('\n'.join(map(json.dumps, self.rows)), 0)]:
                records.write_text(data)
                result = subprocess.run(command, text=True, capture_output=True)
                self.assertEqual(result.returncode, code, result.stderr)
                if code == 0:
                    self.assertIn('eco policy 4 0 12 12 12 12 4 4 4', result.stdout)

    def test_panel_and_held_out_controls(self):
        path = Path(od.__file__).parents[1] / 'research/1945-online/replay.py'
        output = subprocess.check_output([sys.executable, path], text=True)
        self.assertIn('| M42 panel | 27 | 7 | 0.999 | 1.076 | 0/0/0 |', output)
        self.assertIn('| 1850 ks | 24 | 2 | 11.927 | 368.711 |', output)
        self.assertIn('| 1858 sparse | 62 | 4 | 2.457 | 221.822 |', output)
        self.assertIn('Guards without a forced pair: 48 cells', output)


if __name__ == '__main__':
    unittest.main()
