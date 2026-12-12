#!/usr/bin/env python3
"""tools/bench_placement.py over a synthetic topology shaped like the bench host (#1729)."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))
import bench_placement as bp  # noqa: E402

SCRIPT = TOOLS / 'bench_placement.py'


def synthetic(root, ccds=8, cores=8):
    """`ccds` CCDs of `cores` cores; core c's sibling thread is CPU c + ccds*cores, as on the 5995WX."""
    n = ccds * cores
    root.mkdir(parents=True, exist_ok=True)
    (root / 'online').write_text(f'0-{2 * n - 1}\n')
    for c in range(2 * n):
        core = c % n
        (root / f'cpu{c}/cache/index3').mkdir(parents=True)
        (root / f'cpu{c}/topology').mkdir()
        (root / f'cpu{c}/cache/index3/id').write_text(f'{core // cores}\n')
        (root / f'cpu{c}/topology/thread_siblings_list').write_text(f'{core},{core + n}\n')


class Placement(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix='bench-placement-test-'))
        synthetic(self.tmp / 'sys')
        self.topo = bp.topology(self.tmp / 'sys')
        self.env = dict(os.environ, ZEEBRA_BENCH_RESERVE_SYS=str(self.tmp / 'sys'))

    def tearDown(self):
        shutil.rmtree(self.tmp)

    def problem(self, cpus, workers, **kw):
        return bp.placement_problem(bp.expand(cpus), workers, self.topo, **kw)

    def run_cli(self, *args, allowed=None):
        env = dict(self.env, **({'ZEEBRA_BENCH_PLACEMENT_ALLOWED': allowed} if allowed else {}))
        return subprocess.run([sys.executable, str(SCRIPT), *args], capture_output=True, text=True, env=env)

    # 32 and 64 workers on whole CCDs with every sibling thread idle are valid placements.
    def test_whole_ccd_placements_are_accepted(self):
        for cpus, workers in (('0', 1), ('8-15', 8), ('8-23', 16), ('0-31', 32), ('0-63', 64), ('16-19', 4)):
            self.assertIsNone(self.problem(cpus, workers), cpus)

    # A worker count that does not match its CPU list is refused.
    def test_worker_count_must_match_the_cpus(self):
        self.assertIn('64 workers need 64 distinct CPUs', self.problem('8-23', 64))

    # Two workers on one core's two threads are refused unless the arm is the SMT arm.
    def test_shared_cores_are_refused(self):
        self.assertIn('SMT siblings must stay idle', self.problem('8-15,72-79', 16))
        self.assertIsNone(self.problem('8-15,72-79', 16, smt=True))

    # Cores scattered over more CCDs than they need, or leaving two CCDs part-used, are refused.
    def test_scattered_cores_are_refused(self):
        self.assertIn('packs them onto 1', self.problem('0-3,8-11', 8))
        self.assertIn('partly used', self.problem('0-5,8-13', 12))

    # The 128-thread arm takes both threads of every core; a split core is refused.
    def test_the_smt_arm_takes_whole_cores(self):
        self.assertIsNone(self.problem('0-127', 128, smt=True))
        self.assertIn('split', self.problem('0-62,64-127', 127, smt=True))

    # A 64-worker launch confined to two CCDs fails: its CPUs are outside the launch's affinity.
    def test_a_launch_confined_to_two_ccds_is_refused(self):
        confined = set(bp.expand('8-23,72-87'))
        problem = self.problem('0-63', 64, allowed=confined)
        self.assertIn('outside the launch affinity 8-23,72-87 (32 CPUs)', problem)
        self.assertIsNone(self.problem('8-23', 16, allowed=confined))

    # An offline CPU is named, not silently dropped.
    def test_offline_cpus_are_refused(self):
        self.assertIn('not online', self.problem('120-135', 16))

    # `plan` orders run.cpus cores first, gives each count its mask, and names the whole-box session.
    def test_plan_gives_each_count_a_whole_ccd_mask(self):
        plan = bp.plan([1, 8, 16, 32, 64], [128], self.topo)
        self.assertEqual((plan['cpus'], plan['session'], plan['smt_workers']), ('0-127', 'whole-box', [128]))
        self.assertEqual(plan['masks']['32'], dict(mask='0-31', cpus=32, ccds=[0, 1, 2, 3], smt='idle'))
        self.assertEqual(plan['masks']['64']['ccds'], list(range(8)))
        self.assertEqual(plan['masks']['128'], dict(mask='0-127', cpus=128, ccds=list(range(8)), smt='paired'))
        self.assertNotIn('session', bp.plan([1, 8, 16, 32], [], self.topo))
        with self.assertRaises(ValueError):
            bp.plan([256], [], self.topo)

    # A topology whose sibling threads are numbered next to their cores still plans cores first.
    def test_plan_follows_the_topology_not_the_numbering(self):
        root = self.tmp / 'interleaved'
        root.mkdir()
        (root / 'online').write_text('0-7\n')
        for c in range(8):
            (root / f'cpu{c}/cache/index3').mkdir(parents=True)
            (root / f'cpu{c}/topology').mkdir()
            (root / f'cpu{c}/cache/index3/id').write_text(f'{c // 4}\n')
            (root / f'cpu{c}/topology/thread_siblings_list').write_text(f'{c - c % 2}-{c - c % 2 + 1}\n')
        plan = bp.plan([2, 4], [8], bp.topology(root))
        self.assertEqual(plan['cpus'], '0,2,4,6,1,3,5,7')
        self.assertEqual(plan['masks']['4']['mask'], '0,2,4,6')

    # Leaving one CCD out plans 56 workers on seven, with the eighth CCD as the park and the harness's CPUs.
    def test_plan_leaves_a_ccd_as_the_park(self):
        plan = bp.plan([1, 8, 16, 32, 56], [], self.topo, leave_ccds=1)
        self.assertEqual((plan['cpus'], plan['park'], plan['session']), ('0-63,120-127', '56-63,120-127', 'whole-box'))
        self.assertEqual(plan['masks']['56'], dict(mask='0-55', cpus=56, ccds=list(range(7)), smt='idle'))
        self.assertNotIn('park', bp.plan([1, 8, 16, 32, 64], [], self.topo))
        for workers, smt in (([64], []), ([56, 112], [112])):
            with self.assertRaises(ValueError):
                bp.plan(workers, smt, self.topo, leave_ccds=1)
        with self.assertRaises(ValueError):
            bp.plan([8], [], self.topo, leave_ccds=8)

    # A park is refused when it shares a CCD with an attempt's CPUs, as CPU 127 does at 64 workers (#1762).
    def test_a_park_shares_no_ccd_with_the_attempt(self):
        seven = bp.expand('0-55')
        self.assertIsNone(bp.park_problem(bp.expand('56-63,120-127'), seven, self.topo))
        self.assertIn('CCD 7', bp.park_problem([127], bp.expand('0-63'), self.topo))
        self.assertIn('CCD 6', bp.park_problem(bp.expand('112-127'), seven, self.topo))
        self.assertIn('not online', bp.park_problem([200], seven, self.topo))
        self.assertIn('empty', bp.park_problem([], seven, self.topo))

    # `plan --leave-ccds` prints the park, and `check --park` exits 1 for a park beside the attempt.
    def test_the_command_plans_and_checks_a_park(self):
        planned = self.run_cli('plan', '--workers', '32,56', '--leave-ccds', '1')
        self.assertEqual(planned.returncode, 0, planned.stderr)
        self.assertEqual(json.loads(planned.stdout)['park'], '56-63,120-127')
        ok = self.run_cli('check', '--workers', '56', '--cpus', '0-55', '--park', '56-63,120-127', allowed='0-127')
        self.assertEqual((ok.returncode, json.loads(ok.stdout)['park']), (0, '56-63,120-127'))
        beside = self.run_cli('check', '--workers', '64', '--cpus', '0-63', '--park', '127', allowed='0-127')
        self.assertEqual((beside.returncode, beside.stdout), (1, ''))
        self.assertIn('CCD 7', beside.stderr)
        self.assertEqual(self.run_cli('plan', '--workers', '64', '--leave-ccds', '1').returncode, 2)

    # The command exits 0 for a valid placement, 1 for a finding and 2 when it cannot read the topology.
    def test_check_has_three_outcomes(self):
        ok = self.run_cli('check', '--workers', '64', '--cpus', '0-63', allowed='0-127')
        self.assertEqual(ok.returncode, 0, ok.stderr)
        self.assertEqual(json.loads(ok.stdout), dict(mask='0-63', cpus=64, ccds=list(range(8)), smt='idle',
                                                     affinity='0-127'))
        confined = self.run_cli('check', '--workers', '64', '--cpus', '0-63', allowed='8-23,72-87')
        self.assertEqual(confined.returncode, 1)
        self.assertIn('refused', confined.stderr)
        self.assertEqual(confined.stdout, '')
        shutil.rmtree(self.tmp / 'sys' / 'cpu5')
        self.assertEqual(self.run_cli('check', '--workers', '1', '--cpus', '0').returncode, 2)
        self.assertEqual(self.run_cli('plan', '--workers', '1').returncode, 2)


if __name__ == '__main__':
    unittest.main()
