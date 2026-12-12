#!/usr/bin/env python3
"""What a whole-box session's park does to an attempt's verdict (#1795, #1762).

The planned placement, `bench-reserve.sh`'s whole-box plan, real `cpu-context.sh` snapshots and
`bench_contamination.py`'s publication rules, over a synthetic /sys and /proc shaped like the bench
host: 8 CCDs of 8 cores, core c's sibling thread CPU c + 64. Each attempt is ten seconds.
"""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))
import bench_contamination as bc  # noqa: E402
import bench_placement as bp  # noqa: E402

JIFFIES = 1000  # ten seconds at USER_HZ
OWN = 900  # the solver's own busy jiffies on each of its CPUs
PARKED = 640  # the fenced slices' demand: 64% of one thread, the worst attempt of #1762


class ParkTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = Path(tempfile.mkdtemp(prefix='bench-park-test-'))
        cls.sys, cls.proc = cls.tmp / 'sys', cls.tmp / 'proc'
        (cls.proc / 'sys/kernel').mkdir(parents=True)
        (cls.proc / 'sys/kernel/osrelease').write_text('test\n')
        (cls.proc / 'loadavg').write_text('1.00 1.00 1.00 1/1 1\n')
        cls.sys.mkdir()
        (cls.sys / 'online').write_text('0-127\n')
        for c in range(128):
            core, ccd = c % 64, c % 64 // 8
            for d in ('cache/index3', 'topology', 'cpufreq'):
                (cls.sys / f'cpu{c}' / d).mkdir(parents=True)
            (cls.sys / f'cpu{c}/cache/index3/id').write_text(f'{ccd}\n')
            (cls.sys / f'cpu{c}/cache/index3/shared_cpu_list').write_text(f'{8 * ccd}-{8 * ccd + 7},{8 * ccd + 64}-{8 * ccd + 71}\n')
            (cls.sys / f'cpu{c}/topology/core_id').write_text(f'{core}\n')
            (cls.sys / f'cpu{c}/topology/thread_siblings_list').write_text(f'{core},{core + 64}\n')
            (cls.sys / f'cpu{c}/cpufreq/scaling_cur_freq').write_text('4000000\n')
        cls.saved = dict(os.environ)
        os.environ.update(ZEEBRA_CPU_CONTEXT_SYS=str(cls.sys), ZEEBRA_CPU_CONTEXT_PROC=str(cls.proc),
                          ZEEBRA_CPU_CONTEXT_CLASS=str(cls.tmp / 'class'), ZEEBRA_CPU_CONTEXT_TELEMETRY='0',
                          ZEEBRA_BENCHLOCK_DIR=str(cls.tmp / 'benchlock'), ZEEBRA_BENCH_RESERVE_SYS=str(cls.sys))
        cls.topo = bp.topology(cls.sys)
        cls.before = {}

    @classmethod
    def tearDownClass(cls):
        os.environ.clear()
        os.environ.update(cls.saved)
        shutil.rmtree(cls.tmp)

    def stat(self, busy):
        """Write /proc/stat with `busy` jiffies of `JIFFIES` on each CPU named, none on the others."""
        lines = [f'cpu{c} {busy.get(c, 0)} 0 0 {JIFFIES - busy.get(c, 0)} 0 0 0 0 0 0' for c in range(128)]
        (self.proc / 'stat').write_text('cpu  0 0 0 0 0 0 0 0 0 0\n' + '\n'.join(lines) + '\nintr 1\n')

    def parked_on(self, park=''):
        """The cpuset `bench-reserve.sh reserve --whole-box` gives the fenced slices."""
        r = subprocess.run(['bash', '-c', '. "$1"; br_whole_box_plan "$2"', 'plan', str(TOOLS / 'bench-reserve.sh'),
                            park], capture_output=True, text=True, check=True)
        return bp.expand(r.stdout.split('rest=')[1].strip())

    def attempt(self, cpus, foreign):
        """Metrics and publication verdict of a solver busy on `cpus` beside `foreign` busy jiffies per CPU."""
        mask = bp.compress(cpus)
        if mask not in self.before:
            (self.proc / 'stat').write_text(''.join(f'cpu{c} 0 0 0 0 0 0 0 0 0 0\n' for c in range(128)))
            self.before[mask] = bc.take_snapshot(mask)
        busy = {c: OWN for c in cpus}
        for c, jiffies in foreign.items():
            busy[c] = busy.get(c, 0) + jiffies
        self.stat(busy)
        metrics = bc.attempt_metrics(self.before[mask], bc.take_snapshot(mask),
                                     own_cpu_s=len(cpus) * OWN / bc.USER_HZ)
        return metrics, bc.attempt_verdict(metrics, 'publication')

    def seven_ccds(self):
        plan = bp.plan([56], [], self.topo, leave_ccds=1)
        park = self.parked_on(plan['park'])
        self.assertEqual(bp.compress(park), '56-63,120-127')
        return bp.expand(plan['masks']['56']['mask']), park

    # At 56 workers on seven CCDs the fenced slices' work on the eighth flags nothing.
    def test_the_park_does_not_flag_a_seven_ccd_attempt(self):
        cpus, park = self.seven_ccds()
        metrics, verdict = self.attempt(cpus, {park[-1]: PARKED})
        self.assertEqual(verdict, dict(contaminated=False, reasons=[], notes=[]))
        self.assertEqual(sorted(metrics['sibling_busy']), list(range(64, 120)))
        self.assertAlmostEqual(metrics['rest_load'], PARKED / JIFFIES)

    # At 64 workers the default park is the sibling of core 63, so the same work flags the attempt (#1762).
    def test_the_default_park_flags_a_64_worker_attempt(self):
        park = self.parked_on()
        self.assertEqual(park, [127])
        metrics, verdict = self.attempt(list(range(64)), {park[0]: PARKED})
        self.assertEqual(verdict['reasons'], ['sibling cpu 127 busy 64.0%'])
        self.assertIsNone(metrics['rest_load'])
        self.assertEqual(verdict['notes'], ['rest_load unavailable: using load1'])

    # A foreign process on a reserved sibling thread still flags a seven-CCD attempt.
    def test_a_foreign_process_on_a_sibling_is_still_flagged(self):
        cpus, park = self.seven_ccds()
        _, verdict = self.attempt(cpus, {park[-1]: PARKED, 64: 100})
        self.assertEqual(verdict['reasons'], ['sibling cpu 64 busy 10.0%'])

    # Foreign time on the solver's own CPUs still flags a seven-CCD attempt.
    def test_foreign_time_on_the_bench_cpus_is_still_flagged(self):
        cpus, park = self.seven_ccds()
        _, verdict = self.attempt(cpus, {park[-1]: PARKED, **{c: 80 for c in cpus}})
        self.assertEqual(verdict['reasons'], ['bench foreign busy 8.0%'])

    # Four busy CPUs on the parked CCD, a build beside the session, still flag it by the rest-load rule.
    def test_a_build_on_the_parked_ccd_is_still_flagged(self):
        cpus, park = self.seven_ccds()
        _, verdict = self.attempt(cpus, {c: JIFFIES for c in park[:4]})
        self.assertEqual(verdict['reasons'], ['rest load 4.00 >= 4'])


if __name__ == '__main__':
    unittest.main()
