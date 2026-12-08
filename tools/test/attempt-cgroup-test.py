#!/usr/bin/env python3
"""tools/attempt_cgroup.py over a synthetic cgroup and a fake user manager (#1729).

The live test at the end makes real scopes and is skipped unless ZEEBRA_ATTEMPT_CGROUP_LIVE=1: it
needs a user manager with the memory controller delegated, which CI does not have. It ends its
cgroup through `cgroup.kill`, not a kernel OOM kill, so it raises no desktop memory alert.
"""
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
import attempt_cgroup as ac  # noqa: E402

SCRIPT = TOOLS / 'attempt_cgroup.py'
MIB = 1 << 20
# Holds `mb` MiB in each of `kids` children that lead their own sessions, as a verifier would.
HOG = '''import subprocess, sys, time
mb, kids, hold = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
procs = [subprocess.Popen([sys.executable, __file__, str(mb), '0', str(hold)], start_new_session=True)
         for _ in range(kids)]
if not kids:
    block = bytearray(mb << 20)
    for i in range(0, len(block), 4096):
        block[i] = 1
    time.sleep(hold)
sys.exit(max([p.wait() for p in procs] or [0]))
'''


class FakeSystemd:
    """A user manager over a directory: the scope is `active` while its cgroup holds a process, and
    a write to `cgroup.kill` empties it, as the kernel would."""

    def __init__(self, root, unit, result='success'):
        self.path = f'/user.slice/{unit}.scope'
        self.directory = root / self.path.lstrip('/')
        self.directory.mkdir(parents=True)
        self.result, self.resets = result, []
        self.set(current=0, pids=[])

    def set(self, current=None, pids=None, oom_kill=None):
        if current is not None:
            (self.directory / 'memory.current').write_text(f'{current}\n')
            (self.directory / 'memory.peak').write_text(f'{current}\n')
        if pids is not None:
            (self.directory / 'cgroup.procs').write_text(''.join(f'{p}\n' for p in pids))
        if oom_kill is not None:
            (self.directory / 'memory.events').write_text(f'low 0\nhigh 3\nmax 0\noom 1\noom_kill {oom_kill}\n')

    def show(self, unit):
        if (self.directory / 'cgroup.kill').exists():
            self.set(pids=[])
        active = bool(ac.procs(self.directory))
        return dict(ActiveState='active' if active else ('failed' if self.result != 'success' else 'inactive'),
                    Result=self.result, ControlGroup=self.path if active else '')

    def reset(self, unit):
        self.resets.append(unit)


class AttemptCgroup(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix='attempt-cgroup-test-'))
        self.saved = dict(os.environ)
        os.environ['ZEEBRA_ATTEMPT_CGROUP_ROOT'] = str(self.tmp)

    def tearDown(self):
        os.environ.clear()
        os.environ.update(self.saved)
        shutil.rmtree(self.tmp)

    def watched(self, fake, cap, feed):
        """Run a watcher over `feed`, a list of (current, pids) states, one per poll."""
        watch = ac.Watch(fake.directory.name[:-len('.scope')], cap, fake, poll=0.01)
        for current, pids in feed:
            fake.set(current=current, pids=pids)
            watch.poll_once()
        return watch

    # The scope's properties carry the cap, a backstop above it, no swap, and a slice that is not app.slice.
    def test_the_scope_is_capped_outside_app_slice(self):
        argv = ac.prefix('u1', 256 * MIB, ac.own_slice('0::/user.slice/user@1.service/app.slice/x.scope\n'))
        self.assertEqual(argv[:8], ['systemd-run', '--user', '--scope', '--quiet', '--unit', 'u1', '--slice',
                                    'zbattempt.slice'])
        self.assertIn(f'MemoryHigh={256 * MIB}', argv)
        self.assertIn(f'MemoryMax={256 * MIB + 64 * MIB}', argv)
        self.assertIn('MemorySwapMax=0', argv)
        self.assertEqual(argv[-1], '--')
        self.assertEqual(ac.backstop(64 << 30), (64 << 30) + (4 << 30))
        self.assertEqual(ac.own_slice('0::/user.slice/user@1.service/zbbench.slice/run-1.scope\n'), 'zbbench.slice')

    # One read at the cap is not a breach; two in a row are.
    def test_a_breach_needs_two_reads_at_the_cap(self):
        self.assertFalse(ac.breach([100], 100))
        self.assertFalse(ac.breach([100, 99], 100))
        self.assertFalse(ac.breach([None, 100], 100))
        self.assertTrue(ac.breach([99, 100, 101], 100))

    # Two children that fit alone and exceed the cap together end as `memory-cap`, with nothing left behind.
    def test_children_over_the_cap_together_end_typed_and_clean(self):
        fake = FakeSystemd(self.tmp, 'u')
        watch = self.watched(fake, 100, [(40, [1, 2]), (70, [1, 2, 3]), (110, [1, 2, 3]), (112, [1, 2, 3])])
        self.assertEqual((fake.directory / 'cgroup.kill').read_text(), '1')
        record = ac.settle('u', 100, watch, fake, timeout=1, poll=0.01, slice_='zbattempt.slice')
        self.assertEqual((record['outcome'], record['stopped_by']), ('memory-cap', 'watcher'))
        self.assertEqual((record['memory_at_stop_bytes'], record['memory_peak_bytes']), (112, 112))
        self.assertEqual((record['descendants_left'], record['memory_cap_bytes']), (0, 100))
        self.assertEqual(fake.resets, ['u'])

    # Either child alone stays under the cap and is left to finish.
    def test_a_child_that_fits_alone_is_left_alone(self):
        fake = FakeSystemd(self.tmp, 'u')
        watch = self.watched(fake, 100, [(40, [1, 2]), (70, [1, 2]), (70, [1]), (0, [])])
        self.assertFalse((fake.directory / 'cgroup.kill').exists())
        record = ac.settle('u', 100, watch, fake, timeout=1, poll=0.01)
        self.assertEqual((record['outcome'], record['stopped_by'], record['descendants_killed']),
                         ('within-cap', None, 0))

    # A descendant that outlives the leader is killed and counted, and the outcome stays within-cap.
    def test_descendants_left_by_the_leader_are_killed(self):
        fake = FakeSystemd(self.tmp, 'u')
        watch = self.watched(fake, 100, [(10, [1, 7, 8])])
        fake.set(pids=[7, 8])
        record = ac.settle('u', 100, watch, fake, timeout=1, poll=0.01)
        self.assertEqual((record['outcome'], record['descendants_killed'], record['descendants_left']),
                         ('within-cap', 2, 0))

    # A cgroup the kill cannot empty is reported with what is left, not as clean.
    def test_survivors_are_reported(self):
        fake = FakeSystemd(self.tmp, 'u')
        watch = self.watched(fake, 100, [(10, [1, 7])])
        fake.show = lambda unit: dict(ActiveState='active', Result='success', ControlGroup=fake.path)
        record = ac.settle('u', 100, watch, fake, timeout=0.05, poll=0.01)
        self.assertEqual(record['descendants_left'], 2)

    # The backstop firing (a kernel kill) is still the typed outcome, attributed to the kernel.
    def test_a_kernel_kill_is_typed_too(self):
        fake = FakeSystemd(self.tmp, 'u', result='oom-kill')
        record = ac.settle('u', 100, None, fake, timeout=1, poll=0.01)
        self.assertEqual((record['outcome'], record['stopped_by']), ('memory-cap', 'kernel'))
        fake = FakeSystemd(self.tmp, 'v')
        fake.set(oom_kill=2)
        watch = self.watched(fake, 100, [(10, [1])])
        fake.set(pids=[])
        fake.show = lambda unit: dict(ActiveState='inactive', Result='success', ControlGroup=fake.path)
        self.assertEqual(ac.settle('v', 100, watch, fake, timeout=1, poll=0.01)['stopped_by'], 'kernel')

    # The watcher thread itself finds the cgroup, ends it at the cap, and stops when told.
    def test_the_watcher_thread_kills_at_the_cap(self):
        fake = FakeSystemd(self.tmp, 'u')
        fake.set(current=150, pids=[1, 2])
        watch = ac.Watch('u', 100, fake, poll=0.01)
        watch.start()
        for _ in range(200):
            if watch.breached:
                break
            ac.time.sleep(0.01)
        watch.stop()
        self.assertEqual(watch.breached, dict(memory_current_bytes=150))
        self.assertEqual(watch.peak, 150)

    # probe exits 0 with the memory controller delegated, 1 without it, 2 when it cannot read.
    def test_probe_has_three_outcomes(self):
        controllers = self.tmp / 'cgroup.controllers'
        controllers.write_text('cpuset cpu io memory pids\n')
        self.assertEqual(ac.probe(controllers), 0)
        controllers.write_text('cpuset cpu io pids\n')
        self.assertEqual(ac.probe(controllers), 1)
        self.assertEqual(ac.probe(self.tmp / 'missing'), 2)
        r = subprocess.run([sys.executable, str(SCRIPT), 'probe'], capture_output=True, text=True)
        self.assertEqual(r.returncode, 2, r.stderr)

    # Live: 96 MiB in one child fits a 160 MiB cap; in two it does not, and the attempt ends typed and empty.
    @unittest.skipUnless(os.environ.get('ZEEBRA_ATTEMPT_CGROUP_LIVE') == '1', 'set ZEEBRA_ATTEMPT_CGROUP_LIVE=1')
    def test_live_two_children_exceed_the_cap_together(self):
        os.environ.pop('ZEEBRA_ATTEMPT_CGROUP_ROOT')
        self.assertEqual(ac.probe(), 0)
        hog = self.tmp / 'hog.py'
        hog.write_text(HOG)

        def attempt(kids):
            r = subprocess.run([sys.executable, str(SCRIPT), 'run', '--memory-max', str(160 * MIB), '--',
                                sys.executable, str(hog), '96', str(kids), '2'], capture_output=True, text=True)
            return r.returncode, json.loads(r.stderr.strip().splitlines()[-1])

        rc, alone = attempt(1)
        self.assertEqual((rc, alone['outcome'], alone['descendants_left']), (0, 'within-cap', 0), alone)
        self.assertEqual(alone['slice'], 'zbattempt.slice')
        rc, both = attempt(2)
        self.assertNotEqual(rc, 0)
        self.assertEqual((both['outcome'], both['stopped_by'], both['descendants_left']),
                         ('memory-cap', 'watcher', 0), both)
        self.assertGreaterEqual(both['memory_at_stop_bytes'], 160 * MIB)


if __name__ == '__main__':
    unittest.main()
