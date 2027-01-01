import hashlib
import importlib.machinery
import importlib.util
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import unittest

TOOLS = Path(__file__).resolve().parents[1]
BENCH_JOB = TOOLS / 'bench-job'
_loader = importlib.machinery.SourceFileLoader('bench_job', str(BENCH_JOB))
_spec = importlib.util.spec_from_loader('bench_job', _loader)
bj = importlib.util.module_from_spec(_spec)
_loader.exec_module(bj)
aj = bj.aj
ps = bj.ps
# No test reads the host's pinned store or its swept build cache; a test that needs one names its own.
os.environ['ZEEBRA_PINNED_STORE'] = '/nonexistent/zeebra-pinned-store'
os.environ['ZEEBRA_SWEPT_ROOT'] = '/nonexistent/zeebra-swept-root'

# A synthetic child: its first argument picks the behaviour, so one binary covers every outcome.
CHILD = '''#!/bin/sh
case "$1" in
  ok) echo '{"status":"ok"}' ;;
  emit) echo '{"selection_outcome":"'"$2"'","verified":'"$3"'}' ;;
  report) echo '{"status":"complete","basis_sha256":"'"$2"'","statistics":{"symbolic_ns":2000000,"elimination_ns":3000000}}' ;;
  fail) echo boom >&2; exit 1 ;;
  selfkill) kill -TERM $$ ;;
  sleep) exec sleep "$2" ;;
  once) [ -e "$2" ] && exit 0; : > "$2"; [ "$3" = fail ] && exit 1; exec sleep 30 ;;
  spin) i=0; while [ "$i" -lt "$2" ]; do i=$((i + 1)); done; echo '{"status":"ok"}' ;;
  beat) echo '{"schema":"zeebra-stage-heartbeat-v1","seq":4,"open_stage":"elimination"}' > "$2.tmp"
        mv "$2.tmp" "$2"; exec sleep "$3" ;;
esac
# zeebra-build-profile: profile=release; opt-level=3; lto=fat; codegen-units=1; debug-assertions=false; rustflags=none
'''
# The stamp `src/util/build_profile.rs` embeds in every artifact, for the two profiles of #1173; the
# default child above carries the pre-#1173 `release`, which was the fat build under its old name.
FAT = 'profile=release-fat; opt-level=3; lto=fat; codegen-units=1; debug-assertions=false; rustflags=none'
THIN = 'profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; rustflags=none'
SLOW = 'profile=release; opt-level=3; lto=off; codegen-units=16; debug-assertions=false; rustflags=none'
# The stamp since #1629, which records whether cargo compiled incrementally; THIN and FAT predate it.
THIN_NON_INCREMENTAL = THIN.replace('; rustflags', '; incremental=false; rustflags')
THIN_INCREMENTAL = THIN.replace('; rustflags', '; incremental=true; rustflags')
MODES = ('dev', 'publication')
# LANE_LOG records what each launch asked for; FAKE_GRANT is the lane a lane-offering run is given,
# as tools/benchlock.sh would export it.
FAKE_RESERVE = ('#!/bin/sh\n'
                'if [ "$1" = pause-runners ]; then [ -z "${PAUSE_LOG:-}" ] || echo pause >>"$PAUSE_LOG"; exit 0; fi\n'
                '[ "$1" = run ] || exit 64\ncpus="$3"\nshift 3\n'
                '[ -z "${RESERVE_LOG:-}" ] || echo "exclusive=${ZEEBRA_BENCH_RESERVE_EXCLUSIVE:-}" >"$RESERVE_LOG"\n'
                '[ -z "${LANE_LOG:-}" ] || echo "cpus=$cpus lanes=${ZEEBRA_BENCH_RESERVE_LANES:-}" >>"$LANE_LOG"\n'
                'unset ZEEBRA_BENCHLOCK_GRANTED\n'
                'if [ -z "${ZEEBRA_BENCH_RESERVE_EXCLUSIVE:-}" ]; then\n'
                '  ZEEBRA_BENCHLOCK_GRANTED="$cpus"\n'
                '  [ -z "${ZEEBRA_BENCH_RESERVE_LANES:-}" ] || ZEEBRA_BENCHLOCK_GRANTED="${FAKE_GRANT:-$cpus}"\n'
                '  export ZEEBRA_BENCHLOCK_GRANTED\nfi\n'
                'exec "$@"\n')
# A reservation with state, for `drain`: `status` reads it, `reserve` and `release` change and log it.
# The state file is the one `bench-reserve.sh` keeps, as far as its `ccds=` line.
DRAIN_RESERVE = ('#!/bin/sh\ncase "$1" in\n'
                 '  status) [ -e "$DRAIN_STATE" ]; exit ;;\n'
                 '  reserve) echo "reserve $2" >>"$DRAIN_LOG"; echo "ccds=$2" >"$DRAIN_STATE"; exit 0 ;;\n'
                 '  release) echo release >>"$DRAIN_LOG"; rm -f "$DRAIN_STATE"; exit 0 ;;\n'
                 '  run) ;;\n  *) exit 64 ;;\nesac\n'
                 'echo "run $2" >>"$DRAIN_LOG"\n[ -z "${DRAIN_RUN_RC:-}" ] || exit "$DRAIN_RUN_RC"\n'
                 '[ -n "${ZEEBRA_BENCH_RESERVE_EXCLUSIVE:-}" ] || export ZEEBRA_BENCHLOCK_GRANTED="$3"\n'
                 'shift 3\nexec "$@"\n')
COMMIT = 'c0ffee' * 6 + 'c0ff'
FIXTURE = TOOLS / 'test' / 'fixtures' / 'bench-job-competitive.json'
K4 = dict(problem='katsura-4', problem_digest='ab' * 32, family='katsura', task='reduced-grobner-basis',
          field=dict(name='GF(18446744069414584321)', characteristic=18446744069414584321, extension_degree=1,
                     defining_polynomial=None), order='grevlex', variable_count=5)
REFS = {'goldilocks/katsura-4': dict(basis_digest='d1', checked_against='Singular std, redSB',
                                     invariants=dict(basis_cardinality=2, leading_monomials=['x0^2', 'x1']))}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def bench_host_sysfs(sysfs):
    """A topology shaped like the bench host: 8 CCDs of 8 cores, each core's sibling 64 above."""
    sysfs.mkdir()
    (sysfs / 'online').write_text('0-127\n')
    for c in range(128):
        (sysfs / f'cpu{c}/cache/index3').mkdir(parents=True)
        (sysfs / f'cpu{c}/topology').mkdir()
        (sysfs / f'cpu{c}/cache/index3/id').write_text(f'{c % 64 // 8}\n')
        (sysfs / f'cpu{c}/topology/thread_siblings_list').write_text(f'{c % 64},{c % 64 + 64}\n')
    return sysfs


def scratch(prefix):
    """A temporary directory the pinned-store guard accepts. TMPDIR may sit where it refuses a store,
    as `$CARGO_TARGET_DIR/tmp` does for doctests; /tmp then (#2505)."""
    base = tempfile.gettempdir()
    if ps.refusal(Path(base) / prefix):
        base = '/tmp'
    return Path(tempfile.mkdtemp(prefix=prefix, dir=base))


class BenchJobTest(unittest.TestCase):
    def setUp(self):
        self.tmp = scratch('bench-job-test-')
        self.jobs = self.tmp / 'jobs'
        self.child = self.tmp / 'build' / 'child'
        self.child.parent.mkdir()
        self.child.write_text(CHILD)
        self.child.chmod(0o755)
        reserve = self.tmp / 'fake-reserve.sh'
        reserve.write_text(FAKE_RESERVE)
        reserve.chmod(0o755)
        context = self.tmp / 'fake-context.sh'
        context.write_text('echo \'{"fake":true}\'\n')
        # Cycle counting is off unless a test turns it on: it attaches a perf process to every attempt.
        self.env = dict(os.environ, ZEEBRA_BENCH_JOBS=str(self.jobs), ZEEBRA_BENCH_JOB_RESERVE=str(reserve),
                        ZEEBRA_CPU_CONTEXT=str(context), ZEEBRA_BENCH_PERF='', ZEEBRA_BENCH_JOB_BUILD_TURN='0')
        self.saved = dict(os.environ)
        os.environ.update(self.env)

    def tearDown(self):
        os.environ.clear()
        os.environ.update(self.saved)
        shutil.rmtree(self.tmp)

    def manifest(self, instances=(('i1', ['ok']), ('i2', ['ok'])), reps=2, retries=0, wall=30, **over):
        arm = lambda name: dict(name=name, commit=COMMIT, binary=str(self.child), sha256=sha(self.child),
                                build=dict(profile='release', flags='-C target-cpu=x86-64-v3',
                                           recipe=f'git archive {COMMIT} | tar -x -C src && cargo build --release'),
                                argv=['{a0}', '{a1}', '{a2}'])
        m = dict(schema=bj.SCHEMA, mode='dev', context=dict(issue=967, agent='test@branch'),
                 arms=[arm('a'), arm('b')],
                 instances=[dict(name=n, params=dict(zip(('a0', 'a1', 'a2'), list(a) + ['', '', '']))) for n, a in instances],
                 run=dict(workers=[1], cpus='0', repetitions=reps, interleave='rotate', seeds=[0], retries=retries,
                          limits=dict(wall_seconds=wall, kill_after_seconds=2, rss_bytes=None, live_bytes=None)))
        for k, v in over.items():
            m[k] = v
        return m

    def submit(self, manifest):
        path = self.tmp / 'manifest.json'
        path.write_text(json.dumps(manifest))
        return self.cli('submit', str(path))

    def cli(self, *args, check=None):
        r = subprocess.run([sys.executable, str(BENCH_JOB), *args], env=self.env, capture_output=True, text=True,
                           timeout=120)
        if check is not None:
            self.assertEqual(r.returncode, check, r.stderr)
        return r

    def job(self, manifest):
        r = self.submit(manifest)
        self.assertEqual(r.returncode, 0, r.stderr)
        return r.stdout.split()[-1]

    def state(self, job):
        return aj.load(self.jobs / job / 'journal')

    def background(self, job, *extra):
        return subprocess.Popen([sys.executable, str(BENCH_JOB), 'run', job, *extra], env=self.env,
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def wait_current(self, job, timeout=30):
        current = self.jobs / job / 'current.json'
        deadline = time.time() + timeout
        while time.time() < deadline:
            try:
                return json.loads(current.read_text())
            except (OSError, ValueError):
                time.sleep(0.05)
        self.fail('no attempt started')

    # Submit refuses a binary whose SHA-256 differs from the manifest, and an unknown mode.
    def test_submit_refuses_hash_mismatch_and_bad_mode(self):
        m = self.manifest()
        m['arms'][0]['sha256'] = '0' * 64
        r = self.submit(m)
        self.assertEqual(r.returncode, 64)
        self.assertIn('sha256', r.stderr)
        r = self.submit(self.manifest(mode='fast'))
        self.assertEqual(r.returncode, 64)
        self.assertIn('mode', r.stderr)
        self.assertFalse(any(p.is_dir() for p in self.jobs.glob('*')) if self.jobs.exists() else False)

    # Submit refuses an aggregate budget under one attempt's cap, which would run no attempt, and takes one equal to it (#1856).
    def test_submit_refuses_a_budget_smaller_than_one_attempt(self):
        m = self.manifest(wall=30)
        m['run']['limits']['aggregate_wall_seconds'] = 31
        r = self.submit(m)
        self.assertEqual(r.returncode, 64)
        self.assertIn('aggregate_wall_seconds 31 is under one attempt', r.stderr)
        self.assertIn('32', r.stderr)
        m['run']['limits']['aggregate_wall_seconds'] = 32
        self.assertEqual(self.submit(m).returncode, 0)

    # Submit refuses a binary inside a git checkout with uncommitted changes, and a recipe without git archive.
    def test_submit_refuses_dirty_tree_and_non_archive_recipe(self):
        repo = self.tmp / 'build'
        git = lambda *a: subprocess.run(['git', '-C', str(repo), *a], check=True, capture_output=True)
        git('init', '-q')
        git('-c', 'user.name=t', '-c', 'user.email=t@t', 'add', 'child')
        git('-c', 'user.name=t', '-c', 'user.email=t@t', 'commit', '-qm', 'x')
        (repo / 'child').write_text(CHILD + '\n')
        m = self.manifest()
        for arm in m['arms']:
            arm['sha256'] = sha(self.child)
        r = self.submit(m)
        self.assertEqual(r.returncode, 64)
        self.assertIn('dirty', r.stderr)
        shutil.rmtree(repo / '.git')
        m['arms'][1]['build']['recipe'] = 'cargo build --release'
        r = self.submit(m)
        self.assertEqual(r.returncode, 64)
        self.assertIn('git archive', r.stderr)

    # Submit copies the binary, names the job by the manifest digest, queues it, and refuses a resubmit.
    def test_submit_copies_and_queues(self):
        m = self.manifest()
        job = self.job(m)
        self.assertEqual(job, hashlib.sha256(bj.canonical(m)).hexdigest()[:12])
        self.assertEqual(sha(self.jobs / job / 'bin' / 'a' / 'child'), sha(self.child))
        self.assertIn(job, (self.jobs / 'queue').read_text())
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'queued')
        self.assertEqual(self.submit(m).returncode, 64)

    # A `started` file that names no runner reads as interrupted and does not raise (#2228).
    def test_status_reads_a_started_file_that_names_no_runner(self):
        job = self.job(self.manifest())
        for text in ('', '\n', 'not-a-pid 2026-01-01\n'):
            (self.jobs / job / 'started').write_text(text)
            self.assertEqual(bj.job_status(self.jobs / job)['state'], 'interrupted', repr(text))
        self.cli('resume', job, check=0)
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'done')

    # The runner's record appears whole: an exclusive write refuses a second runner and leaves no scratch file.
    def test_started_is_written_whole_and_exclusively(self):
        started = self.tmp / 'started'
        bj._write_started(started, exclusive=True)
        self.assertEqual(bj._started_pid(started), os.getpid())
        with self.assertRaises(FileExistsError):
            bj._write_started(started, exclusive=True)
        bj._write_started(started, exclusive=False)
        self.assertEqual(bj._started_pid(started), os.getpid())
        self.assertEqual([p.name for p in self.tmp.glob('started*')], ['started'])

    # The plan is a pure function of the manifest: instances x workers x seeds in turn, arms rotated per rep.
    def test_plan_is_deterministic(self):
        m = self.manifest(reps=3)
        cells = bj.expand(m)
        self.assertEqual(cells, bj.expand(json.loads(json.dumps(m))))
        self.assertEqual(len(cells), 3 * 2 * 2)
        self.assertEqual([c['arm'] for c in cells if c['instance'] == 'i1'], ['a', 'b', 'b', 'a', 'a', 'b'])
        self.assertEqual(bj.attempt_id('abc', 4, 1), 'abc:4:1')

    # A job runs to done, and resuming a finished job repeats nothing.
    def test_run_then_resume_repeats_nothing(self):
        job = self.job(self.manifest())
        self.cli('run', job, check=0)
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'done')
        self.cli('resume', job, check=0)
        state = self.state(job)
        self.assertEqual([a['status'] for a in state['attempts']], ['ok'] * 8)
        self.assertEqual(state['stop']['reason'], 'complete')
        self.assertEqual(state['attempts'][0]['metadata']['attempt_id'], f'{job}:0:0')
        self.assertEqual(state['attempts'][0]['stdout'], b'{"status":"ok"}\n')

    # A runner killed mid-attempt resumes from the first index without a recorded exit, duplicating none.
    def test_sigkill_then_resume_completes_without_duplicates(self):
        job = self.job(self.manifest(instances=(('i1', ['sleep', '0.4']), ('i2', ['ok']))))
        proc = self.background(job)
        deadline = time.time() + 30
        while time.time() < deadline:
            current = self.wait_current(job)
            if current['index'] >= 2:
                break
            time.sleep(0.05)
        os.kill(current['runner_pid'], signal.SIGKILL)
        proc.wait(timeout=30)
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'interrupted')
        self.cli('resume', job, check=0)
        state = self.state(job)
        self.assertEqual(sorted(a['index'] for a in state['attempts']), list(range(8)))
        self.assertTrue(all(a['status'] == 'ok' and a['try'] == 0 for a in state['attempts']))

    # Cancel stops a running attempt by SIGINT, journals a stop, and resume needs --force-uncancel.
    def test_cancel_records_stop_and_blocks_resume(self):
        marker = self.tmp / 'marker'
        job = self.job(self.manifest(instances=(('i1', ['once', str(marker)]),), reps=1))
        proc = self.background(job)
        self.wait_current(job)
        started = time.time()
        self.cli('cancel', job, check=0)
        proc.wait(timeout=30)
        self.assertLess(time.time() - started, 12)
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'cancelled')
        state = self.state(job)
        self.assertEqual(state['stop']['reason'], 'cancelled')
        self.assertEqual(state['attempts'][0]['status'], 'cancelled')
        self.assertNotEqual(self.cli('resume', job).returncode, 0)
        self.cli('resume', job, '--force-uncancel', check=0)
        state = self.state(job)
        self.assertEqual([(a['index'], a['try'], a['status']) for a in state['attempts']],
                         [(0, 0, 'cancelled'), (0, 1, 'ok'), (1, 0, 'ok')])
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'done')

    # A child past its wall limit is stopped by timeout and journaled as a timeout, not a failure.
    def test_timeout_is_journaled(self):
        job = self.job(self.manifest(instances=(('i1', ['sleep', '20']),), reps=1, wall=1))
        self.cli('run', job, check=0)
        attempts = self.state(job)['attempts']
        self.assertEqual([a['status'] for a in attempts], ['timeout', 'timeout'])
        # 124 when the child honours timeout's SIGINT; ubuntu-latest's timeout/sleep reach --kill-after (137).
        self.assertIn(attempts[0]['metadata']['exit'], (124, 137))

    # #1907: an attempt killed at its wall leaves its last stage heartbeat in the exit metadata, from
    # the per-cell file `{heartbeat}` names; an attempt that writes none records none.
    def test_a_killed_attempt_keeps_its_last_heartbeat(self):
        m = self.manifest(instances=(('i1', ['beat', '{heartbeat}', '20']),), reps=1, wall=1)
        m['arms'] = m['arms'][:1]
        m['arms'][0]['argv'] = ['beat', '{heartbeat}', '20']
        job = self.job(m)
        self.cli('run', job, check=0)
        attempt, = self.state(job)['attempts']
        self.assertEqual(attempt['status'], 'timeout')
        beat = attempt['metadata']['heartbeat']
        self.assertEqual((beat['schema'], beat['seq'], beat['open_stage']),
                         ('zeebra-stage-heartbeat-v1', 4, 'elimination'))
        cell = dict(arm='a', instance='w/i1', workers=8, seed=0, rep=1)
        path = bj.heartbeat_path(Path('/job'), cell)
        self.assertEqual(path, Path('/job/heartbeats/a-w_i1-8-0-1.json'))
        self.assertNotEqual(path, bj.heartbeat_path(Path('/job'), dict(cell, rep=2)))
        self.assertIsNone(bj.take_heartbeat(self.tmp / 'absent.json'))
        torn = self.tmp / 'torn.json'
        torn.write_text('{"schema":')
        self.assertEqual(bj.take_heartbeat(torn), dict(unreadable='{"schema":'))
        plain = self.job(self.manifest(instances=(('i1', ['ok']),), reps=1))
        self.cli('run', plain, check=0)
        self.assertNotIn('heartbeat', self.state(plain)['attempts'][0]['metadata'])
        self.assertFalse((self.jobs / plain / 'heartbeats').exists())

    # Failed tries are retried up to the manifest's budget and every try is kept with its output.
    def test_failures_are_preserved_and_retried(self):
        marker = self.tmp / 'flaky'
        job = self.job(self.manifest(instances=(('bad', ['fail']), ('flaky', ['once', str(marker), 'fail'])),
                                     reps=1, retries=1))
        self.cli('run', job, check=0)
        rows = [(a['cell']['instance'], a['cell']['arm'], a['try'], a['status']) for a in self.state(job)['attempts']]
        self.assertEqual(rows, [('bad', 'a', 0, 'failed'), ('bad', 'a', 1, 'failed'),
                                ('bad', 'b', 0, 'failed'), ('bad', 'b', 1, 'failed'),
                                ('flaky', 'a', 0, 'failed'), ('flaky', 'a', 1, 'ok'), ('flaky', 'b', 0, 'ok')])
        self.assertEqual(self.state(job)['attempts'][0]['stderr'], b'boom\n')
        self.assertEqual(bj.job_status(self.jobs / job)['outcomes'], dict(failed=5, ok=2))

    # A byte changed in a submitted binary makes the next attempt refuse with a typed stop record.
    def test_tampered_binary_is_refused(self):
        job = self.job(self.manifest())
        copy = self.jobs / job / 'bin' / 'b' / 'child'
        copy.chmod(0o755)
        copy.write_bytes(copy.read_bytes() + b'#')
        r = self.cli('run', job, check=3)
        self.assertIn('binary-mismatch', r.stderr)
        state = self.state(job)
        self.assertEqual(state['stop']['reason'], 'binary-mismatch')
        self.assertEqual(state['stop']['arm'], 'b')
        self.assertEqual(len(state['attempts']), 0)
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'failed')

    # #2272: a job whose binary copy is gone stops before its first attempt with a typed reason.
    def test_a_missing_binary_is_refused_before_the_first_attempt(self):
        job = self.job(self.manifest())
        (self.jobs / job / 'bin' / 'b' / 'child').unlink()
        r = self.cli('run', job, check=3)
        self.assertIn('binary-missing', r.stderr)
        state = self.state(job)
        self.assertEqual((state['stop']['reason'], state['stop']['arm']), ('binary-missing', 'b'))
        self.assertEqual(state['stop']['boundary'], 'before-first-attempt')
        self.assertEqual(state['attempts'], [])
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'failed')
        self.assertIn('is stopped: binary-missing', self.cli('resume', job, check=3).stderr)

    # A missing or changed input copy is refused the same way, naming the instance.
    def test_a_missing_or_changed_input_is_refused_before_the_first_attempt(self):
        src = self.tmp / 'in.ms'
        src.write_text('x,y\n7\nx+y\n')
        for damage, reason in ((Path.unlink, 'input-missing'), (lambda p: p.write_text('x\n'), 'input-mismatch')):
            m = self.manifest(reps=1, instances=(('i1', ['ok']), (reason, ['ok'])))
            m['instances'][1]['inputs'] = dict(ms=dict(path=str(src), sha256=sha(src)))
            job = self.job(m)
            copied = self.jobs / job / 'inputs' / reason / 'ms' / 'in.ms'
            copied.chmod(0o644)
            damage(copied)
            self.assertIn(reason, self.cli('run', job, check=3).stderr)
            stop = self.state(job)['stop']
            self.assertEqual((stop['reason'], stop['instance'], stop['input']), (reason, reason, 'ms'))
            self.assertEqual(self.state(job)['attempts'], [])

    def pinned(self):
        driver = self.tmp / 'build' / 'grobx-driver'
        driver.write_text('#!/bin/sh\necho driver\n')
        driver.chmod(0o755)
        m = self.manifest(reps=1, instances=(('i1', ['ok']),))
        m['arms'][1]['pinned'] = dict(driver=dict(path=str(driver), sha256=sha(driver)))
        m['arms'][1]['argv'] = ['ok', '{pinned[driver]}']
        return m, driver

    # #2272: a file an arm runs beside its binary (a comparand's driver) is declared, copied, hashed and templated.
    def test_pinned_files_are_copied_and_templated(self):
        m, driver = self.pinned()
        job = self.job(m)
        copied = self.jobs / job / 'bin' / 'b' / 'pinned' / 'driver' / 'grobx-driver'
        self.assertEqual(sha(copied), sha(driver))
        self.assertTrue(os.access(copied, os.X_OK))
        cell = next(c for c in bj.expand(m) if c['arm'] == 'b')
        self.assertEqual(bj.argv(m, cell, self.jobs / job)[-1], str(copied))
        self.cli('run', job, check=0)
        self.assertEqual([a['status'] for a in self.state(job)['attempts']], ['ok', 'ok'])
        m['arms'][1]['pinned']['driver']['sha256'] = '0' * 64
        with self.assertRaisesRegex(bj.JobError, 'pinned driver'):
            bj.validate(m)
        m['arms'][1]['pinned'] = {'a/b': dict(path=str(driver), sha256=sha(driver))}
        with self.assertRaisesRegex(bj.JobError, 'plain keys'):
            bj.validate(m)
        m['arms'][1]['pinned'] = {}
        with self.assertRaisesRegex(bj.JobError, 'unknown field'):
            bj.validate(m)

    # A job whose pinned driver is gone or changed stops before its first attempt, not seconds into a cell.
    def test_a_missing_or_changed_pinned_file_is_refused_before_the_first_attempt(self):
        for damage, reason in ((Path.unlink, 'pinned-missing'), (lambda p: p.write_text('x\n'), 'pinned-mismatch')):
            m, _ = self.pinned()
            m['context']['job'] = reason
            job = self.job(m)
            copied = self.jobs / job / 'bin' / 'b' / 'pinned' / 'driver' / 'grobx-driver'
            copied.chmod(0o755)
            damage(copied)
            self.assertIn(reason, self.cli('run', job, check=3).stderr)
            stop = self.state(job)['stop']
            self.assertEqual((stop['reason'], stop['arm'], stop['pinned']), (reason, 'b', 'driver'))
            self.assertEqual(self.state(job)['attempts'], [])

    # Submit refuses an argv that names a file under the swept build cache: the job would not copy it.
    def test_submit_refuses_an_uncopied_file_under_the_swept_cache(self):
        swept = self.tmp / 'cargo-target'
        driver = swept / 'zeebra-2151-driver' / 'grobx-driver'
        driver.parent.mkdir(parents=True)
        driver.write_text('#!/bin/sh\n')
        self.env['ZEEBRA_SWEPT_ROOT'] = str(swept)
        m = self.manifest(reps=1)
        m['arms'][0]['argv'] = ['ok', '--binary', str(driver)]
        r = self.submit(m)
        self.assertEqual(r.returncode, 64)
        self.assertIn('arm.pinned', r.stderr)
        m['arms'][0]['argv'] = ['ok', '--work-dir', str(swept / 'zeebra-2151-driver')]
        self.assertEqual(self.submit(m).returncode, 0)

    # A binary, pinned file or input whose path is gone is taken from the pinned store by its hash.
    def test_submit_resolves_a_missing_file_from_the_pinned_store(self):
        m, driver = self.pinned()
        src = self.tmp / 'in.ms'
        src.write_text('x,y\n7\nx+y\n')
        m['instances'][0]['inputs'] = dict(ms=dict(path=str(src), sha256=sha(src)))
        digests = dict(child=sha(self.child), driver=sha(driver), ms=sha(src))
        store = self.tmp / 'pinned'
        for path in (self.child, driver, src):
            ps.put(path, root=store)
            path.unlink()
        r = self.submit(m)
        self.assertEqual(r.returncode, 64)
        self.assertIn('pinned store', r.stderr)
        self.env['ZEEBRA_PINNED_STORE'] = str(store)
        r = self.submit(m)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn('from the pinned store', r.stderr)
        job = self.jobs / r.stdout.split()[-1]
        self.assertEqual(sha(job / 'bin' / 'a' / 'child'), digests['child'])
        self.assertEqual(sha(job / 'bin' / 'b' / 'pinned' / 'driver' / 'grobx-driver'), digests['driver'])
        self.assertEqual(sha(job / 'inputs' / 'i1' / 'ms' / 'in.ms'), digests['ms'])
        self.assertEqual(json.loads((job / 'builds.json').read_text())['a'], bj.embedded_profiles(job / 'bin' / 'a' / 'child'))
        self.cli('run', job.name, check=0)
        for d, _, _ in os.walk(store):
            os.chmod(d, 0o755)

    # run --next takes the oldest queued job and leaves the rest queued.
    def test_run_next_takes_the_oldest(self):
        first = self.job(self.manifest(reps=1))
        second = self.job(self.manifest(reps=2))
        self.cli('run', '--next', check=0)
        self.assertEqual(bj.job_status(self.jobs / first)['state'], 'done')
        self.assertEqual(bj.job_status(self.jobs / second)['state'], 'queued')
        self.assertIn(second, self.cli('status', check=0).stdout)

    def drain_env(self, reserved=None):
        """A reservation the drain can take and release, logging each call to `drain.log`, over the
        bench host's topology. `reserved` names the CCDs of one that stands already."""
        reserve, state = self.tmp / 'drain-reserve.sh', self.tmp / 'reserved'
        reserve.write_text(DRAIN_RESERVE)
        reserve.chmod(0o755)
        if reserved:
            state.write_text(f'ccds={reserved}\n')
        self.env.update(ZEEBRA_BENCH_JOB_RESERVE=str(reserve), DRAIN_STATE=str(state),
                        ZEEBRA_BENCH_RESERVE_STATE=str(state), DRAIN_LOG=str(self.tmp / 'drain.log'),
                        ZEEBRA_BENCH_RESERVE_SYS=str(bench_host_sysfs(self.tmp / 'drain-sys')),
                        ZEEBRA_BENCH_JOB_CODE_SETTLE='0.1')
        os.environ.update(self.env)

    def drain_log(self):
        log = self.tmp / 'drain.log'
        return log.read_text().split() if log.exists() else []

    def marked(self, manifest):
        r = self.submit_args(manifest, '--unattended')
        self.assertEqual(r.returncode, 0, r.stderr)
        return r.stdout.split()[-1]

    def submit_args(self, manifest, *args):
        path = self.tmp / 'manifest.json'
        path.write_text(json.dumps(manifest))
        return self.cli('submit', *args, str(path))

    # A drain runs the jobs submitted as unattended, oldest first, and leaves an unmarked job queued.
    def test_drain_runs_unattended_jobs_in_submit_order(self):
        self.drain_env()
        first = self.marked(self.manifest(reps=1))
        held = self.job(self.manifest(reps=2))
        second = self.marked(self.manifest(reps=3))
        self.cli('drain', '--once', check=0)
        self.assertEqual([bj.job_status(self.jobs / j)['state'] for j in (first, held, second)],
                         ['done', 'queued', 'done'])
        self.assertEqual([w for w in self.drain_log() if w.startswith('bench-job-')],
                         [bj.lock_owner(first), bj.lock_owner(second)])
        self.assertIn('ok', (self.jobs / f'{first}.log').read_text())

    # A drain takes the reservation for its jobs and releases it once the queue is empty.
    def test_drain_takes_and_releases_its_own_reservation(self):
        self.drain_env()
        job = self.marked(self.manifest(reps=1))
        self.cli('drain', '--once', check=0)
        self.assertEqual(self.drain_log(), ['reserve', '0', 'run', bj.lock_owner(job), 'release'])

    # A reservation that stood before the drain is used and left standing.
    def test_drain_leaves_a_reservation_it_did_not_take(self):
        self.drain_env(reserved='0')
        job = self.marked(self.manifest(reps=1))
        self.cli('drain', '--once', check=0)
        self.assertEqual(self.drain_log(), ['run', bj.lock_owner(job)])

    # With nothing to run, a drain touches no reservation.
    def test_drain_of_an_empty_queue_reserves_nothing(self):
        self.drain_env()
        self.job(self.manifest(reps=1))
        self.cli('drain', '--once', check=0)
        self.assertEqual(self.drain_log(), [])

    # A publication job is not started while its start conditions fail: no reservation, no journal record, exit 1.
    def test_drain_holds_a_publication_job_while_the_machine_is_busy(self):
        self.drain_env()
        self.fake_context(compilers=1)
        job = self.marked(self.manifest(mode='publication', reps=1))
        r = self.cli('drain', '--once', check=1)
        self.assertIn('1 compiler process(es)', r.stdout)
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'queued')
        self.assertEqual(self.drain_log(), [])
        self.assertEqual(self.state(job)['stops'], [])
        self.fake_context()
        self.cli('drain', '--once', check=0)
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'done')

    # A job stopped mode-refused is resumed by the drain once the machine is quiet.
    def test_drain_resumes_a_refused_job(self):
        self.drain_env(reserved='0')
        self.fake_context(compilers=1)
        job = self.job(self.manifest(mode='publication', reps=1))
        self.cli('run', job, check=bj.EXIT_REFUSED)
        self.cli('unattended', job, check=0)
        self.fake_context()
        self.cli('drain', '--once', check=0)
        state = self.state(job)
        self.assertEqual([s['reason'] for s in state['stops']], ['mode-refused', 'complete'])
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'done')

    # `unattended --off` withdraws a job from the drain.
    def test_unattended_off_withdraws_a_job(self):
        self.drain_env()
        job = self.marked(self.manifest(reps=1))
        self.cli('unattended', job, '--off', check=0)
        self.cli('drain', '--once', check=0)
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'queued')

    # A second drain exits busy while the first holds the lock.
    def test_only_one_drain_runs(self):
        self.drain_env()
        self.jobs.mkdir(parents=True, exist_ok=True)
        with open(self.jobs / 'drain.lock', 'a') as lock:
            bj.fcntl.flock(lock, bj.fcntl.LOCK_EX)
            self.cli('drain', '--once', check=bj.EXIT_BUSY)

    # A job whose runner fails to start is not taken again, so a broken job cannot loop.
    def test_drain_does_not_retry_a_job_that_failed_to_start(self):
        self.drain_env()
        job = self.marked(self.manifest(reps=1))
        self.env['DRAIN_RUN_RC'] = '64'
        r = self.cli('drain', '--once', check=0)
        self.assertIn(f'{job} run rc=64', r.stdout)
        self.assertEqual(self.drain_log().count('run'), 1)

    def busy_context(self, snapshots):
        """A context that reports one compiler for the first `snapshots` reads and a quiet machine after."""
        busy, count = self.tmp / 'busy-context.json', self.tmp / 'context-reads'
        self.fake_context(compilers=1)
        busy.write_text((self.tmp / 'fake-context.sh').read_text().split("'")[1])
        self.fake_context()
        quiet = (self.tmp / 'fake-context.sh').read_text()
        (self.tmp / 'fake-context.sh').write_text(
            f'n=$(cat "{count}" 2>/dev/null || echo 0)\necho $((n + 1)) >"{count}"\n'
            f'if [ "$n" -lt {snapshots} ]; then cat "{busy}"; exit 0; fi\n{quiet}')

    # A job held at the top of a pass is started as soon as the job before it ends, ahead of newer jobs (#1623).
    def test_drain_retries_a_held_job_before_newer_ones(self):
        self.drain_env()
        self.busy_context(snapshots=1)
        held = self.marked(self.manifest(mode='publication', reps=1))
        second = self.marked(self.manifest(reps=2))
        newest = self.marked(self.manifest(reps=3))
        r = self.cli('drain', '--once', check=0)
        self.assertIn(f'{held} held: 1 compiler process(es)', r.stdout)
        self.assertEqual([w for w in self.drain_log() if w.startswith('bench-job-')],
                         [bj.lock_owner(second), bj.lock_owner(held), bj.lock_owner(newest)])
        self.assertEqual([bj.job_status(self.jobs / j)['state'] for j in (held, second, newest)], ['done'] * 3)

    def on_cpus(self, cpus, **over):
        m = self.manifest(reps=1, **over)
        m['run']['cpus'] = cpus
        return m

    # The drain reserves the CCDs a job's run.cpus lie on, not a fixed default (#2421).
    def test_drain_reserves_the_ccds_a_job_names(self):
        self.drain_env()
        job = self.marked(self.on_cpus('8-39'))
        self.cli('drain', '--once', check=0)
        self.assertEqual(self.drain_log(), ['reserve', '1,2,3,4', 'run', bj.lock_owner(job), 'release'])
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'done')

    # A reservation the drain took is widened for a later job on other CCDs, and released once.
    def test_drain_widens_its_own_reservation(self):
        self.drain_env()
        first, second = self.marked(self.on_cpus('8-23')), self.marked(self.on_cpus('24-39'))
        self.cli('drain', '--once', check=0)
        self.assertEqual(self.drain_log(), ['reserve', '1,2', 'run', bj.lock_owner(first), 'reserve', '1,2,3,4',
                                            'run', bj.lock_owner(second), 'release'])

    # A reservation the drain did not take is not widened: a job outside it is held and stays queued.
    def test_drain_holds_a_job_outside_a_reservation_it_did_not_take(self):
        self.drain_env(reserved='1,2')
        job = self.marked(self.on_cpus('24-39'))
        r = self.cli('drain', '--once', check=1)
        self.assertIn(f'{job} held: CPUs 24-39 are on CCDs 3,4, outside the reservation of CCDs 1,2', r.stdout)
        self.assertEqual(self.drain_log(), [])
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'queued')

    # A job that names every CCD without a whole-box session is held: the drain never takes the whole box for it.
    def test_drain_never_reserves_every_ccd_outside_a_session(self):
        self.drain_env()
        job = self.marked(self.on_cpus('0-63'))
        r = self.cli('drain', '--once', check=1)
        self.assertIn(f'{job} held: CPUs 0-63 are on every CCD', r.stdout)
        self.assertEqual(self.drain_log(), [])
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'queued')

    # A job whose stored manifest the drain's code cannot expand is left queued with the reason, and nothing is reserved (#2421).
    def test_drain_leaves_a_job_it_cannot_validate_queued(self):
        self.drain_env()
        job = self.marked(self.manifest(reps=1))
        stored = self.jobs / job / 'manifest.json'
        m = json.loads(stored.read_text())
        m['arms'][0]['argv'] = ['{newer[field]}']
        stored.chmod(0o644)
        stored.write_text(json.dumps(m))
        r = self.cli('drain', '--once', check=1)
        self.assertIn(f"{job} held: this drain's code cannot run the manifest", r.stdout)
        self.assertIn("unknown field 'newer'", r.stdout)
        self.assertEqual(self.drain_log(), [])
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'queued')

    def copied_tools(self):
        """A copy of tools/ a test may edit, as a checkout the drain runs from."""
        tools = self.tmp / 'checkout' / 'tools'
        shutil.copytree(TOOLS, tools, ignore=shutil.ignore_patterns('test', '__pycache__', 'target'))
        return tools / 'bench-job'

    def drain_from(self, script):
        out = open(self.tmp / 'drain.out', 'w')
        drain = subprocess.Popen([sys.executable, str(script), 'drain', '--poll', '0.2'], env=self.env, stdout=out,
                                 stderr=subprocess.STDOUT)
        self.addCleanup(lambda: (drain.kill(), drain.wait(), out.close()))
        self.until(lambda: 'asleep' in (self.tmp / 'drain.out').read_text(), 'the drain never slept')
        return drain

    # A drain whose script changes on disk execs the new code between passes, in the same process and
    # without letting go of drain.lock, and then runs a job only the new code can run (#2421).
    def test_drain_execs_code_that_changed_on_disk(self):
        self.drain_env()
        script = self.copied_tools()
        drain = self.drain_from(script)
        text = lambda: (self.tmp / 'drain.out').read_text()
        self.assertEqual(text().count(' started: '), 1)
        script.write_text(script.read_text().replace("rep=cell['rep'],", "rep=cell['rep'], newer=dict(field='ok'),", 1))
        self.until(lambda: text().count(' started: ') == 2, 'the drain kept its old code')
        self.assertIn('the code on disk changed', text())
        self.cli('drain', '--once', check=bj.EXIT_BUSY)
        job = self.marked(self.manifest(reps=1))
        m = self.manifest(reps=3)
        m['arms'][0]['argv'] = ['{newer[field]}']
        self.assertEqual(subprocess.run([sys.executable, str(script), 'submit', '--unattended', self.write(m)],
                                        env=self.env, capture_output=True).returncode, 0)
        self.until(lambda: text().count('state=done') == 2, 'the new code ran no job')
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'done')
        drain.send_signal(signal.SIGTERM)
        self.assertEqual(drain.wait(timeout=20), 0)
        self.assertEqual(drain.pid, int(text().split(' started: pid ')[2].split()[0]))

    # Code on disk that does not start is not exec'd: the drain says so once and keeps running.
    def test_drain_keeps_its_code_when_the_code_on_disk_is_broken(self):
        self.drain_env()
        script = self.copied_tools()
        drain = self.drain_from(script)
        text = lambda: (self.tmp / 'drain.out').read_text()
        script.write_text(script.read_text() + 'def broken(:\n')
        self.until(lambda: 'does not start' in text(), 'the drain said nothing of the broken code')
        time.sleep(1)
        self.assertEqual((text().count('does not start'), text().count(' started: ')), (1, 1))
        self.assertIsNone(drain.poll())
        drain.send_signal(signal.SIGTERM)
        self.assertEqual(drain.wait(timeout=20), 0)

    def write(self, manifest):
        path = self.tmp / 'manifest.json'
        path.write_text(json.dumps(manifest))
        return str(path)

    def sleeping_drain(self, *args):
        """A drain without `--once`, returned once its first pass has ended and it is asleep."""
        out = open(self.tmp / 'drain.out', 'w')
        drain = subprocess.Popen([sys.executable, str(BENCH_JOB), 'drain', *args], env=self.env, stdout=out,
                                 stderr=subprocess.STDOUT)
        self.addCleanup(lambda: (drain.kill(), drain.wait(), out.close()))
        self.until(lambda: 'asleep' in (self.tmp / 'drain.out').read_text(), 'the drain never slept')
        return drain

    def until(self, done, why, timeout=20):
        deadline = time.time() + timeout
        while time.time() < deadline:
            if done():
                return
            time.sleep(0.05)
        self.fail(why() if callable(why) else why)

    # A job submitted while the drain sleeps on a 300 s poll starts within seconds (#1698).
    def test_drain_wakes_for_a_job_submitted_while_it_sleeps(self):
        self.drain_env()
        drain = self.sleeping_drain('--poll', '300')
        job = self.marked(self.manifest(reps=1))
        self.until(lambda: bj.job_status(self.jobs / job)['state'] == 'done', 'the drain slept through a submit')
        drain.send_signal(signal.SIGTERM)
        self.assertEqual(drain.wait(timeout=20), 0)

    # A job marked unattended after its submit wakes the drain too (#1698).
    def test_drain_wakes_for_a_job_marked_unattended_while_it_sleeps(self):
        self.drain_env()
        job = self.job(self.manifest(reps=1))
        self.sleeping_drain('--poll', '300')
        self.cli('unattended', job, check=0)
        self.until(lambda: bj.job_status(self.jobs / job)['state'] == 'done', 'the drain slept through the mark')

    # A held job is tried again every `--held-poll`, not every `--poll`, and its reason is said once (#1698).
    def test_drain_retries_a_held_job_sooner_than_the_poll(self):
        self.drain_env()
        self.busy_context(snapshots=3)
        job = self.marked(self.manifest(mode='publication', reps=1))
        self.sleeping_drain('--poll', '300', '--held-poll', '0.2')
        output = lambda: (self.tmp / 'drain.out').read_text()
        status = lambda: bj.job_status(self.jobs / job)
        self.until(
            lambda: f'{job} run rc=' in output(),
            lambda: (f'the held job waited for the poll; job status: '
                     f'{status()}\ndrain output:\n{output()}'),
        )
        self.assertEqual(output().count('held: 1 compiler process(es)'), 1)

    def needing_quiet(self):
        r = self.cli('quiet-needed')
        self.assertIn(r.returncode, (0, 1), r.stderr)
        self.assertEqual(r.returncode == 0, bool(r.stdout.strip()))
        return [line.split()[0] for line in r.stdout.splitlines()]

    # A queued publication job holds no build, drain or no drain; the drain's ask for the build lock does (#1696).
    def test_quiet_needed_names_the_drains_ask_and_not_the_queue(self):
        self.drain_env()
        self.fake_context(compilers=1)
        self.marked(self.manifest(mode='publication', reps=1))
        self.marked(self.manifest(mode='publication', reps=2))
        with open(self.jobs / 'drain.lock', 'a') as lock:
            bj.fcntl.flock(lock, bj.fcntl.LOCK_EX)
            lock.write('build-lock\n')
            lock.flush()
            self.assertEqual(self.needing_quiet(), [])
            r = self.cli('build-lock', '--', 'sh', '-c', 'exit 7')
            self.assertEqual((r.returncode, r.stderr), (7, ''))
        drain = bj.BuildLock(self.jobs)
        self.assertTrue(drain.exclusive())
        self.assertEqual(self.needing_quiet(), ['build-lock'])
        drain.release()
        self.assertEqual(self.needing_quiet(), [])
        self.assertEqual(self.cli('build-lock').returncode, bj.EXIT_USAGE)

    # A build leaves one record: its own wall without the wait for the lock, its status and its issue (#2729).
    def test_a_build_is_recorded(self):
        env = dict(self.env, CARGO_TARGET_DIR='/x/zeebra-2624/target')
        run = lambda env, *args: subprocess.run([sys.executable, str(BENCH_JOB), 'build-lock', *args], env=env,
                                                capture_output=True, text=True, timeout=60)
        holder = bj.BuildLock(self.jobs)
        self.assertTrue(holder.exclusive())
        timer = threading.Timer(1.5, holder.release)
        timer.start()
        self.addCleanup(timer.join)
        self.assertEqual(run(env, '--', 'sh', '-c', 'exit 7').returncode, 7)
        self.assertEqual(run(env, '--issue', '5', '--', 'true').returncode, 0)
        self.env.pop('CARGO_TARGET_DIR', None)
        self.assertEqual(run(self.env, '--', 'true').returncode, 0)
        rows = bj.read_builds()
        self.assertEqual([(r['issue'], r['returncode']) for r in rows], [(2624, 7), (5, 0), (None, 0)])
        self.assertEqual(rows[0]['command'], ['sh', '-c', 'exit 7'])
        self.assertGreater(rows[0]['waited_seconds'], 1)
        self.assertLess(rows[0]['wall_ns'], 1e9)

    # A record that cannot be written is a warning: the build's own status stands (#2729).
    def test_a_build_survives_an_unwritable_record(self):
        (self.jobs / 'builds.jsonl').mkdir(parents=True)
        r = self.cli('build-lock', '--', 'sh', '-c', 'exit 3')
        self.assertEqual(r.returncode, 3)
        self.assertIn('not recorded', r.stderr)

    # The issue is --issue, else the `zeebra-<issue>` directory of the target directory or the source (#2729).
    def test_a_build_names_its_issue(self):
        cases = [((5, '/x/zeebra-7/target', '/src'), 5), ((None, '/x/zeebra-7/target', '/y/zeebra-8/src'), 7),
                 ((None, None, '/x/zeebra-8/src-c0ffee'), 8), ((None, '/x/zeebra-12b', '/src'), None),
                 ((None, '', '/home/zeebra'), None)]
        for args, issue in cases:
            self.assertEqual(bj.build_issue(*args), issue, args)

    # The hour model: attempts and builds apart, per package, from the journals and the build records (#2729).
    def test_hours_sums_attempts_and_builds_apart(self):
        build = lambda issue, hours, rc=0: dict(
            schema=bj.BUILD_SCHEMA, issue=issue, command=['cargo'], cwd='/s', started='2026-12-30T10:00:00+00:00',
            waited_seconds=0.0, wall_ns=int(hours * 3600e9), returncode=rc)
        self.jobs.mkdir()
        (self.jobs / 'builds.jsonl').write_text(''.join(
            json.dumps(b) + '\n' for b in (build(967, 0.75), build(968, 0.5, 1), build(1, 9), build(None, 0.25))))
        job = self.job(self.manifest())  # issue 967
        self.job(self.manifest(reps=1, context=dict(issue=1, agent='t')))
        doc = bj.hours([('I', [967, 968]), ('P', [3])])
        self.assertEqual([(r['package'], r['jobs'], r['attempts'], r['attempt_ns'], r['builds'], r['build_ns'])
                          for r in doc['packages']],
                         [('I', 1, 0, 0, 2, int(1.25 * 3600e9)), ('P', 0, 0, 0, 0, 0)])
        self.assertEqual((doc['unattributed']['builds'], doc['unattributed']['build_ns']), (1, int(0.25 * 3600e9)))
        self.cli('run', job, check=0)
        wall = sum(a['metadata']['process_wall_ns'] for a in self.state(job)['attempts'])
        row = bj.hours([('I', [967])])['packages'][0]
        self.assertEqual((row['attempts'], row['attempt_ns']), (8, wall))
        r = self.cli('hours', 'I=967,968', '3', check=0)
        self.assertIn('| I | 1 | 8 | 0.00 | 2 | 1.25 |', r.stdout)
        self.assertIn('| #3 | 0 | 0 | 0.00 | 0 | 0.00 |', r.stdout)
        self.assertIn('name no issue: 1, 0.25 h', r.stdout)
        self.assertEqual(json.loads(self.cli('hours', '--json', 'I=967', check=0).stdout)['packages'][0]['build_ns'],
                         int(0.75 * 3600e9))

    # Three outcomes: nothing recorded for the issues is 1, a record that cannot be read is 2, never an undercount.
    def test_hours_statuses(self):
        self.cli('hours', '967', check=1)
        job = self.job(self.manifest())
        self.cli('hours', '967', check=0)
        for bad in (['x'], ['A='], ['A=1', 'B=1'], ['A=1', 'A=2']):
            self.cli('hours', *bad, check=bj.EXIT_USAGE)
        for line in ('{"torn', '[]', '{"schema":"other"}'):
            (self.jobs / 'builds.jsonl').write_text(line + '\n')
            self.assertIn('builds.jsonl:1', self.cli('hours', '967', check=2).stderr)
        (self.jobs / 'builds.jsonl').unlink()
        (self.jobs / job / 'journal' / aj.HEADER).write_text('{')
        self.assertIn(job, self.cli('hours', '967', check=2).stderr)
        self.cli('hours', '5', check=1)

    # Beside a drain started before the build lock, which never asks, the queue is listed as it was (#1623).
    def test_quiet_needed_keeps_the_queue_beside_a_drain_that_does_not_ask(self):
        self.drain_env()
        self.fake_context(compilers=1)
        self.marked(self.manifest(reps=1))
        self.job(self.manifest(mode='publication', reps=2))
        waiting = self.marked(self.manifest(mode='publication', reps=1))
        refused = self.job(self.manifest(mode='publication', reps=3))
        self.cli('run', refused, check=bj.EXIT_REFUSED)
        self.cli('unattended', refused, check=0)
        self.assertEqual(self.needing_quiet(), [])
        with open(self.jobs / 'drain.lock', 'a') as lock:
            bj.fcntl.flock(lock, bj.fcntl.LOCK_EX)
            self.assertEqual(sorted(self.needing_quiet()), sorted([waiting, refused]))
            self.cli('unattended', waiting, '--off', check=0)
            self.assertEqual(self.needing_quiet(), [refused])

    # Writer preference (#1696): once the drain asks, a later build waits, and the drain goes before it.
    def test_a_build_that_arrives_after_the_drain_asks_waits_for_it(self):
        events, stop = [], threading.Event()
        first, drain, later = (bj.BuildLock(self.jobs, poll=0.01) for _ in range(3))
        self.assertTrue(first.shared())

        def enter(lock, name, take):
            if take(stop.is_set):
                events.append(name)

        asking = threading.Thread(target=enter, args=(drain, 'drain', drain.exclusive))
        asking.start()
        self.until(drain.asked, 'the drain never closed the gate')
        arriving = threading.Thread(target=enter, args=(later, 'later build', later.shared))
        arriving.start()
        self.addCleanup(lambda: (stop.set(), asking.join(), arriving.join()))
        time.sleep(0.2)
        self.assertEqual(events, [])  # the drain waits out the first build, and the later build waits at the gate
        first.release()
        asking.join(timeout=10)
        time.sleep(0.2)
        self.assertEqual(events, ['drain'])
        drain.release()
        arriving.join(timeout=10)
        self.assertEqual(events, ['drain', 'later build'])
        later.release()
        self.assertFalse(drain.asked())

    # Two builds share the lock, and a stopped wait leaves nothing held.
    def test_builds_share_the_lock_and_a_stopped_ask_holds_nothing(self):
        one, two, drain = (bj.BuildLock(self.jobs, poll=0.01) for _ in range(3))
        self.assertTrue(one.shared() and two.shared())
        self.assertFalse(drain.exclusive(lambda: True))
        self.assertEqual((drain.held, drain.asked()), ([], False))
        one.release()
        two.release()
        self.assertTrue(drain.exclusive())
        self.assertFalse(one.shared(lambda: True))
        self.assertEqual(one.held, [])

    # The drain holds the build lock from a held publication job's first look to its end: a build
    # that arrives meanwhile starts only after the job, and the lock is free when the drain sleeps (#1696).
    def test_drain_takes_the_build_lock_for_a_held_publication_job(self):
        self.drain_env()
        self.busy_context(snapshots=3)
        job = self.marked(self.manifest(mode='publication', reps=1))
        out = open(self.tmp / 'drain.out', 'w')
        drain = subprocess.Popen([sys.executable, str(BENCH_JOB), 'drain', '--poll', '300', '--held-poll', '0.5'],
                                 env=self.env, stdout=out, stderr=subprocess.STDOUT)
        self.addCleanup(lambda: (drain.kill(), drain.wait(), out.close()))
        self.until(lambda: 'held: 1 compiler' in (self.tmp / 'drain.out').read_text(), 'the job was never held')
        self.assertEqual(self.needing_quiet(), ['build-lock'])
        stamp = self.tmp / 'built'
        build = subprocess.Popen([sys.executable, str(BENCH_JOB), 'build-lock', '--', 'sh', '-c',
                                  f'cat "{self.jobs / job / "started"}" > "{stamp}"'], env=self.env,
                                 stderr=subprocess.PIPE, text=True)
        self.assertEqual(build.wait(timeout=30), 0)
        self.assertIn('waiting for a publication job', build.stderr.read())
        self.assertTrue(stamp.read_text().strip())  # the job had started before the build ran
        self.until(lambda: bj.job_status(self.jobs / job)['state'] == 'done', 'the held job never ran')
        self.until(lambda: not bj.BuildLock(self.jobs).asked(), 'the drain kept the build lock')

    # An attended publication job holds the build lock for its life, as a drained one does (#2492):
    # a build queued behind it starts only once the job has ended.
    def test_a_build_queued_behind_an_attended_publication_job_waits_for_it(self):
        self.fake_context()
        marker = self.tmp / 'marker'
        job = self.job(self.manifest(mode='publication', instances=(('i1', ['once', str(marker)]),), reps=1))
        proc = self.background(job)
        self.addCleanup(lambda: (proc.poll() is None and proc.kill(), proc.wait()))
        self.wait_current(job)
        self.assertTrue(bj.BuildLock(self.jobs).asked())
        stamp = self.tmp / 'built'
        build = subprocess.Popen([sys.executable, str(BENCH_JOB), 'build-lock', '--', 'touch', str(stamp)],
                                 env=self.env, stderr=subprocess.PIPE, text=True)
        self.addCleanup(lambda: (build.poll() is None and build.kill(), build.wait()))
        time.sleep(1)
        self.assertFalse(stamp.exists(), 'the build ran beside the job')
        self.assertIsNone(build.poll())
        self.cli('cancel', job, check=0)
        proc.wait(timeout=30)
        _, err = build.communicate(timeout=30)
        self.assertEqual(build.returncode, 0, err)
        self.assertIn('waiting for a publication job', err)
        self.assertTrue(stamp.exists())
        self.assertFalse(bj.BuildLock(self.jobs).asked())

    # An attended publication job waits out the builds already running, and lets no new one in meanwhile;
    # a dev job takes no build lock (#2492).
    def test_an_attended_publication_job_waits_for_the_builds_in_flight(self):
        self.fake_context()
        build = bj.BuildLock(self.jobs, poll=0.01)
        self.assertTrue(build.shared())
        dev = self.job(self.manifest(reps=1))
        self.cli('run', dev, check=0)
        job = self.job(self.manifest(mode='publication', reps=1))
        proc = self.background(job)
        self.addCleanup(lambda: (proc.poll() is None and proc.kill(), proc.wait()))
        self.until(bj.BuildLock(self.jobs).asked, 'the job never asked for the build lock')
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'waiting-for-lock')
        self.assertIn(job, self.needing_quiet())
        self.assertFalse(bj.BuildLock(self.jobs, poll=0.01).shared(lambda: True), 'a new build got past the ask')
        time.sleep(0.5)
        self.assertFalse((self.jobs / job / 'current.json').exists(), 'the job started beside a build')
        build.release()
        self.assertEqual(proc.wait(timeout=30), 0)
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'done')
        self.assertFalse(bj.BuildLock(self.jobs).asked())

    # `quiet-needed` names a publication job that is running, with or without a drain (#1623).
    def test_quiet_needed_names_a_running_publication_job(self):
        self.fake_context()
        marker = self.tmp / 'marker'
        job = self.job(self.manifest(mode='publication', instances=(('i1', ['once', str(marker)]),), reps=1))
        self.assertEqual(self.needing_quiet(), [])
        proc = self.background(job)
        self.wait_current(job)
        self.assertEqual(self.needing_quiet(), [job])
        self.cli('cancel', job, check=0)
        proc.wait(timeout=30)
        self.assertEqual(self.needing_quiet(), [])

    def fake_context(self, **over):
        snap = dict(at='2026-11-21T00:00:00.000Z', load1=0.5, compilers=0, runner_workers=0, benchlock_open=[],
                    clock='boost', rapl_uj=None, cpus=[dict(cpu=0, khz=4000000)],
                    stat=[dict(cpu=0, role='bench', busy=10, total=100), dict(cpu=64, role='sibling', busy=0, total=100)],
                    rest_stat=dict(busy=0, total=100, cpus=1))
        snap.update(over)
        (self.tmp / 'fake-context.sh').write_text(f"echo '{json.dumps(snap)}'\n")

    # Each attempt's exit metadata carries the §11.2 verdict, and the complete stop the session's.
    def test_contamination_is_journaled_per_attempt_and_session(self):
        self.fake_context()
        job = self.job(self.manifest(reps=1))
        self.cli('run', job, check=0)
        state = self.state(job)
        c = state['attempts'][0]['metadata']['contamination']
        self.assertEqual(c['verdict']['contaminated'], False)
        self.assertEqual(c['mode'], 'dev')
        self.assertIn('bench_foreign', c['metrics'])
        # #1105: the child tree's switches and faults are journaled, and the telemetry keys exist,
        # None here because the fake snapshot predates them.
        rusage = state['attempts'][0]['metadata']['rusage']
        self.assertEqual(set(rusage), {'nvcsw', 'nivcsw', 'majflt', 'minflt', 'inblock', 'oublock'})
        self.assertEqual(c['metrics']['rusage'], rusage)
        self.assertIsNone(c['metrics']['psi'])
        session = state['stop']['contamination']
        self.assertEqual((session['contaminated'], session['total'], session['void']), (0, 4, False))

    # Without usable snapshots the verdict is an explicit error, never a silent clean bill.
    def test_contamination_without_snapshots_is_an_error(self):
        c = bj.contamination(dict(before=dict(fake=True), after=dict(fake=True), cpu_seconds=1.0, freq=None),
                             self.manifest(), 'job')
        self.assertEqual(c['verdict'], None)
        self.assertIn('error', c)

    # The child's CPU time is what separates its own bench busy time from foreign time.
    def test_contamination_uses_own_cpu_time(self):
        before = dict(at='2026-11-21T00:00:00Z', load1=0, compilers=0, cpus=[dict(cpu=0, khz=1)],
                      stat=[dict(cpu=0, role='bench', busy=0, total=0)], rest_stat=None)
        after = dict(before, at='2026-11-21T00:00:10Z', stat=[dict(cpu=0, role='bench', busy=1000, total=1000)])
        r = dict(before=before, after=after, cpu_seconds=9.0, freq=None)
        self.assertTrue(bj.contamination(r, self.manifest(), 'job')['verdict']['contaminated'])
        r['cpu_seconds'] = 10.0
        self.assertFalse(bj.contamination(r, self.manifest(), 'job')['verdict']['contaminated'])
        # Harness time on the attempt's CPUs (own_cpu_s, when no spare CPU could take it) is own time too.
        r.update(cpu_seconds=9.0, own_cpu_s=10.0)
        self.assertFalse(bj.contamination(r, self.manifest(), 'job')['verdict']['contaminated'])

    # The clock rule's groups are arms within a cell: instance, worker count and arm each split a group.
    def test_clock_group(self):
        c = dict(instance='x', workers=1, arm='a')
        for other in (dict(c, instance='y'), dict(c, workers=16), dict(c, arm='b')):
            self.assertNotEqual(bj.clock_group(c), bj.clock_group(other))
        self.assertEqual(bj.clock_group(c), bj.clock_group(dict(c, rep=3, seed=1)))

    @staticmethod
    def clock_rows(khz_by_arm):
        """(attempt_id, cell, contamination) rows in one cell, clean but for the clock: arm -> per-rep kHz."""
        rows = []
        for arm, khz in khz_by_arm.items():
            for rep, k in enumerate(khz):
                metrics = dict(sibling_busy={}, bench_foreign=0.0, median_khz=k, rest_load=0.0, load1=0.0,
                               compilers=0, runner_workers=0, benchlock_owners=[])
                rows.append((f'job:{len(rows)}:0', dict(instance='wide64/eco-12', workers=1, rep=rep, arm=arm),
                             dict(metrics=metrics)))
        return rows

    # A mixed-solver cell whose arms each hold a steady clock is clean, though the arms' clocks differ.
    def test_mixed_solver_cell_with_steady_arms_is_not_void(self):
        rows = self.clock_rows(dict(grobx=[2670000] * 5, sig=[3990000] * 5, grs=[4540000] * 5))
        s = bj.session_verdict_of(rows, 'dev', 'bench-job-job')
        self.assertEqual((s['contaminated'], s['total'], s['void']), (0, 15, False))
        self.assertEqual((s['version'], s['grouping']), (bj.VERDICT_VERSION, 'arm'))
        self.assertEqual(s['median_khz']['wide64/eco-12@1w/grobx'], 2670000)
        # The same attempts judged per cell, as verdict v1 did, void the session on clock alone.
        self.assertTrue(bj.session_verdict_of(rows, 'dev', 'bench-job-job', grouping='cell')['void'])

    # One arm whose clock drifts across its repetitions is contaminated, and here voids the session.
    def test_mixed_solver_cell_with_a_drifting_arm_is_void(self):
        rows = self.clock_rows(dict(grobx=[2000000, 2400000, 2670000, 3000000, 3400000],
                                    sig=[3990000] * 5, grs=[4540000] * 5))
        s = bj.session_verdict_of(rows, 'dev', 'bench-job-job')
        self.assertEqual((s['contaminated'], s['void']), (4, True))
        self.assertEqual(set(s['flagged']), {'job:0:0', 'job:1:0', 'job:3:0', 'job:4:0'})

    # The harness runs on run.cpus outside the attempt when there are any; otherwise none are spare.
    def test_harness_cpus(self):
        m = self.manifest()
        m['run']['cpus'] = '8-11'
        self.assertEqual(bj.harness_cpus(m, '8'), {9, 10, 11})
        self.assertEqual(bj.harness_cpus(m, '8-11'), set())

    def built(self, stamp, profile, mode='publication'):
        """A one-repetition manifest whose arms are a child embedding `stamp` (None: no stamp at all)
        and declaring `profile`."""
        child = self.child.parent / 'stamped-child'
        body = CHILD.split('# zeebra-build-profile')[0]
        child.write_text(body + (f'# zeebra-build-profile: {stamp}\n' if stamp else ''))
        child.chmod(0o755)
        m = self.manifest(mode=mode, reps=1)
        for arm in m['arms']:
            arm.update(binary=str(child), sha256=sha(child))
            arm['build']['profile'] = profile
        return m

    # A publication job takes a `release` build (thin LTO, 16 units), and the report shows its stamp (#1459).
    def test_publication_accepts_release_and_reports_the_stamp(self):
        job = self.job(self.built(THIN, 'release'))
        doc = json.loads(self.cli('report', job, '--json', check=0).stdout)
        self.assertEqual([a['built'] for a in doc['provenance']['arms']], [[THIN], [THIN]])
        self.assertIn('lto=thin; codegen-units=16', self.cli('report', job, check=0).stdout)

    # A publication job handed a build that is neither release profile is refused at submit, whatever the manifest claims.
    def test_publication_refuses_an_unoptimised_binary(self):
        for declared in ('release', 'release-fat'):
            r = self.submit(self.built(SLOW, declared))
            self.assertEqual(r.returncode, 64, r.stderr)
            self.assertIn('lto=off', r.stderr)
            self.assertIn('--release', r.stderr)
        self.assertFalse(any(p.is_dir() for p in self.jobs.glob('*')) if self.jobs.exists() else False)

    # A publication job whose arms were built with different optimisation settings is refused: a ratio never mixes them.
    def test_publication_refuses_arms_built_with_different_profiles(self):
        m = self.built(THIN, 'release')
        fat = self.child.parent / 'fat-child'
        fat.write_text(CHILD.split('# zeebra-build-profile')[0] + f'# zeebra-build-profile: {FAT}\n')
        fat.chmod(0o755)
        m['arms'][1].update(binary=str(fat), sha256=sha(fat))
        m['arms'][1]['build']['profile'] = 'release-fat'
        r = self.submit(m)
        self.assertEqual(r.returncode, 64, r.stderr)
        self.assertIn('mixes build profiles', r.stderr)

    # A release-fat binary is accepted for publication, and the report shows the stamp it was read from.
    def test_publication_accepts_release_fat_and_reports_the_stamp(self):
        job = self.job(self.built(FAT, 'release-fat'))
        doc = json.loads(self.cli('report', job, '--json', check=0).stdout)
        self.assertEqual([a['built'] for a in doc['provenance']['arms']], [[FAT], [FAT]])
        self.assertIn('lto=fat; codegen-units=1', self.cli('report', job, check=0).stdout)

    # A publication arm whose declared profile is not the one its binary was built with is refused.
    def test_publication_refuses_a_mislabelled_profile(self):
        r = self.submit(self.built(FAT, 'release'))
        self.assertEqual(r.returncode, 64, r.stderr)
        self.assertIn("declares profile 'release'", r.stderr)

    # An override cargo applied that the stamp could not resolve makes the stamp unusable for publication.
    def test_publication_refuses_an_unseen_override(self):
        r = self.submit(self.built(FAT + '; UNSEEN OVERRIDE (cargo built at opt-level=2)', 'release-fat'))
        self.assertEqual(r.returncode, 64, r.stderr)
        self.assertIn('UNSEEN OVERRIDE', r.stderr)

    # A binary built with the narrow harness shape set is refused for publication, and taken in dev mode (#1574).
    def test_publication_refuses_a_narrow_shape_set(self):
        narrow = THIN + '; shape-set=m34-narrow'
        r = self.submit(self.built(narrow, 'release'))
        self.assertEqual(r.returncode, 64, r.stderr)
        self.assertIn('m34-narrow-shapes', r.stderr)
        self.assertIn('narrow development build', r.stderr)
        job = self.job(self.built(narrow, 'release', mode='dev'))
        doc = json.loads(self.cli('report', job, '--json', check=0).stdout)
        self.assertEqual(doc['provenance']['arms'][0]['built'], [narrow])

    # A binary with no stamp cannot be verified: refused, unless the manifest says why, which the report repeats.
    def test_publication_refuses_an_unstamped_binary_without_a_reason(self):
        m = self.built(None, 'release-fat')
        r = self.submit(m)
        self.assertEqual(r.returncode, 64, r.stderr)
        self.assertIn('no build-profile stamp', r.stderr)
        for arm in m['arms']:
            arm['build']['profile_unverified'] = 'commit predates the stamp; built with --release, then fat LTO'
        job = self.job(m)
        md = self.cli('report', job, check=0).stdout
        self.assertIn('unverified: commit predates the stamp', md)

    def paired(self, first, second, mode='dev'):
        """A one-repetition manifest whose arms `a` and `b` embed the stamps `first` and `second`."""
        m = self.manifest(mode=mode, reps=1)
        for arm, stamp in zip(m['arms'], (first, second)):
            child = self.child.parent / f"child-{arm['name']}"
            child.write_text(CHILD.split('# zeebra-build-profile')[0] + f'# zeebra-build-profile: {stamp}\n')
            child.chmod(0o755)
            arm.update(binary=str(child), sha256=sha(child))
        return m

    # An incremental arm beside a non-incremental one is refused in dev mode too: the ratio is not of the commit (#1629).
    def test_submit_refuses_an_incremental_arm_beside_a_non_incremental_one(self):
        r = self.submit(self.paired(THIN_INCREMENTAL, THIN_NON_INCREMENTAL))
        self.assertEqual(r.returncode, 64, r.stderr)
        self.assertIn('a: incremental=true', r.stderr)
        self.assertIn('b: incremental=false', r.stderr)
        self.assertIn('CARGO_INCREMENTAL=0', r.stderr)
        self.assertFalse(any(p.is_dir() for p in self.jobs.glob('*')) if self.jobs.exists() else False)

    # A dev job that measures the incremental build on purpose says so on that arm, and the report shows the difference (#1629).
    def test_dev_mode_takes_a_declared_incremental_arm(self):
        m = self.paired(THIN_INCREMENTAL, THIN_NON_INCREMENTAL)
        m['arms'][1]['build']['incremental_deliberate'] = 'on the wrong arm'
        self.assertEqual(self.submit(m).returncode, 64)
        del m['arms'][1]['build']['incremental_deliberate']
        m['arms'][0]['build']['incremental_deliberate'] = 'reads what the incremental build costs (#1626)'
        job = self.job(m)
        doc = json.loads(self.cli('report', job, '--json', check=0).stdout)
        self.assertEqual([a['incremental'] for a in doc['provenance']['arms']], [['true'], ['false']])
        self.assertIn('incremental compilation differs: a true; b false', self.cli('report', job, check=0).stdout)

    # A publication figure never comes from an incremental build, alone or declared (#1629).
    def test_publication_refuses_an_incremental_build(self):
        m = self.paired(THIN_INCREMENTAL, THIN_INCREMENTAL, mode='publication')
        for arm in m['arms']:
            arm['build']['incremental_deliberate'] = 'declared'
        r = self.submit(m)
        self.assertEqual(r.returncode, 64, r.stderr)
        self.assertIn('built incrementally', r.stderr)
        self.assertIn('CARGO_INCREMENTAL=0', r.stderr)

    # A stamp from before #1629 records nothing: beside a recorded arm it is flagged at submit and in the report, never refused.
    def test_a_stamp_without_the_setting_is_flagged_not_refused(self):
        for mode in ('dev', 'publication'):
            m = self.paired(THIN, THIN_NON_INCREMENTAL, mode=mode)
            m['run']['repetitions'] = 1 + MODES.index(mode)  # two manifests, so two jobs
            r = self.submit(m)
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertIn('a: incremental not recorded', r.stderr)
            job = r.stdout.split()[-1]
            self.assertIn('incremental compilation differs: a not recorded; b false',
                          self.cli('report', job, check=0).stdout)

    # Arms that record the same setting, or none at all, are neither refused nor flagged (#1629).
    def test_matching_incremental_settings_are_not_flagged(self):
        for reps, stamp in ((1, THIN_NON_INCREMENTAL), (2, THIN)):
            m = self.paired(stamp, stamp, mode='publication')
            m['run']['repetitions'] = reps
            r = self.submit(m)
            self.assertEqual((r.returncode, r.stderr), (0, ''))
            self.assertNotIn('incremental compilation', self.cli('report', r.stdout.split()[-1], check=0).stdout)

    # Development mode takes the fast profile, and still records what the binary says it is.
    def test_dev_mode_accepts_and_records_the_fast_profile(self):
        job = self.job(self.built(THIN, 'release', mode='dev'))
        doc = json.loads(self.cli('report', job, '--json', check=0).stdout)
        self.assertEqual(doc['provenance']['arms'][0]['built'], [THIN])

    # A comparand carries no Zeebra stamp and is accepted on its provenance; one that carries the stamp of an unoptimised build is not.
    def test_publication_comparand_arms(self):
        m = self.built(None, 'upstream Makefile, -O2')
        for arm in m['arms']:
            arm['build'].update(recipe='tools/external/provision.sh', comparand='msolve 0.11.0 tarball')
        bj.validate(m)
        m = self.built(SLOW, 'release')
        for arm in m['arms']:
            arm['build'].update(recipe='tools/external/provision.sh', comparand='a driver linking zeebra')
        with self.assertRaisesRegex(bj.JobError, 'lto=off'):
            bj.validate(m)

    # Publication mode refuses to start while a compiler runs, and journals the refusal.
    def test_publication_refuses_with_a_compiler(self):
        self.fake_context(compilers=1)
        job = self.job(self.manifest(mode='publication'))
        r = self.cli('run', job)
        self.assertEqual(r.returncode, bj.EXIT_REFUSED, r.stderr)
        stop = self.state(job)['stop']
        self.assertEqual(stop['reason'], 'mode-refused')
        self.assertIn('1 compiler process(es)', stop['refusals'])
        self.assertEqual(self.state(job)['attempts'], [])

    def run_with_refusals(self, job, busy_after, clears, attempt_seconds=0):
        """`run_job` in process, on a fake clock, with a compiler that appears after each attempt in
        `busy_after` and clears after the next of `clears` polls (None: never). Each attempt takes
        `attempt_seconds` of the fake clock. Returns the attempt starts as (fake seconds, busy) and
        the JobError `run_job` raised, if any."""
        clock = dict(now=0.0, busy=False, sleeps=0)
        clears = list(clears)
        starts = []

        class FakeTime:
            monotonic = staticmethod(lambda: clock['now'])
            time = staticmethod(time.time)

            @staticmethod
            def sleep(seconds):
                clock['now'] += seconds
                clock['sleeps'] += 1
                if clears[0] is not None and clock['sleeps'] >= clears[0]:
                    clock['busy'], clock['sleeps'] = False, 0
                    clears.pop(0)

        def snapshot(cpus):
            return dict(at='2026-11-23T00:00:00.000Z', load1=0.5, compilers=int(clock['busy']), runner_workers=0,
                        benchlock_open=[], clock='boost', rapl_uj=None, cpus=[dict(cpu=0, khz=4000000)],
                        stat=[dict(cpu=0, role='bench', busy=10, total=100)],
                        rest_stat=dict(busy=0, total=100, cpus=1))

        def run_attempt(m, command, cpus, *_args, **_kw):
            starts.append((clock['now'], clock['busy']))
            clock['now'] += attempt_seconds
            if len(starts) - 1 in busy_after:
                clock['busy'] = True
            quiet = snapshot(cpus)
            return dict(cpus=cpus, process_wall_ns=1_000_000, returncode=0, cpu_seconds=0.001,
                        peak_rss_bytes=1 << 20, solver_peak_rss_bytes=None, rss_guard_rc=None,
                        rss_guard_stderr='', before=quiet, after=quiet, freq=None, perf=None, stopped=False,
                        stdout=b'{"status":"ok"}\n', stderr=b'', harness_cpu_seconds=0.0, own_cpu_s=0.001)

        saved = bj.time, bj.run_attempt, bj.campaign.snapshot
        bj.time, bj.run_attempt, bj.campaign.snapshot = FakeTime, run_attempt, snapshot
        try:
            bj.run_job(self.jobs / job)
            return starts, None
        except bj.JobError as e:
            return starts, e
        finally:
            bj.time, bj.run_attempt, bj.campaign.snapshot = saved

    # A compiler that starts between attempts holds the next attempt until it clears (#1090).
    def test_publication_waits_for_a_refusal_between_attempts(self):
        m = self.manifest(mode='publication', reps=1)
        m['run']['mode_wait_seconds'] = 600
        job = self.job(m)
        starts, error = self.run_with_refusals(job, busy_after={0}, clears=[3])
        self.assertIsNone(error)
        self.assertEqual(len(starts), 4)
        self.assertEqual([busy for _, busy in starts], [False] * 4)
        self.assertEqual(starts[1][0], 3 * bj.MODE_POLL_SECONDS)
        state = self.state(job)
        self.assertEqual(state['stop']['reason'], 'complete')
        waits = [a['metadata']['mode_wait'] for a in state['attempts']]
        self.assertEqual(waits[0], dict(waited_seconds=0, refusals=[]))
        self.assertEqual(waits[1]['waited_seconds'], 3 * bj.MODE_POLL_SECONDS)
        self.assertIn('1 compiler process(es)', waits[1]['refusals'])

    # A publication attempt pauses the runners that went idle before its start gate; dev does not (#2225).
    def test_publication_pauses_runners_before_each_attempt(self):
        log = self.tmp / 'pause.log'
        os.environ['PAUSE_LOG'] = str(log)
        job = self.job(self.manifest(mode='publication', reps=1))
        starts, error = self.run_with_refusals(job, busy_after=set(), clears=[None])
        self.assertIsNone(error)
        self.assertEqual(log.read_text().split(), ['pause'] * len(starts))
        log.unlink()
        dev = self.job(self.manifest(reps=1, retries=1))
        self.run_with_refusals(dev, busy_after=set(), clears=[None])
        self.assertFalse(log.exists())

    # The wait budget is the job's, not each attempt's: once spent, the job stops mode-refused (#1090).
    def test_publication_wait_exhausts_the_remaining_budget(self):
        m = self.manifest(mode='publication', reps=1)
        m['run']['mode_wait_seconds'] = 2.5 * bj.MODE_POLL_SECONDS
        job = self.job(m)
        # One poll's wait before attempt 1 leaves 1.5 polls; before attempt 2 the compiler never clears.
        starts, error = self.run_with_refusals(job, busy_after={0, 1}, clears=[1, None])
        self.assertEqual(starts, [(0, False), (bj.MODE_POLL_SECONDS, False)])
        self.assertIsNotNone(error)
        self.assertEqual(error.code, bj.EXIT_REFUSED)
        state = self.state(job)
        self.assertEqual(len(state['attempts']), 2)
        stop = state['stop']
        self.assertEqual(stop['reason'], 'mode-refused')
        self.assertEqual(stop['attempt'], bj.attempt_id(job, 2, 0))
        self.assertIn('1 compiler process(es)', stop['refusals'])
        # A per-attempt budget would have waited two polls here.
        self.assertEqual(stop['waited_seconds'], bj.MODE_POLL_SECONDS)

    def run_with_load(self, job, load_after, foreign=0.0, load_before=0.5):
        """`run_job` in process, on a fake clock, with `load1` at `load_before` until the first attempt
        has run and at `load_after` from then on, and `foreign` CPUs of the 16 outside `run.cpus` kept
        busy throughout. Returns the fake seconds each attempt started at and the JobError, if any."""
        clock = dict(now=0.0, ran=False)
        starts = []

        class FakeTime:
            monotonic = staticmethod(lambda: clock['now'])
            time = staticmethod(time.time)

            @staticmethod
            def sleep(seconds):
                clock['now'] += seconds

        def snapshot(cpus):
            ticks = round(clock['now'] * 100)
            return dict(at='2026-11-23T00:00:00.000Z', load1=load_after if clock['ran'] else load_before,
                        compilers=0, runner_workers=0, benchlock_open=[], clock='boost', rapl_uj=None,
                        cpus=[dict(cpu=0, khz=4000000)],
                        stat=[dict(cpu=c, role='bench', busy=0, total=ticks) for c in bj.expand_cpus(cpus)],
                        rest_stat=dict(busy=round(foreign * ticks), total=16 * ticks, cpus=16))

        def run_attempt(m, command, cpus, *_args, **_kw):
            starts.append(clock['now'])
            clock['now'] += 30
            clock['ran'] = True
            quiet = snapshot(cpus)
            return dict(cpus=cpus, process_wall_ns=1_000_000, returncode=0, cpu_seconds=0.001,
                        peak_rss_bytes=1 << 20, solver_peak_rss_bytes=None, rss_guard_rc=None,
                        rss_guard_stderr='', before=quiet, after=quiet, freq=None, perf=None, stopped=False,
                        stdout=b'{"status":"ok"}\n', stderr=b'', harness_cpu_seconds=0.0, own_cpu_s=0.001)

        saved = bj.time, bj.run_attempt, bj.campaign.snapshot
        bj.time, bj.run_attempt, bj.campaign.snapshot = FakeTime, run_attempt, snapshot
        try:
            bj.run_job(self.jobs / job)
            return starts, None
        except bj.JobError as e:
            return starts, e
        finally:
            bj.time, bj.run_attempt, bj.campaign.snapshot = saved

    def wide_publication_job(self, workers=8):
        m = self.manifest(mode='publication', reps=1)
        m['run'].update(workers=[workers], cpus=f'0-{workers - 1}')
        return self.job(m)

    # A multi-worker job's own load1 does not refuse its next attempt on an idle machine (#2063).
    def test_publication_does_not_count_its_own_workers_as_load(self):
        job = self.wide_publication_job()
        starts, error = self.run_with_load(job, load_after=7.6)
        self.assertIsNone(error)
        # No wait budget was needed: each later attempt cost one probe window and nothing else.
        self.assertEqual(starts, [i * (30 + bj.MODE_PROBE_SECONDS) for i in range(4)])
        state = self.state(job)
        self.assertEqual(state['stop']['reason'], 'complete')
        waits = [a['metadata']['mode_wait'] for a in state['attempts']]
        self.assertEqual(waits[0], dict(waited_seconds=0, refusals=[]))
        self.assertEqual(waits[1], dict(waited_seconds=0, refusals=[], load_probe=dict(
            load1=7.6, own_load=8, busy=0.0, seconds=bj.MODE_PROBE_SECONDS)))

    # Load beside a multi-worker job still refuses its next attempt, measured outside the job (#2063).
    def test_publication_refuses_load_outside_a_multi_worker_job(self):
        job = self.wide_publication_job()
        starts, error = self.run_with_load(job, load_after=7.6, foreign=6.0)
        self.assertEqual(starts, [0])
        self.assertEqual(error.code, bj.EXIT_REFUSED)
        stop = self.state(job)['stop']
        self.assertEqual(stop['reason'], 'mode-refused')
        self.assertEqual(stop['refusals'], ['6.00 busy CPUs outside the job >= 4 (load1 7.60)'])

    # A load1 above what the job's own workers can account for refuses without a probe (#2063).
    def test_publication_refuses_load_above_its_own_workers(self):
        job = self.wide_publication_job()
        starts, error = self.run_with_load(job, load_after=12.0)
        self.assertEqual(starts, [0])
        self.assertEqual(self.state(job)['stop']['refusals'], ['load1 12.00 >= 4 above the job\'s own 8 workers'])

    # A one-worker job is still refused by a load1 its single worker cannot explain (#2063).
    def test_publication_one_worker_job_is_still_refused_by_load1(self):
        job = self.job(self.manifest(mode='publication', reps=1))
        starts, error = self.run_with_load(job, load_after=5.0)
        self.assertEqual(starts, [0])
        self.assertEqual(self.state(job)['stop']['refusals'], ['load1 5.00 >= 4 above the job\'s own 1 workers'])

    # Before a run's first attempt nothing of the job's is running, so load1 alone refuses it (#2063).
    def test_publication_first_attempt_is_refused_by_load1(self):
        job = self.wide_publication_job()
        starts, error = self.run_with_load(job, load_after=0.5, load_before=4.5)
        self.assertEqual(starts, [])
        self.assertEqual(self.state(job)['stop']['refusals'], ['load1 4.50 >= 4'])

    # The budget is of waiting: attempts that run longer than all of it leave it whole (#1623).
    def test_publication_wait_budget_is_not_spent_by_running(self):
        m = self.manifest(mode='publication', reps=1)
        m['run']['mode_wait_seconds'] = 2.5 * bj.MODE_POLL_SECONDS
        job = self.job(m)
        long = 10 * bj.MODE_POLL_SECONDS
        starts, error = self.run_with_refusals(job, busy_after={0, 2}, clears=[1, 1], attempt_seconds=long)
        self.assertIsNone(error)
        self.assertEqual([t for t, _ in starts],
                         [0, long + bj.MODE_POLL_SECONDS, 2 * long + bj.MODE_POLL_SECONDS,
                          3 * long + 2 * bj.MODE_POLL_SECONDS])
        state = self.state(job)
        self.assertEqual(state['stop']['reason'], 'complete')
        self.assertEqual([a['metadata']['mode_wait']['waited_seconds'] for a in state['attempts']],
                         [0, bj.MODE_POLL_SECONDS, 0, bj.MODE_POLL_SECONDS])

    # A job refused mid-run resumes without a flag and completes in the same journal, which keeps the stop and the resume (#1543).
    def test_mode_refused_job_resumes_and_completes(self):
        m = self.manifest(mode='publication', reps=1)
        m['run']['mode_wait_seconds'] = 2.5 * bj.MODE_POLL_SECONDS
        job = self.job(m)
        error = self.run_with_refusals(job, busy_after={0, 1}, clears=[1, None])[1]
        self.assertEqual(error.code, bj.EXIT_REFUSED)
        error = None  # its traceback holds the refused runner's frame, and so the job's run.lock
        self.assertEqual(len(self.state(job)['attempts']), 2)
        starts, error = self.run_with_refusals(job, busy_after=set(), clears=[None])
        self.assertIsNone(error)
        self.assertEqual(len(starts), 2)
        state = self.state(job)
        self.assertEqual([(a['index'], a['try'], a['status']) for a in state['attempts']],
                         [(i, 0, 'ok') for i in range(4)])
        self.assertEqual([s['reason'] for s in state['stops']], ['mode-refused', 'complete'])
        self.assertEqual([(r['reason'], r['next_attempt']) for r in state['resumes']],
                         [('mode-refused', bj.attempt_id(job, 2, 0))])
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'done')

    # The resume's wait budget is fresh, and a machine still busy stops the job mode-refused again (#1543).
    def test_mode_refused_resume_can_be_refused_again(self):
        self.fake_context(compilers=1)
        job = self.job(self.manifest(mode='publication', reps=1))
        self.cli('run', job, check=bj.EXIT_REFUSED)
        self.cli('resume', job, check=bj.EXIT_REFUSED)
        state = self.state(job)
        self.assertEqual([s['reason'] for s in state['stops']], ['mode-refused', 'mode-refused'])
        self.assertEqual(state['attempts'], [])

    # `resume` through the CLI finishes a refused job, and the report names the stop it lifted (#1543).
    def test_report_names_a_lifted_mode_refusal(self):
        self.fake_context(compilers=1)
        job = self.job(self.manifest(mode='publication', reps=1))
        self.cli('run', job, check=bj.EXIT_REFUSED)
        self.assertEqual(bj.job_status(self.jobs / job)['state'], 'refused')
        self.fake_context()
        self.cli('resume', job, check=0)
        doc = json.loads(self.cli('report', job, '--json', check=0).stdout)
        self.assertEqual(doc['provenance']['stop'], 'complete')
        self.assertEqual([(r['reason'], r['before_attempt']) for r in doc['provenance']['resumed']],
                         [('mode-refused', bj.attempt_id(job, 0, 0))])
        self.assertIn(f'resumed after mode-refused before `{job}:0:0`', self.cli('report', job, check=0).stdout)

    # A stop that is a verdict on the job's inputs is not lifted by resume (#1543).
    def test_tampered_binary_stop_is_not_resumable(self):
        job = self.job(self.manifest())
        copy = self.jobs / job / 'bin' / 'b' / 'child'
        copy.chmod(0o755)
        copy.write_bytes(copy.read_bytes() + b'#')
        self.cli('run', job, check=3)
        r = self.cli('resume', job, check=3)
        self.assertIn('is stopped: binary-mismatch', r.stderr)
        self.assertEqual(self.state(job)['resumes'], [])

    # Publication mode starts when the machine is quiet, under an exclusive rather than CCD lock.
    def test_publication_runs_exclusive_when_quiet(self):
        self.fake_context()
        log = self.tmp / 'reserve.log'
        self.env['RESERVE_LOG'] = str(log)
        job = self.job(self.manifest(mode='publication', reps=1))
        self.cli('run', job, check=0)
        self.assertEqual(log.read_text().strip(), 'exclusive=1')
        dev = self.job(self.manifest(reps=1, instances=(('i3', ['ok']),)))
        self.cli('run', dev, check=0)
        self.assertEqual(log.read_text().strip(), 'exclusive=')

    # A dev job offers its lanes, runs every attempt on the one it is granted, and reports it.
    def test_dev_job_runs_on_the_granted_lane(self):
        log = self.tmp / 'lane.log'
        self.env.update(LANE_LOG=str(log), FAKE_GRANT='1')
        job = self.job(self.manifest(reps=1))
        self.cli('run', job, check=0)
        self.assertEqual(log.read_text().split('\n')[0], 'cpus=0 lanes=1')
        self.assertEqual({a['metadata']['cpus'] for a in self.state(job)['attempts']}, {'1'})
        self.assertEqual((self.jobs / job / 'lane').read_text().strip(), '1')
        report = json.loads(self.cli('report', job, '--json', check=0).stdout)
        self.assertEqual(report['provenance']['cpus'], '1')

    # A resumed job asks for the lane it started on and offers no other.
    def test_resume_stays_on_the_first_lane(self):
        log = self.tmp / 'lane.log'
        self.env.update(LANE_LOG=str(log), FAKE_GRANT='1')
        job = self.job(self.manifest(reps=1))
        self.cli('run', job, check=0)
        self.env['FAKE_GRANT'] = '0'
        self.cli('resume', job, check=0)
        self.assertEqual(log.read_text().split(), ['cpus=0', 'lanes=1', 'cpus=1', 'lanes='])
        self.assertEqual((self.jobs / job / 'lane').read_text().strip(), '1')

    # A job that ran before lanes were recorded resumes on its manifest's CPUs, not on a free lane.
    def test_resume_without_a_recorded_lane_offers_none(self):
        log = self.tmp / 'lane.log'
        job = self.job(self.manifest(reps=1))
        self.cli('run', job, check=0)
        (self.jobs / job / 'lane').unlink()
        self.env.update(LANE_LOG=str(log), FAKE_GRANT='1')
        self.cli('resume', job, check=0)
        self.assertEqual(log.read_text().strip(), 'cpus=0 lanes=')

    # A job granted its manifest's own CPUs records that too, so a resume cannot move it.
    def test_the_first_lane_is_recorded_like_any_other(self):
        job = self.job(self.manifest(reps=1))
        self.cli('run', job, check=0)
        self.assertEqual({a['metadata']['cpus'] for a in self.state(job)['attempts']}, {'0'})
        self.assertEqual((self.jobs / job / 'lane').read_text().strip(), '0')

    # A publication job is pinned to its manifest's CPUs: no lanes offered, none recorded.
    def test_publication_job_is_not_offered_lanes(self):
        self.fake_context()
        log = self.tmp / 'lane.log'
        self.env.update(LANE_LOG=str(log), FAKE_GRANT='1', ZEEBRA_BENCHLOCK_GRANTED='1')
        job = self.job(self.manifest(mode='publication', reps=1))
        self.cli('run', job, check=0)
        self.assertEqual(log.read_text().strip(), 'cpus=0 lanes=')
        self.assertEqual({a['metadata']['cpus'] for a in self.state(job)['attempts']}, {'0'})
        self.assertFalse((self.jobs / job / 'lane').exists())

    # A grant that is not the manifest's CPU list moved elsewhere is refused before any attempt.
    def test_a_lane_of_another_shape_is_refused(self):
        self.env['FAKE_GRANT'] = '0-1'
        job = self.job(self.manifest(reps=1))
        r = self.cli('run', job, check=bj.EXIT_REFUSED)
        self.assertIn('lane', r.stderr)
        self.assertEqual(self.state(job)['attempts'], [])

    # The lane replaces run.cpus for the runner: attempts take its first CPUs, the harness the rest.
    def test_on_lane_moves_attempts_and_harness(self):
        m = self.manifest()
        m['run']['cpus'] = '8-11'
        moved = bj.on_lane(m, '24-27')
        self.assertEqual(bj.attempt_cpus(moved, 2), '24-25')
        self.assertEqual(bj.harness_cpus(moved, '24-25'), {26, 27})
        self.assertEqual(m['run']['cpus'], '8-11')

    # An arm with its own `workers` runs only at those counts; a count outside run.workers is refused.
    def test_arm_workers_restrict_the_plan(self):
        m = self.manifest(reps=1)
        m['run'].update(workers=[1, 2], cpus='0-1')
        m['arms'][1]['workers'] = [2]
        cells = [(c['instance'], c['workers'], c['arm']) for c in bj.expand(m)]
        self.assertEqual([c for c in cells if c[0] == 'i1'], [('i1', 1, 'a'), ('i1', 2, 'a'), ('i1', 2, 'b')])
        m['arms'][1]['workers'] = [4]
        with self.assertRaisesRegex(bj.JobError, 'workers'):
            bj.validate(m)

    # An arm with `instances` runs only on those instances; an unknown or empty instance list is refused (#1107).
    def test_arm_instances_restrict_the_plan(self):
        m = self.manifest(reps=1)
        m['arms'][1]['instances'] = ['i2']
        cells = [(c['instance'], c['arm']) for c in bj.expand(m)]
        self.assertEqual(sorted(cells), [('i1', 'a'), ('i2', 'a'), ('i2', 'b')])
        bj.validate(m)
        for bad in (['i9'], [], 'i2'):
            m['arms'][1]['instances'] = bad
            with self.assertRaisesRegex(bj.JobError, 'instances'):
                bj.validate(m)

    # A row named in run.cell_repetitions runs its own count, every arm of it alike, so pairs stay whole (#2728).
    def test_cell_repetitions_set_a_rows_count(self):
        m = self.manifest(reps=1)
        m['run'].update(workers=[1, 2], cpus='0-1',
                        cell_repetitions=[dict(instances=['i1'], workers=[2], repetitions=3),
                                          dict(instances=['i2'], repetitions=2)])
        bj.validate(m)
        cells = bj.expand(m)
        runs = lambda inst, w: [(c['rep'], c['arm']) for c in cells if (c['instance'], c['workers']) == (inst, w)]
        self.assertEqual(runs('i1', 1), [(0, 'a'), (0, 'b')])
        self.assertEqual(runs('i1', 2), [(0, 'a'), (0, 'b'), (1, 'b'), (1, 'a'), (2, 'a'), (2, 'b')])
        self.assertEqual(runs('i2', 1), runs('i2', 2))
        self.assertEqual(len(runs('i2', 1)), 4)
        self.assertEqual([c['rep'] for c in cells], sorted(c['rep'] for c in cells))  # rows interleave by repetition
        self.assertEqual(bj.journal_limits(m)['aggregate_wall_seconds'], len(cells) * 32)

    # An entry that is malformed, names nothing in the plan, or overlaps another is refused at submit (#2728).
    def test_bad_cell_repetitions_are_refused(self):
        m = self.manifest(reps=1)
        one = dict(instances=['i1'], repetitions=3)
        for bad in ({}, [], [3], [dict(instances=['i1'])], [dict(one, repetitions=0)], [dict(one, repetitions=True)],
                    [dict(repetitions=3)], [dict(one, instances=['i9'])], [dict(one, instances=[])],
                    [dict(one, instances='i1')], [dict(one, instances=[['i1']])], [dict(one, workers=[2])],
                    [dict(one, arms=['a'])], [one, dict(workers=[1], repetitions=2)]):
            m['run']['cell_repetitions'] = bad
            with self.assertRaisesRegex(bj.JobError, 'cell_repetitions', msg=repr(bad)):
                bj.validate(m)

    # Status counts a job of mixed counts against its whole plan, and the report pairs each row on its own (#2728).
    def test_mixed_counts_run_to_done(self):
        m = self.manifest(reps=1)
        m['run']['cell_repetitions'] = [dict(instances=['i2'], repetitions=3)]
        job = self.job(m)
        self.assertIn('of 8 cells', bj._status_line(bj.job_status(self.jobs / job)))
        self.cli('run', job, check=0)
        status = bj.job_status(self.jobs / job)
        self.assertEqual((status['state'], status['plan'], status['outcomes']), ('done', 8, {'ok': 8}))
        self.assertIn('attempts ok=8 of 8 cells', bj._status_line(status))
        doc = bj.summarize(self.state(job), m)
        self.assertEqual({r['instance']: r['n'] for r in doc['ratios']}, {'i1': 1, 'i2': 3})

    # The manifest's output budget reaches the journal's limits; a non-positive or non-integer one is refused (#1020).
    def test_output_budget_is_read_and_validated(self):
        m = self.manifest(reps=1)
        self.assertEqual(bj.journal_limits(m)['output_bytes'], 1 << 30)
        m['run']['limits']['output_bytes'] = 4 << 30
        bj.validate(m)
        self.assertEqual(bj.journal_limits(m)['output_bytes'], 4 << 30)
        for bad in (0, 1.5, '4G', None):
            m['run']['limits']['output_bytes'] = bad
            with self.assertRaisesRegex(bj.JobError, 'output_bytes'):
                bj.validate(m)

    # Named per-instance inputs are copied and re-hashed, reach argv as {inputs[key]}, and a changed one is refused.
    def test_named_inputs_are_copied_and_templated(self):
        src = self.tmp / 'in.ms'
        src.write_text('x,y\n7\nx+y\n')
        m = self.manifest(reps=1, instances=(('i1', ['ok']),))
        m['instances'][0]['inputs'] = dict(ms=dict(path=str(src), sha256=sha(src)))
        m['arms'][0]['argv'] = ['ok', '{inputs[ms]}']
        job = self.job(m)
        copied = self.jobs / job / 'inputs' / 'i1' / 'ms' / 'in.ms'
        self.assertEqual(sha(copied), sha(src))
        cell = next(c for c in bj.expand(m) if c['arm'] == 'a')
        self.assertEqual(bj.argv(m, cell, self.jobs / job)[-1], str(copied))
        m['instances'][0]['inputs']['ms']['sha256'] = '0' * 64
        with self.assertRaisesRegex(bj.JobError, 'input'):
            bj.validate(m)

    # An externally provisioned comparand may replace the git-archive recipe with a named provenance, never omit both.
    def test_comparand_build_replaces_git_archive(self):
        m = self.manifest(reps=1)
        m['arms'][1]['build'].update(recipe='tools/external/provision.sh', comparand='msolve 0.11.0 tarball')
        bj.validate(m)
        del m['arms'][1]['build']['comparand']
        with self.assertRaisesRegex(bj.JobError, 'git archive'):
            bj.validate(m)

    # The job root may not live under $HOME, where heavy writes reach the system drive.
    def test_jobs_root_under_home_is_refused(self):
        self.env['ZEEBRA_BENCH_JOBS'] = str(Path.home() / 'bench-jobs-should-not-exist')
        r = self.submit(self.manifest())
        self.assertEqual(r.returncode, 64)
        self.assertIn('HOME', r.stderr)
        self.assertFalse((Path.home() / 'bench-jobs-should-not-exist').exists())


    def synthetic(self, walls, mode='dev', flagged=()):
        """A loaded-journal shape: `walls` maps arm -> per-repetition seconds, one instance at 1 worker."""
        m = self.manifest(mode=mode)
        m['instances'] = [dict(name='goldilocks/katsura-4', params={}, competitive=K4)]
        m['arms'][0].update(library='zeebra', library_version='zeebra 0.1.0')
        attempts = []
        for rep in range(max(map(len, walls.values()))):
            for arm, values in walls.items():
                if rep < len(values):
                    aid = f'job:{len(attempts)}:0'
                    report = dict(status='complete', basis_sha256='d1', statistics=dict(symbolic_ns=int(values[rep] * 4e8)))
                    attempts.append(dict(index=len(attempts), try_=0, status='ok', stdout=json.dumps(report).encode(),
                                         cell=dict(instance='goldilocks/katsura-4', workers=1, seed=0, rep=rep, arm=arm),
                                         metadata=dict(attempt_id=aid, process_wall_ns=int(values[rep] * 1e9),
                                                       observed_peak_rss_bytes=40 << 20, solver_peak_rss_bytes=1 << 20,
                                                       before=dict(clock='boost'))))
        stop = dict(reason='complete', contamination=dict(contaminated=len(flagged), total=len(attempts), void=False,
                                                          median_khz={'goldilocks/katsura-4@1w': 4000000}, flagged={f: ['x'] for f in flagged}))
        header = dict(bench_job=dict(job_id='job', manifest_sha256='m' * 64, mode=mode, context=m['context']))
        return dict(header=header, stop=stop, stops=[stop], attempts=attempts, journal_sha256='j' * 64), m

    # The report renders every section from a real job, with stages and digests parsed from the child.
    def test_report_renders_every_section(self):
        job = self.job(self.manifest(instances=(('i1', ['report', 'd1']),), reps=2))
        self.cli('run', job, check=0)
        doc = json.loads(self.cli('report', job, '--json', check=0).stdout)
        self.assertEqual(doc['counts'], dict(attempts=4, statuses=dict(ok=4), contaminated=0, void=False,
                                             stopped=False, inconclusive=0,
                                             selection={'completed-unverified': 4}, campaign={'completion': 4}))
        a = next(r for r in doc['cells'] if r['arm'] == 'a')
        self.assertEqual((a['n'], a['stages_ms']), (2, dict(symbolic=2.0, elimination=3.0)))
        self.assertEqual(doc['digests'], {'i1': ['d1']})
        self.assertEqual(doc['ratios'][0]['verdict']['outcome'], 'stopped')
        self.assertEqual(doc['provenance']['arms'][0]['commit'], COMMIT)
        md = self.cli('report', job, check=0).stdout
        for heading in ('## Provenance', '## Attempts', '## Wall and RSS', '## Stages', '## Scaling',
                        '## Ratios', '## Verification', '## Interference'):
            self.assertIn(heading, md)

    # The report summarizes each attempt's interference telemetry (#1105), and says when there is none.
    def test_report_interference_summary(self):
        state, m = self.synthetic(dict(a=[1.0, 1.0]))
        self.assertIn('No interference telemetry', bj.render(bj.summarize(state, m)))
        metrics = dict(telemetry=1, compilers=3, compilers_on_bench=1, compilers_elsewhere=2,
                       psi=dict(cpu=dict(some=0.012, full=None), memory=dict(unavailable='no pressure/memory'),
                                io=dict(some=0.0, full=0.0)),
                       vmstat=dict(pgscan=40, pswpin=0), ccd_load={'0-7': 0.5, '8-15': 3.25},
                       bench_running=['stress-ng'], rusage=dict(nivcsw=17, majflt=2))
        state['attempts'][1]['metadata']['contamination'] = dict(metrics=metrics)
        doc = bj.summarize(state, m)
        row = doc['interference'][0]
        self.assertEqual((row['attempt'], row['compilers'], row['psi_cpu_some'], row['psi_memory_some']),
                         ('job:1:0', '1/2', 0.012, 'n/a'))
        self.assertEqual((row['pgscan'], row['max_ccd_load'], row['nivcsw'], row['bench_running']),
                         (40, 3.25, 17, ['stress-ng']))
        self.assertEqual(len(doc['interference']), 1)  # the attempt without telemetry is not a row
        md = bj.render(doc)
        self.assertIn('| `job:1:0` | a | goldilocks/katsura-4 | 1 | 1 | 1/2 | 1.2% | n/a | 0.0% | 40 | 3.25 | 17 | 2 | stress-ng |', md)

    # Ratios are paired per repetition through bench_stats; contaminated attempts are excluded and counted.
    def test_report_ratio_and_contamination(self):
        a = [1.00, 1.01, 0.99, 1.00, 1.02, 0.98, 1.00, 1.01, 0.99, 5.0]
        state, m = self.synthetic(dict(a=a, b=[x * 2 for x in a[:9]] + [2.0]), flagged=('job:18:0', 'job:19:0'))
        doc = bj.summarize(state, m)
        r = doc['ratios'][0]
        self.assertEqual((r['arm'], r['baseline'], r['n']), ('b', 'a', 9))
        self.assertAlmostEqual(r['median'], 2.0)
        self.assertEqual(r['verdict']['outcome'], 'regression')
        self.assertEqual(doc['counts']['contaminated'], 2)
        self.assertEqual(len(doc['verification']), 20)
        # Contamination spoils a time, not an answer: a flagged attempt's digest is still checked.
        state, m = self.synthetic(dict(a=[1.0]), flagged=('job:0:0',))
        self.assertEqual(bj.summarize(state, m)['digests'], {'goldilocks/katsura-4': ['d1']})
        # A machine without cpufreq (GitHub runners) has no median clock; the report still renders.
        state['stop']['contamination']['median_khz'] = {'goldilocks/katsura-4@1w': None}
        self.assertIn('median clock (kHz) goldilocks/katsura-4@1w —', bj.render(bj.summarize(state, m)))

    # The report names the clock rule's grouping: a v2 verdict's own, and per cell for a verdict without one.
    def test_report_names_the_clock_grouping(self):
        state, m = self.synthetic(dict(a=[1.0]))
        self.assertEqual(bj.summarize(state, m)['provenance']['clock_grouping'], 'cell')
        self.assertIn('clock rule grouped per cell', bj.render(bj.summarize(state, m)))
        state['stop']['contamination'].update(version=bj.VERDICT_VERSION, grouping='arm')
        self.assertEqual(bj.summarize(state, m)['provenance']['clock_grouping'], 'arm')
        self.assertIn('clock rule grouped per arm', bj.render(bj.summarize(state, m)))
        state['stop'] = dict(reason='cancelled')
        self.assertIsNone(bj.summarize(state, m)['provenance']['clock_grouping'])

    # GNU time's `-f %M` report: the figure is the last line, a signal death is named before it.
    def test_parse_time_report(self):
        p = bj.campaign.parse_time_report
        self.assertEqual(p('12345\n'), (12345, None))
        self.assertEqual(p('Command terminated by signal 2\n4567\n'), (4567, 2))
        self.assertEqual(p('Command exited with non-zero status 1\n890\n'), (890, None))
        self.assertEqual(p(''), (None, None))
        self.assertEqual(p('garbage'), (None, None))
        self.assertIsNone(bj.campaign.gnu_time(str(self.tmp / 'no-such-time')))

    # An attempt's peak is the solver's own when GNU time recorded it, the wrapper tree's bound otherwise.
    def test_peak_rss_prefers_the_solver(self):
        self.assertEqual(bj.peak_rss(dict(observed_peak_rss_bytes=40, solver_peak_rss_bytes=5)),
                         dict(rss=5, rss_basis=bj.RSS_SOLVER))
        self.assertEqual(bj.peak_rss(dict(observed_peak_rss_bytes=40, solver_peak_rss_bytes=None)),
                         dict(rss=40, rss_basis=bj.RSS_TREE))
        self.assertEqual(bj.peak_rss(dict(observed_peak_rss_bytes=40)), dict(rss=40, rss_basis=bj.RSS_TREE))

    # A journal from before #990 has only the tree figure: the scoreboard labels it a bound, the report marks it.
    def test_tree_only_peaks_are_labelled_upper_bounds(self):
        state, m = self.synthetic(dict(a=[1.0, 1.2, 1.1]), mode='publication')
        for a in state['attempts']:
            del a['metadata']['solver_peak_rss_bytes']
        row = bj.competitive_rows(state, m, machine='fixture', scored='a')[0]
        self.assertEqual((row['peak_rss_bytes'], row['peak_rss_basis']), (40 << 20, bj.RSS_TREE))
        self.assertIn('| ≤ 40', bj.render(bj.summarize(state, m)))

    # A real run records the binary's own peak beside the tree's, and the tree's carries the runner (#990).
    def test_run_records_the_solver_peak(self):
        if bj.campaign.gnu_time() is None:
            self.skipTest('GNU time is not installed')
        job = self.job(self.manifest(instances=(('i1', ['ok']), ('i2', ['selfkill'])), reps=1))
        self.cli('run', job)
        by_instance = {a['cell']['instance']: a['metadata'] for a in self.state(job)['attempts']}
        ok = by_instance['i1']
        self.assertGreater(ok['solver_peak_rss_bytes'], 0)
        self.assertLess(ok['solver_peak_rss_bytes'], ok['observed_peak_rss_bytes'])
        # GNU time's 128+N for a signalled binary reads back as -N, as it does without the reporter.
        self.assertEqual(by_instance['i2']['exit'], -signal.SIGTERM)

    # perf's `-x,` report: the user-only events this box's paranoid level gives, hybrid PMUs summed, gaps None.
    def test_parse_perf_stat(self):
        p = bj.campaign.parse_perf_stat
        here = ('# started on Sun Nov 22 15:12:20 2026\n\n'
                '1431043761,,cycles:u,335480602,100.00,,\n335.48,msec,task-clock:u,335480602,100.00,,\n')
        self.assertEqual(p(here), dict(cycles=1431043761, task_clock_ms=335.48, cycles_event='cycles:u'))
        hybrid = ('100,,cpu_core/cycles/u,1,100.00,,\n50,,cpu_atom/cycles/u,1,100.00,,\n'
                  '0.10,msec,task-clock,1,100.00,,\n')
        self.assertEqual(p(hybrid)['cycles'], 150)
        self.assertEqual(p('<not counted>,,cycles:u,0,0.00,,\n1.0,msec,task-clock:u,1,100.00,,\n'),
                         dict(cycles=None, task_clock_ms=1.0, cycles_event='cycles:u'))
        self.assertEqual(p('# started on Sun Nov 22 15:14:17 2026\n\n'),
                         dict(cycles=None, task_clock_ms=None, cycles_event=None))

    # Cycles per task-clock millisecond is kHz; either count missing, or no CPU time, gives no clock.
    def test_effective_khz(self):
        e = bj.campaign.effective_khz
        self.assertEqual(e(1431043761, 335.48), 4265660)
        for cycles, ms in ((None, 1.0), (1000, None), (1000, 0.0)):
            self.assertIsNone(e(cycles, ms))

    # perf is used only where perf_event_paranoid lets this user count its own processes (2 or lower).
    def test_perf_gating(self):
        allowed = bj.campaign.perf_permitted
        self.assertEqual([allowed(t) for t in ('-1\n', '0', '1', '2\n', '3', '4', '', 'x')],
                         [True, True, True, True, False, False, False, False])
        paranoid = self.tmp / 'paranoid'
        paranoid.write_text('3\n')
        self.assertIsNone(bj.campaign.perf_stat(shutil.which('perf') or '/usr/bin/perf', paranoid))
        self.assertIsNone(bj.campaign.perf_stat(str(self.tmp / 'no-such-perf')))
        self.assertIsNone(bj.campaign.perf_stat())  # ZEEBRA_BENCH_PERF='' turns it off

    # The attempt's clock is the cycle count's where perf produced one, else the sampled median, else the snapshots'.
    def test_attempt_clock_fallback(self):
        clock = bj.campaign.attempt_clock
        freq = dict(median_khz=1430000)
        self.assertEqual(clock(dict(perf=dict(effective_khz=4100000), freq=freq)), (4100000, 'perf-cycles'))
        self.assertEqual(clock(dict(perf=dict(effective_khz=None), freq=freq)), (1430000, 'sampled'))
        self.assertEqual(clock(dict(perf=None, freq=freq)), (1430000, 'sampled'))
        self.assertEqual(clock(dict(freq=freq)), (1430000, 'sampled'))
        self.assertEqual(clock(dict(perf=None, freq=None)), (None, 'snapshot'))

    # The solver pid is the first descendant of the runner's child that is no longer a wrapper (#328 class).
    def test_solver_pid(self):
        pid = bj.campaign.solver_pid
        wrappers = {'taskset', 'timeout', 'time'}
        tree = {101: (100, 'time'), 102: (101, 'child'), 103: (1, 'child'), 104: (102, 'worker')}
        self.assertEqual(pid(tree, 100, wrappers), 102)
        self.assertEqual(pid({101: (100, 'child'), 103: (1, 'child')}, 100, wrappers), 101)  # no GNU time
        # Forked but not yet exec'd: the child still carries its parent's wrapper name.
        self.assertIsNone(pid({101: (100, 'time'), 102: (101, 'time')}, 100, wrappers))
        self.assertIsNone(pid({103: (1, 'child')}, 100, wrappers))

    # Attempts are judged against attempts clocked the same way: a sampled straggler is not compared with cycle counts.
    def test_clock_sources_are_grouped_apart(self):
        rows = self.clock_rows(dict(grobx=[4100000] * 4 + [1430000]))
        for i, (_, _, c) in enumerate(rows):
            c['clock_source'] = 'perf-cycles' if i < 4 else 'sampled'
        s = bj.session_verdict_of(rows, 'dev', 'bench-job-job')
        self.assertEqual((s['contaminated'], s['void'], s['version']), (0, False, 3))
        self.assertEqual(s['median_khz'], {'wide64/eco-12@1w/grobx/perf-cycles': 4100000,
                                           'wide64/eco-12@1w/grobx': 1430000})
        self.assertEqual(s['clock_sources'], {'perf-cycles': 4, 'sampled': 1})
        # A journal from before cycle counting has no source and keeps version 2's keys.
        legacy = bj.session_verdict_of(self.clock_rows(dict(grobx=[4100000] * 3)), 'dev', 'bench-job-job')
        self.assertEqual(list(legacy['median_khz']), ['wide64/eco-12@1w/grobx'])

    # contamination() feeds the cycle-count clock to the clock rule and names its source.
    def test_contamination_records_the_clock_source(self):
        before = dict(at='2026-11-21T00:00:00Z', load1=0, compilers=0, cpus=[dict(cpu=0, khz=1)],
                      stat=[dict(cpu=0, role='bench', busy=0, total=0)], rest_stat=None)
        after = dict(before, at='2026-11-21T00:00:10Z', stat=[dict(cpu=0, role='bench', busy=1000, total=1000)])
        r = dict(before=before, after=after, cpu_seconds=10.0, freq=dict(median_khz=1430000),
                 perf=dict(effective_khz=4100000))
        c = bj.contamination(r, self.manifest(), 'job')
        self.assertEqual((c['clock_source'], c['metrics']['median_khz']), ('perf-cycles', 4100000))
        r['perf'] = None
        c = bj.contamination(r, self.manifest(), 'job')
        self.assertEqual((c['clock_source'], c['metrics']['median_khz']), ('sampled', 1430000))

    def perf_or_skip(self):
        os.environ['ZEEBRA_BENCH_PERF'] = shutil.which('perf') or '/usr/bin/perf'
        perf = bj.campaign.perf_stat()
        if perf is None:
            self.skipTest('perf cannot count this user\'s processes here')
        return perf

    # Counting attaches to the solver itself: the guard still watches it, and the timeout's INT still stops it.
    def test_run_child_counts_cycles_without_moving_the_guard_or_the_signal(self):
        perf = self.perf_or_skip()
        r = bj.campaign.run_child([str(self.child), 'spin', '100000000'], '0', 1, kill_after_s=5,
                                  guard=('child', str(self.child), 1 << 30), rss_reporter=bj.campaign.gnu_time(),
                                  perf=perf)
        self.assertEqual(r['returncode'], 124)  # the timeout reached the solver under counting
        self.assertLess(r['process_wall_ns'], 4e9)
        self.assertEqual(r['rss_guard_rc'], 0, r['rss_guard_stderr'])  # 1 would be "guarded nothing"
        self.assertIsNotNone(r['perf']['pid'])
        self.assertGreater(r['perf']['task_clock_ms'], 100)
        self.assertGreater(r['perf']['effective_khz'], 100000)
        self.assertEqual(bj.campaign.attempt_clock(r)[1], 'perf-cycles')

    # A job run with perf available records the counts and judges the clock from them.
    def test_run_records_cycle_counts(self):
        self.perf_or_skip()
        self.env['ZEEBRA_BENCH_PERF'] = os.environ['ZEEBRA_BENCH_PERF']
        self.fake_context()
        job = self.job(self.manifest(instances=(('i1', ['spin', '300000']),), reps=1))
        self.cli('run', job, check=0)
        md = self.state(job)['attempts'][0]['metadata']
        self.assertGreater(md['perf']['effective_khz'], 100000)
        self.assertEqual(md['contamination']['clock_source'], 'perf-cycles')
        self.assertEqual(md['contamination']['metrics']['median_khz'], md['perf']['effective_khz'])

    def publication(self, cells, workers=(1,), arms=None):
        """A publication job's loaded journal from `cells`: (arm, workers, wall seconds, digest) per
        clean attempt. `arms` maps arm name -> manifest overrides (library, workers, commit)."""
        state, m = self.synthetic(dict(a=[]), mode='publication')
        m['run']['workers'] = list(workers)
        base = {k: v for k, v in m['arms'][1].items() if k not in ('library', 'library_version')}
        m['arms'] = [dict(base, name=name, **over) for name, over in arms.items()]
        state['attempts'] = [
            dict(index=i, try_=0, status='ok',
                 stdout=json.dumps(dict(status='complete', basis_sha256=digest)).encode(),
                 cell=dict(instance='goldilocks/katsura-4', workers=w, seed=0, rep=i, arm=arm),
                 metadata=dict(attempt_id=f'job:{i}:0', process_wall_ns=int(wall * 1e9),
                               observed_peak_rss_bytes=40 << 20, solver_peak_rss_bytes=1 << 20,
                               before=dict(clock='boost')))
            for i, (arm, w, wall, digest) in enumerate(cells)]
        return state, m

    # The scoreboard bridge emits the committed CompetitiveRecord fixture that board.rs's test loads:
    # a Zeebra row and a competitor row that pair, both carrying the reference's invariants.
    def test_competitive_rows_match_the_fixture(self):
        state, m = self.publication(
            [('zeebra', 1, 1.0, 'd1'), ('msolve', 1, 2.1, 'd1'), ('zeebra', 1, 1.2, 'd1'),
             ('msolve', 1, 2.0, 'd1'), ('zeebra', 1, 1.1, 'd1')],
            arms=dict(zeebra=dict(library='zeebra', library_version='zeebra 0.1.0'),
                      msolve=dict(library='msolve', library_version='msolve 0.11.0', commit='a1b2c3d4e5')))
        rows = bj.competitive_rows(state, m, machine='fixture', references=REFS)
        self.assertEqual(rows, json.loads(FIXTURE.read_text())['rows'])
        dev_state, dev = self.synthetic(dict(a=[1.0]))
        with self.assertRaises(bj.JobError):
            bj.competitive_rows(dev_state, dev, machine='fixture')

    # A scoreboard row's build is the stamp read from the measured binary, not the manifest's own word for it.
    def test_competitive_rows_carry_the_embedded_build_stamp(self):
        state, m = self.publication([('z', 1, 1.0, 'd1'), ('m', 1, 2.0, 'd1')], arms=dict(z={}, m=dict(library='msolve')))
        rows = {r['library']: r['environment']['build']
                for r in bj.competitive_rows(state, m, machine='x', builds=dict(z=[FAT], m=[]))}
        self.assertEqual(rows['zeebra'], FAT)
        self.assertEqual(rows['msolve'], f"{m['arms'][1]['build']['profile']}, {m['arms'][1]['build']['flags']}")

    # Rows cover only the worker counts each arm ran: an arm with its own `workers` list gets no row,
    # and so no false "failed", at a count it never ran.
    def test_competitive_rows_cover_only_the_workers_each_arm_ran(self):
        state, m = self.publication([('z', 1, 1.0, 'd1'), ('m', 1, 2.0, 'd1'), ('m', 4, 0.9, 'd1')],
                                    workers=(1, 4), arms=dict(z=dict(workers=[1]), m=dict(library='msolve')))
        rows = bj.competitive_rows(state, m, machine='x')
        self.assertEqual(sorted((r['library'], r['limits']['workers']) for r in rows),
                         [('msolve', 1), ('msolve', 4), ('zeebra', 1)])
        self.assertTrue(all(r['outcome'] == 'complete' for r in rows))

    # A competitor row pairs with the scored Zeebra arm: the same environment.commit and policy
    # (board.rs `comparable_with`), whatever its own upstream commit and however many attempts each
    # arm kept. Any other Zeebra arm is labelled apart, so it never pairs by accident.
    def test_competitive_rows_pair_with_the_scored_arm(self):
        cells = [('z', 1, 1.0, 'd1'), ('z', 1, 1.1, 'd1'), ('z', 1, 1.2, 'd1'), ('m', 1, 2.0, 'd1'),
                 ('m', 1, 2.2, 'd1'), ('z2', 1, 0.9, 'd1')]
        arms = dict(z=dict(), m=dict(library='msolve', commit='a1b2c3d4e5'), z2=dict(commit='beef' * 10))
        state, m = self.publication(cells, arms=arms)
        with self.assertRaisesRegex(bj.JobError, 'several Zeebra arms'):
            bj.competitive_rows(state, m, machine='x')
        with self.assertRaisesRegex(bj.JobError, 'not a Zeebra arm'):
            bj.competitive_rows(state, m, machine='x', scored='m')
        rows = {r['library'] + r['environment']['commit']: r for r in
                bj.competitive_rows(state, m, machine='x', scored='z')}
        z, comp, z2 = rows['zeebra' + COMMIT[:8]], rows['msolve' + COMMIT[:8]], rows['zeebrabeefbeef']
        for k in ('commit', 'policy', 'machine', 'cpu', 'build'):
            self.assertEqual(z['environment'][k], comp['environment'][k], k)
        self.assertNotEqual(z['environment']['policy'], z2['environment']['policy'])
        self.assertIn('(z2 arm)', z2['environment']['policy'])

    # With a reference, a row is timed only over attempts whose basis digest equals it and carries the
    # reference's invariants; an arm none of whose attempts match is failed, never timed.
    def test_competitive_rows_carry_reference_checked_invariants(self):
        cells = [('z', 1, 1.0, 'd1'), ('z', 1, 9.0, 'WRONG'), ('z', 1, 1.2, 'd1'), ('m', 1, 2.0, 'WRONG'),
                 ('g', 1, 3.0, None)]
        state, m = self.publication(cells, arms=dict(z=dict(), m=dict(library='msolve'), g=dict(library='grobx')))
        rows = {r['library']: r for r in bj.competitive_rows(state, m, machine='x', references=REFS,
                                                              attempt_digests={'job:4:0': 'd1'})}
        z = rows['zeebra']
        self.assertEqual((z['outcome'], z['wall_nanos']), ('complete', 1_100_000_000))
        self.assertEqual(z['invariants'], REFS['goldilocks/katsura-4']['invariants'])
        self.assertEqual(z['verification'], dict(checked_against='Singular std, redSB', shared_invariants=2,
                                                 note='basis digest equal to the reference on 2/3 clean attempts'))
        self.assertEqual((rows['msolve']['outcome'], rows['msolve']['outcome_detail']),
                         ('failed', 'no attempt matched the independent reference'))
        self.assertNotIn('invariants', rows['msolve'])
        # A digest supplied by the caller stands in for a child that prints none.
        self.assertEqual((rows['grobx']['outcome'], rows['grobx']['wall_nanos']), ('complete', 3_000_000_000))
        # Without a reference nothing is claimed checked.
        bare = bj.competitive_rows(state, m, machine='x')
        self.assertTrue(all('invariants' not in r and 'verification' not in r for r in bare))

    # A child that exits 0 but reports a refusal is counted by its selection status and never timed.
    def test_refusal_reported_with_exit_zero_is_not_timed(self):
        state, m = self.synthetic(dict(a=[1.0, 1.0], b=[2.0, 2.0]))
        state['attempts'][1]['stdout'] = json.dumps(dict(status='refused', error='Unsupported { reason: "x" }')).encode()
        doc = bj.summarize(state, m)
        self.assertEqual(doc['counts']['selection'], {'completed-unverified': 3, 'unsupported': 1})
        b = next(c for c in doc['cells'] if c['arm'] == 'b')
        self.assertEqual(b['n'], 1)
        self.assertEqual(doc['selection'][1]['status'], 'unsupported')
        self.assertIn('## Selection outcomes', bj.render(doc))

    # A real job reaches each child-reported status plus the harness's timeout and process failure.
    def test_a_job_reports_every_selection_status_it_can_reach(self):
        cases = (('verified', ['emit', 'complete', 'true']), ('unverified', ['emit', 'complete', 'false']),
                 ('unsupported', ['emit', 'unsupported', 'false']), ('memory', ['emit', 'memory-refusal', 'false']),
                 ('time-stop', ['emit', 'time-stop', 'false']), ('wrong', ['emit', 'incorrect-output', 'false']),
                 ('crash', ['fail']), ('slow', ['sleep', '20']))
        job = self.job(self.manifest(instances=cases, reps=1, wall=1))
        self.cli('run', job, check=0)
        doc = json.loads(self.cli('report', job, '--json', check=0).stdout)
        by_instance = {s['instance']: s['status'] for s in doc['selection'] if s['arm'] == 'a'}
        self.assertEqual(by_instance, {'verified': 'completed-verified', 'unverified': 'completed-unverified',
                                       'unsupported': 'unsupported', 'memory': 'memory-refusal',
                                       'time-stop': 'timeout', 'wrong': 'incorrect-output',
                                       'crash': 'process-failure', 'slow': 'timeout'})
        self.assertEqual({c['instance'] for c in doc['cells']}, {'verified', 'unverified'})
        slow = next(s for s in doc['selection'] if s['instance'] == 'slow')
        self.assertEqual((slow['completion_ms'], slow['censored_at_ms']), (None, 1000.0))

    # An arm's task contract and configuration id, and an instance's lineage keys, reach every record.
    def test_selection_records_carry_contract_configuration_and_lineage(self):
        m = self.manifest(instances=(('i1', ['ok']),), reps=1)
        m['arms'][0].update(contract='T-GB', configuration='conv-w1')
        m['instances'][0]['lineage'] = dict(family_id='katsura', formulation_id='katsura-4')
        job = self.job(m)
        self.cli('run', job, check=0)
        doc = json.loads(self.cli('report', job, '--json', check=0).stdout)
        a = next(s for s in doc['selection'] if s['arm'] == 'a')
        self.assertEqual((a['contract'], a['configuration'], a['lineage']),
                         ('T-GB', 'conv-w1', dict(family_id='katsura', formulation_id='katsura-4')))
        b = next(s for s in doc['selection'] if s['arm'] == 'b')
        self.assertEqual((b['contract'], b['configuration']), (None, 'b'))
        for key, value in (('contract', 'T-FAST'), ('configuration', 'has space')):
            bad = self.manifest(instances=(('i1', ['ok']),), reps=1)
            bad['arms'][0][key] = value
            self.assertNotEqual(self.submit(bad).returncode, 0, key)
        bad = self.manifest(instances=(('i1', ['ok']),), reps=1)
        bad['instances'][0]['lineage'] = dict(family_id=3)
        self.assertNotEqual(self.submit(bad).returncode, 0)

    # With references, a matching digest is verified and a wrong one is incorrect-output and untimed.
    def test_references_verify_attempts(self):
        state, m = self.synthetic(dict(a=[1.0, 1.0]))
        state['attempts'][1]['stdout'] = json.dumps(dict(status='complete', basis_sha256='bad')).encode()
        doc = bj.summarize(state, m, references={'goldilocks/katsura-4': 'd1'})
        self.assertEqual(doc['counts']['selection'], {'completed-verified': 1, 'incorrect-output': 1})
        self.assertEqual(doc['cells'][0]['n'], 1)


# A reservation that knows the whole-box mode: `status` reports it, and every call is logged with
# whether the box was reserved when it was made.
WHOLE_BOX_RESERVE = ('#!/bin/sh\ncase "$1" in\n'
                     '  status) if [ -e "$WB_STATE" ]; then echo "status=reserved mode=whole-box"; exit 0; fi\n'
                     '    echo status=released; exit 1 ;;\n'
                     '  reserve) echo "reserve $2" >>"$WB_LOG"; [ -z "${WB_RESERVE_RC:-}" ] || exit "$WB_RESERVE_RC"\n'
                     '    : >"$WB_STATE"; exit 0 ;;\n'
                     '  release) echo "release $2" >>"$WB_LOG"; rm -f "$WB_STATE"; exit 0 ;;\n'
                     '  run) ;;\n  *) exit 64 ;;\nesac\n'
                     'echo "run $3 exclusive=${ZEEBRA_BENCH_RESERVE_EXCLUSIVE:-} '
                     'reserved=$([ -e "$WB_STATE" ] && echo yes || echo no)" >>"$WB_LOG"\n'
                     '[ -z "${WB_RUN_RC:-}" ] || exit "$WB_RUN_RC"\n'
                     'shift 3\nexec "$@"\n')
ANNOUNCE = '#!/bin/sh\necho "$1|$2|$3" >>"$ANNOUNCE_LOG"\nexit "${ANNOUNCE_RC:-0}"\n'
GIB = 1 << 30


class WholeBoxTest(unittest.TestCase):
    """#1729: whole-box sessions, placement, the memory check and the window, over a synthetic
    topology shaped like the bench host (8 CCDs of 8 cores, siblings 64 above)."""
    tearDown = BenchJobTest.tearDown
    manifest = BenchJobTest.manifest
    submit = BenchJobTest.submit
    cli = BenchJobTest.cli
    job = BenchJobTest.job
    state = BenchJobTest.state

    def setUp(self):
        BenchJobTest.setUp(self)
        sysfs = bench_host_sysfs(self.tmp / 'sys')
        for name, text in (('wb-reserve.sh', WHOLE_BOX_RESERVE), ('announce.sh', ANNOUNCE)):
            (self.tmp / name).write_text(text)
            (self.tmp / name).chmod(0o755)
        self.meminfo = self.tmp / 'meminfo'
        self.memory(100)
        self.env.update(ZEEBRA_BENCH_RESERVE_SYS=str(sysfs), ZEEBRA_BENCH_PLACEMENT_ALLOWED='0-127',
                        ZEEBRA_BENCH_JOB_RESERVE=str(self.tmp / 'wb-reserve.sh'),
                        ZEEBRA_BENCH_JOB_ANNOUNCE=str(self.tmp / 'announce.sh'),
                        ZEEBRA_BENCH_JOB_MEMINFO=str(self.meminfo), WB_STATE=str(self.tmp / 'wb-state'),
                        WB_LOG=str(self.tmp / 'wb-log'), ANNOUNCE_LOG=str(self.tmp / 'announce-log'))
        os.environ.update(self.env)

    def memory(self, gib):
        self.meminfo.write_text(f'MemTotal:       527413268 kB\nMemAvailable:   {gib * GIB // 1024} kB\n')

    def window(self, start=-3600, end=3600):
        at = lambda s: (bj.datetime.datetime.now(bj.datetime.timezone.utc)
                        + bj.datetime.timedelta(seconds=s)).isoformat(timespec='seconds')
        self.jobs.mkdir(exist_ok=True)
        w = dict(schema=bj.WINDOW_SCHEMA, start=at(start), end=at(end), tracker=1738, note=None,
                 declared_by='test', declared_at=at(0))
        (self.jobs / 'whole-box-window.json').write_text(json.dumps(w))
        return w

    def whole_box(self, workers=(1, 8), **run):
        m = self.manifest(instances=(('i1', ['ok']),), reps=1)
        limits = dict(m['run']['limits'], rss_bytes=GIB, **run.pop('limits', {}))
        m['run'].update(dict(dict(session='whole-box', cpus='0-127', workers=list(workers)), **run), limits=limits)
        return m

    def log(self, name='wb-log'):
        path = self.tmp / name
        return path.read_text().splitlines() if path.exists() else []

    def events(self):
        return [line.split('|')[0] for line in self.log('announce-log')]

    # A whole-box job states its ceiling, and its session, placement and SMT counts are checked at submit.
    def test_submit_checks_the_session_keys(self):
        m = self.whole_box()
        m['run']['limits']['rss_bytes'] = None
        self.assertIn('memory ceiling', self.submit(m).stderr)
        self.assertIn('run.session', self.submit(self.whole_box(session='half-box')).stderr)
        self.assertIn('smt_workers', self.submit(self.whole_box(smt_workers=[128])).stderr)
        self.assertEqual(self.submit(self.whole_box(workers=(1, 64, 128), smt_workers=[128],
                                                    workers_reason='a test of the session keys')).returncode, 0)
        # 16 workers on one CCD's 16 threads pair every worker with another on its core.
        paired = self.whole_box(workers=(16,), cpus='0-7,64-71')
        r = self.submit(paired)
        self.assertEqual(r.returncode, 64)
        self.assertIn('SMT siblings must stay idle', r.stderr)

    # #1803 (M42 plan §5): no scored read is whole-box. A count above 32 workers is refused at submit
    # unless the manifest states why, in run.workers_reason; at or below 32 no reason is asked.
    def test_more_than_32_workers_needs_a_stated_reason(self):
        self.assertEqual(bj.WORKER_CAP, 32)
        for reason in (None, '', '  ', 7):
            m = self.whole_box(workers=(8, 64))
            if reason is not None:
                m['run']['workers_reason'] = reason
            r = self.submit(m)
            self.assertEqual(r.returncode, 64, reason)
            self.assertIn('above the 32-worker cap', r.stderr)
        self.assertEqual(self.submit(self.whole_box(workers=(8, 64), workers_reason='#1795: seven CCDs')).returncode, 0)
        self.assertEqual(self.submit(self.whole_box(workers=(1, 32))).returncode, 0)

    # Outside a declared window nothing starts: not `run`, not the queue, and nothing is reserved or announced.
    def test_no_start_outside_a_window(self):
        job = self.job(self.whole_box())
        r = self.cli('run', job, check=3)
        self.assertIn('no whole-box window is declared', r.stderr)
        r = self.cli('run', '--next', check=1)
        self.assertIn('stays queued', r.stderr)
        self.window(start=600, end=4000)
        self.assertIn('opens at', self.cli('run', job, check=3).stderr)
        self.window(start=-4000, end=-600)
        self.assertIn('closed at', self.cli('run', job, check=3).stderr)
        self.assertEqual(json.loads(self.cli('status', job, '--json').stdout)['state'], 'queued')
        self.assertEqual((self.log(), self.events()), ([], []))

    # An attempt that could outrun the window does not start in it.
    def test_an_attempt_must_fit_the_window(self):
        job = self.job(self.whole_box())
        self.window(end=20)
        self.assertIn('would outrun the window', self.cli('run', job, check=3).stderr)
        self.assertEqual(self.log(), [])

    # Inside a window the session announces, reserves every CCD, runs under the exclusive lock,
    # releases and announces the end; each attempt records its mask, the window and the ceiling.
    def test_a_session_reserves_announces_and_releases(self):
        w = self.window()
        job = self.job(self.whole_box())
        self.cli('run', job, check=0)
        self.assertEqual(self.log(), ['reserve --whole-box', 'run 0-127 exclusive=1 reserved=yes', 'release --force'])
        self.assertEqual(self.events(), ['start', 'end'])
        self.assertIn('Every CCD is released', self.log('announce-log')[1])
        self.assertFalse((self.tmp / 'wb-state').exists())
        attempts = self.state(job)['attempts']
        self.assertEqual([a['status'] for a in attempts], ['ok'] * 4)
        session = next(a['metadata']['session'] for a in attempts if a['cell']['workers'] == 8)
        self.assertEqual(session['window'], dict(start=w['start'], end=w['end'], tracker=1738))
        self.assertEqual(session['memory'], dict(ceiling_bytes=GIB, headroom_bytes=bj.MEMORY_HEADROOM,
                                                 available_bytes=100 * GIB))
        self.assertEqual(session['placement'], dict(mask='0-7', cpus=8, ccds=[0], smt='idle', rule='whole-ccd',
                                                    launch_affinity='0-127'))

    # #1795: `run.park` is a whole-box key, and a park on a CCD an attempt uses is refused at submit.
    def test_submit_checks_the_park(self):
        seven = dict(workers=(32, 56), cpus='0-63,120-127', workers_reason='#1795: the seven-CCD arm')
        self.assertEqual(self.submit(self.whole_box(park='56-63,120-127', **seven)).returncode, 0)
        self.assertIn('CCD 7', self.submit(self.whole_box(workers=(8, 64), workers_reason='#1762', park='127')).stderr)
        self.assertIn('run.park', self.submit(self.whole_box(park='5-x', **seven)).stderr)
        m = self.whole_box(park='56-63,120-127', **seven)
        del m['run']['session']
        m['run']['placement'] = 'whole-ccd'
        self.assertIn('run.park', self.submit(m).stderr)

    # #1795: a session with `run.park` parks the fenced slices there, says so, and records it per attempt.
    def test_a_session_parks_where_the_manifest_says(self):
        self.window()
        reserve = self.tmp / 'wb-reserve.sh'
        reserve.write_text(WHOLE_BOX_RESERVE.replace('reserve) echo "reserve $2"',
                                                     'reserve) echo "reserve $2 park=${ZEEBRA_BENCH_RESERVE_PARK:-}"'))
        job = self.job(self.whole_box(workers=(56,), cpus='0-63,120-127', park='56-63,120-127',
                                      workers_reason='#1795: the seven-CCD arm'))
        self.cli('run', job, check=0)
        self.assertEqual(self.log()[0], 'reserve --whole-box park=56-63,120-127')
        self.assertIn('leaves CPUs 56-63,120-127', self.log('announce-log')[0])
        self.assertNotIn('takes every CCD now', self.log('announce-log')[0])
        session = self.state(job)['attempts'][0]['metadata']['session']
        self.assertEqual(session['park'], '56-63,120-127')
        self.assertEqual(session['placement']['ccds'], list(range(7)))
        plain = self.job(self.whole_box())
        self.cli('run', plain, check=0)
        self.assertEqual(self.log()[3], 'reserve --whole-box park=')

    # A runner that fails still gives the box back and says so.
    def test_a_failed_runner_releases_the_box(self):
        self.window()
        job = self.job(self.whole_box())
        self.env['WB_RUN_RC'] = '9'
        self.cli('run', job, check=9)
        self.assertEqual(self.log()[-1], 'release --force')
        self.assertEqual(self.events(), ['start', 'end'])
        self.assertIn('runner rc 9', self.log('announce-log')[1])

    # A reservation that cannot be taken ends the session with a release and an announced end.
    def test_a_failed_reserve_releases_and_announces(self):
        self.window()
        job = self.job(self.whole_box())
        self.env['WB_RESERVE_RC'] = '2'
        self.assertIn('reserve --whole-box rc 2', self.cli('run', job, check=3).stderr)
        self.assertEqual(self.log(), ['reserve --whole-box', 'release --force'])
        self.assertEqual(self.events(), ['start', 'end'])

    # A start that cannot be announced reserves nothing.
    def test_no_reservation_without_an_announcement(self):
        self.window()
        job = self.job(self.whole_box())
        self.env['ANNOUNCE_RC'] = '1'
        self.assertIn('could not announce', self.cli('run', job, check=3).stderr)
        self.assertEqual(self.log(), [])

    # Memory short of the ceiling plus headroom refuses the session before it reserves.
    def test_memory_is_checked_against_the_ceiling(self):
        self.window()
        job = self.job(self.whole_box(limits=dict(memory_max_bytes=96 * GIB)))
        r = self.cli('run', job, check=3)
        self.assertIn('100.0 GiB available, and the attempt needs its 96.0 GiB ceiling plus 8.0 GiB', r.stderr)
        self.assertEqual(self.log(), [])
        self.memory(104)
        self.assertEqual(bj.memory_check(bj.load_manifest(self.jobs / job))[0], None)
        self.meminfo.unlink()
        self.assertIn('could not be read', bj.memory_check(bj.load_manifest(self.jobs / job))[0])

    # A capped attempt that finds memory short is journaled `memory-refused`, which `resume` may continue.
    def test_a_capped_attempt_is_refused_when_memory_is_short(self):
        m = self.manifest(instances=(('i1', ['ok']),), reps=1)
        m['run']['limits']['memory_max_bytes'] = 200 * GIB
        job = self.job(m)
        self.cli('run', job, check=3)
        stop = self.state(job)['stop']
        self.assertEqual((stop['reason'], stop['ceiling_bytes'], stop['available_bytes']),
                         ('memory-refused', 200 * GIB, 100 * GIB))
        self.assertEqual(json.loads(self.cli('status', job, '--json').stdout)['state'], 'refused')
        self.assertIn('memory-refused', bj.RESUMABLE_STOPS)

    # A 64-worker launch confined to two CCDs fails placement validation and runs nothing.
    def test_a_confined_launch_fails_placement(self):
        m = self.manifest(instances=(('i1', ['ok']),), reps=1)
        m['run'].update(placement='whole-ccd', cpus='0-63', workers=[64], workers_reason='a confined launch')
        job = self.job(m)
        self.env['ZEEBRA_BENCH_PLACEMENT_ALLOWED'] = '8-23,72-87'
        r = self.cli('run', job, check=3)
        stop = self.state(job)['stop']
        self.assertEqual((stop['reason'], stop['launch_affinity']), ('placement-refused', '8-23,72-87'))
        self.assertIn('outside the launch affinity 8-23,72-87 (32 CPUs)', stop['problem'])
        self.assertEqual(self.state(job)['attempts'], [])
        self.assertIn('placement-refused', r.stderr)

    # A window that closes between attempts stops the job as `window-closed`, not as a failure.
    def test_a_closing_window_stops_between_attempts(self):
        m = self.whole_box()
        self.window()
        self.assertEqual(bj.start_refusal(m, 1)['kind'], 'whole-box')
        self.window(end=30)
        refusal = bj.start_refusal(m, 1)
        self.assertEqual(refusal['refused'], 'window-closed')
        self.assertIn('window-closed', bj.RESUMABLE_STOPS)

    # The window: declared with an announcement, shown with three outcomes, and cleared.
    def test_window_declare_show_clear(self):
        self.assertEqual(self.cli('window', 'show').returncode, 1)
        self.cli('window', 'declare', '--start', '2026-01-01T00:00:00Z', '--end', '2999-01-01T00:00:00Z',
                 '--tracker', '1738', '--note', 'package A', check=0)
        self.assertEqual(self.events(), ['window declared'])
        shown = self.cli('window', 'show', check=0)
        self.assertEqual(json.loads(shown.stdout)['tracker'], 1738)
        self.assertEqual(self.cli('quiet-needed', check=0).stdout.split()[0], 'whole-box')
        self.cli('window', 'clear', check=0)
        self.assertEqual(self.cli('window', 'show').returncode, 1)
        self.cli('window', 'declare', '--start', '2026-01-02T00:00:00Z', '--end', '2026-01-01T00:00:00Z',
                 '--tracker', '1738', check=64)
        self.cli('window', 'declare', '--start', '2026-01-01T00:00:00', '--end', '2026-01-02T00:00:00',
                 '--tracker', '1738', check=64)
        self.env['ANNOUNCE_RC'] = '1'
        self.cli('window', 'declare', '--start', '2026-01-01T00:00:00Z', '--end', '2999-01-01T00:00:00Z',
                 '--tracker', '1738', check=2)
        self.assertFalse((self.jobs / 'whole-box-window.json').exists())
        (self.jobs / 'whole-box-window.json').write_text('{"schema": "other"}')
        self.assertEqual(self.cli('window', 'show').returncode, 2)

    # A whole-box reservation no session holds is released by `window sweep`; a held one is left.
    def test_sweep_releases_an_orphaned_whole_box(self):
        self.window()
        self.assertEqual(self.cli('window', 'sweep', check=0).stdout.strip(), 'nothing to release')
        (self.tmp / 'wb-state').write_text('')
        lock = open(self.jobs / 'whole-box.lock', 'a')
        bj.fcntl.flock(lock, bj.fcntl.LOCK_EX)
        self.assertEqual(self.cli('window', 'sweep', check=0).stdout.strip(), 'nothing to release')
        lock.close()
        self.assertIn('released an orphaned', self.cli('window', 'sweep', check=0).stdout)
        self.assertEqual((self.log(), self.events()), (['release --force'], ['end']))

    # `drain` holds an unattended whole-box job outside a window and takes no reservation for it.
    def test_drain_holds_a_whole_box_job_outside_a_window(self):
        path = self.tmp / 'manifest.json'
        path.write_text(json.dumps(self.whole_box()))
        job = self.cli('submit', '--unattended', str(path), check=0).stdout.split()[-1]
        r = self.cli('drain', '--once', check=1)
        self.assertIn('held: no whole-box window is declared', r.stdout)
        self.assertEqual(self.log(), [])
        self.window()
        self.cli('drain', '--once', check=0)
        self.assertEqual(self.log(), ['reserve --whole-box', 'run 0-127 exclusive=1 reserved=yes', 'release --force'])
        self.assertEqual(json.loads(self.cli('status', job, '--json').stdout)['state'], 'done')

    # Spare CPUs the machine cannot give the harness (a small CI runner) count as no spare CPU, not a crash.
    def test_an_unusable_spare_set_is_no_spare_set(self):
        m = self.whole_box()
        m['run']['cpus'] = '4000-4003'
        real, before = bj.campaign.run_child, os.sched_getaffinity(0)
        bj.campaign.run_child = lambda *a, **k: dict(cpu_seconds=0.0)
        try:
            r = bj.run_attempt(m, ['true'], '4000', None, Path('/nonexistent'), Path('/nonexistent'))
        finally:
            bj.campaign.run_child = real
        self.assertEqual(r['own_cpu_s'], r['harness_cpu_seconds'])
        self.assertEqual(os.sched_getaffinity(0), before)

    # The attempt's RSS ceiling reaches the solver through argv, for `m34_matrix --memory-ceiling` (#1730).
    def test_argv_can_name_the_rss_ceiling(self):
        m = self.whole_box()
        m['arms'][0]['argv'] = ['--memory-ceiling', '{rss_bytes}']
        cell = dict(arm='a', instance='i1', workers=1, seed=0, rep=0)
        self.assertEqual(bj.argv(m, cell, Path('/job'))[1:], ['--memory-ceiling', str(GIB)])

    # A cgroup that ended an attempt at its cap reads as the memory ceiling, and as a campaign memory stop.
    def test_a_cgroup_cap_is_a_memory_stop(self):
        metadata = dict(exit=-9, stop=None, wall_seconds=1.0, process_wall_ns=10**9,
                        guard=dict(wall_seconds=30, rss_guard_rc=0),
                        cgroup=dict(outcome='memory-cap', stopped_by='watcher', descendants_left=0))
        self.assertEqual(bj.classify(metadata), 'rss-limit')
        outcome = bj.selection_outcome('rss-limit', metadata, {}, 30)
        self.assertEqual(bj.campaign_class(outcome, {})['class'], 'memory-stop')
        metadata['cgroup']['outcome'] = 'within-cap'
        self.assertEqual(bj.classify(metadata), 'failed')


class OffReservationTest(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix='bench-job-off-'))
        self.addCleanup(shutil.rmtree, self.tmp)

    # A read-only command keeps to the CPUs a reservation leaves, siblings included (#2225).
    def test_the_reserved_cpus_are_taken_away(self):
        state = self.tmp / 'state'
        state.write_text('ccds=1\nbench=8-15,72-79\nrest=0-7,16-71,80-127\nat=x\n')
        self.assertEqual(bj.reserved_cpus(state), set(range(8, 16)) | set(range(72, 80)))
        self.assertEqual(bj.off_reservation(set(range(0, 128)), bj.reserved_cpus(state)),
                         set(range(0, 128)) - set(range(8, 16)) - set(range(72, 80)))

    # No reservation, or one that would leave nothing, changes nothing.
    def test_nothing_to_avoid(self):
        self.assertIsNone(bj.reserved_cpus(self.tmp / 'absent'))
        self.assertIsNone(bj.off_reservation({1, 2}, None))
        self.assertIsNone(bj.off_reservation({8, 9}, {8, 9, 10}))
        self.assertIsNone(bj.off_reservation({1, 2}, {8}))

    # Where the OS has no CPU affinity (macOS), there is no reservation to keep off: no traceback (#2540).
    def test_no_affinity_api_is_nothing_to_keep_off(self):
        saved = {name: getattr(os, name) for name in ('sched_getaffinity', 'sched_setaffinity') if hasattr(os, name)}
        for name in saved:
            delattr(os, name)
        self.addCleanup(lambda: [setattr(os, name, f) for name, f in saved.items()])
        self.assertIsNone(bj.keep_off_reservation())


class DrainPassTest(unittest.TestCase):
    def drain(self, queue, arrivals=None, held=None, ends=None):
        """`drain_pass` over a scripted queue. `arrivals[n]` are the jobs submitted once `n` jobs have
        been started, `held[job]` the number of starts before which the job's start conditions fail,
        and `ends[job]` the state each of its runs ends in (`done` once the list is spent). Returns
        the starts in order and the lines logged."""
        arrivals, held, ends = arrivals or {}, held or {}, {k: list(v) for k, v in (ends or {}).items()}
        starts, lines, done = [], [], set()

        def candidates():
            jobs = list(queue) + [j for n, js in sorted(arrivals.items()) if n <= len(starts) for j in js]
            return [(Path(j), 'run') for j in jobs if j not in done]

        def start(directory, verb):
            starts.append(directory.name)
            state = ends.get(directory.name) and ends[directory.name].pop(0) or 'done'
            if state == 'done':
                done.add(directory.name)
            return state

        bj.drain_pass(candidates, lambda d: ['busy'] if len(starts) < held.get(d.name, 0) else [],
                      start, lambda *words: lines.append(' '.join(words)))
        return starts, lines

    # A job held at the top of the pass runs as soon as another job ends, before a job submitted meanwhile (#1623).
    def test_a_held_job_is_retried_before_a_newer_one(self):
        starts, lines = self.drain(['a', 'b'], arrivals={1: ['c']}, held=dict(a=1))
        self.assertEqual(starts, ['b', 'a', 'c'])
        self.assertEqual(lines, ['a held: busy'])

    # A job whose run ended refused is resumed after the next job ends, before a job submitted meanwhile (#1623).
    def test_a_refused_job_is_resumed_before_a_newer_one(self):
        starts, _ = self.drain(['a', 'b'], arrivals={2: ['c']}, ends=dict(a=['refused']))
        self.assertEqual(starts, ['a', 'b', 'a', 'c'])

    # A job still held after every other job has run ends the pass: it is not polled in a loop.
    def test_a_job_that_stays_held_ends_the_pass(self):
        starts, lines = self.drain(['a', 'b'], held=dict(a=9))
        self.assertEqual(starts, ['b'])
        self.assertEqual(lines, ['a held: busy'] * 2)

    # Jobs that are each refused in turn end the pass, so two of them cannot restart each other forever.
    def test_jobs_refused_in_turn_end_the_pass(self):
        starts, _ = self.drain(['a', 'b'], ends=dict(a=['refused'] * 9, b=['refused'] * 9))
        self.assertEqual(starts, ['a', 'b'])

    # A job that fails to start is taken once in a pass, whatever else runs after it.
    def test_a_job_that_fails_to_start_is_taken_once(self):
        starts, _ = self.drain(['a', 'b'], ends=dict(a=['queued'] * 9))
        self.assertEqual(starts, ['a', 'b'])

    # A stop request ends the pass before the next job is taken.
    def test_a_stop_request_ends_the_pass(self):
        stopping = []
        started = []

        def start(directory, verb):
            started.append(directory.name)
            stopping.append(True)
            return 'done'

        bj.drain_pass(lambda: [(Path(j), 'run') for j in 'ab' if j not in started], lambda d: [], start,
                      lambda *words: None, stopping)
        self.assertEqual(started, ['a'])


class CampaignClassTest(unittest.TestCase):
    """#1441's outcome classes, read off a record without a human (#1442 gap 6)."""

    MD = dict(process_wall_ns=2_000_000_000, wall_seconds=2.0, exit=0)

    def read(self, run_status='ok', child=None, contaminated=False, reference=None):
        child = child or {}
        outcome = bj.selection_outcome(run_status, self.MD, child, 30, reference)
        return bj.campaign_class(outcome, child, contaminated)

    def stopped(self, error):
        return self.read(child=dict(status='stopped', error=error))

    def test_every_class_is_reachable(self):
        cases = [
            (('ok', dict(status='complete')), 'completion'),
            (('ok', dict(status='stopped', error='TooManyRows { limit: 10 }')), 'internal-limit-refusal'),
            (('rss-limit', {}), 'memory-stop'),
            (('timeout', {}), 'timeout'),
            (('ok', dict(status='refused', error='Unsupported: no arm for 19 variables')), 'unsupported-capability'),
            (('failed', {}), 'infrastructure-failure'),
        ]
        for (run_status, child), name in cases:
            self.assertEqual(self.read(run_status, child)['class'], name, (run_status, child))
        self.assertEqual(tuple(n for _, n in cases), bj.CAMPAIGN_CLASSES)

    # A refusal names its limit, the limit's value and the charge at the stop where the error has one.
    def test_a_refusal_names_limit_value_and_charge(self):
        for error, limit, value, charge in [
                ('TooManyColumns { limit: 200000 }', 'TooManyColumns', 200000, None),
                ('Budget(TooManyLiveBytes { bytes: 9, limit: 8 })', 'TooManyLiveBytes', 8, 9),
                ('QuotientDimensionExceeded { limit: 4096 }', 'QuotientDimensionExceeded', 4096, None),
                ('Fglm(OperatorStorageExceeded { entries: 12, limit: 10 })', 'OperatorStorageExceeded', 10, 12),
                ('ConversionInfeasible { dimension: 3, needed: 12, limit: 10, budget: "span cells" }',
                 'ConversionInfeasible', 10, 12),
                ('BorderBatchExceeded { reason: "rows", limit: 7 }', 'BorderBatchExceeded', 7, None)]:
            got = self.stopped(error)
            self.assertEqual((got['class'], got['limit'], got['value'], got['charge']),
                             ('internal-limit-refusal', limit, value, charge), error)

    # The engine's resident-size stop is a memory stop with its reading, apart from a share's refusal.
    def test_a_resident_stop_is_a_memory_stop_not_a_refusal(self):
        for error in ('Budget(MemoryCeilingExceeded { resident_bytes: 61, limit: 60, ceiling: 64 })',
                      'Fglm(MemoryCeilingExceeded { stage: Span, resident_bytes: 61, limit: 60, ceiling: 64 })'):
            got = self.stopped(error)
            self.assertEqual((got['class'], got['limit'], got['value'], got['charge']),
                             ('memory-stop', 'MemoryCeilingExceeded', 60, 61), error)
        share = self.stopped('Budget(TooManyLiveBytes { bytes: 9, limit: 8 })')
        self.assertEqual(share['class'], 'internal-limit-refusal')

    def test_other_typed_stops(self):
        for error, name in [('DeadlineExceeded { stage: Span }', 'timeout'),
                            ('Grobner(TimeBudgetExceeded { degree: 5, elapsed_millis: 9, budget_millis: 8 })', 'timeout'),
                            ('PositiveDimensional', 'unsupported-capability'),
                            ('InvalidOptions { reason: "x" }', 'infrastructure-failure'),
                            ('something new', 'infrastructure-failure')]:
            self.assertEqual(self.stopped(error)['class'], name, error)

    # Contamination spoils a time; it does not change which deterministic limit a run met.
    def test_contamination(self):
        self.assertEqual(self.read(contaminated=True)['class'], 'infrastructure-failure')
        self.assertEqual(self.read('timeout', contaminated=True)['class'], 'infrastructure-failure')
        refused = dict(status='stopped', error='TooManyRows { limit: 10 }')
        self.assertEqual(self.read(child=refused, contaminated=True)['class'], 'internal-limit-refusal')

    # The report carries a class per record and the totals, from a journal state alone.
    def test_the_report_carries_the_class(self):
        def attempt(i, status, child, contaminated=False):
            md = dict(self.MD, attempt_id=f'j:{i}:0', contamination=dict(verdict=dict(contaminated=contaminated)))
            return dict(status=status, metadata=md, stdout=json.dumps(child).encode(),
                        cell=dict(arm='a', instance='i', workers=1, rep=i, seed=0))
        state = dict(journal_sha256='0', stop=None, attempts=[
            attempt(0, 'ok', dict(status='complete')),
            attempt(1, 'ok', dict(status='complete'), contaminated=True),
            attempt(2, 'ok', dict(status='stopped', error='TooManyLiveBytes { bytes: 9, limit: 8 }'))],
            header=dict(bench_job=dict(job_id='j', mode='dev', manifest_sha256='0',
                                       context=dict(issue=1442, agent='x'))))
        build = dict(profile='release', flags='', recipe='git archive 0')
        m = dict(arms=[dict(name='a', commit='0' * 40, sha256='0' * 64, build=build)], instances=[dict(name='i')],
                 run=dict(cpus='8', limits=dict(wall_seconds=30)))
        doc = bj.summarize(state, m)
        self.assertEqual([s['campaign']['class'] for s in doc['selection']],
                         ['completion', 'infrastructure-failure', 'internal-limit-refusal'])
        self.assertEqual(doc['selection'][2]['campaign']['charge'], 9)
        self.assertEqual(doc['counts']['campaign'],
                         {'completion': 1, 'infrastructure-failure': 1, 'internal-limit-refusal': 1})
        self.assertIn('completion 1, infrastructure-failure 1, internal-limit-refusal 1.', bj.render(doc))

    # A wrong answer is none of the six classes, and must not be filed as one.
    def test_a_wrong_answer_is_not_folded_into_a_class(self):
        wrong = self.read(child=dict(status='complete', basis_sha256='a'), reference='b', contaminated=True)
        self.assertEqual(wrong['class'], 'incorrect-output')
        self.assertNotIn(wrong['class'], bj.CAMPAIGN_CLASSES)


class SelectionOutcomeTest(unittest.TestCase):
    """The selection-grade status of one attempt (#1008; plan §8.4)."""

    MD = dict(process_wall_ns=2_000_000_000, wall_seconds=2.0)

    def outcome(self, run_status='ok', child=None, cap=30, reference=None, md=None):
        return bj.selection_outcome(run_status, md or self.MD, child or {}, cap, reference)

    # Every harness status and every child report shape maps to exactly one of the nine statuses.
    def test_every_status_is_reachable(self):
        cases = [
            (('ok', dict(selection_outcome='complete', verified=True)), 'completed-verified'),
            (('ok', dict(selection_outcome='complete')), 'completed-unverified'),
            (('ok', {}), 'completed-unverified'),
            (('timeout', {}), 'timeout'),
            (('ok', dict(selection_outcome='time-stop')), 'timeout'),
            (('ok', dict(selection_outcome='memory-refusal')), 'memory-refusal'),
            (('rss-limit', {}), 'rss-limit'),
            (('ok', dict(selection_outcome='unsupported')), 'unsupported'),
            (('failed', {}), 'process-failure'),
            (('ok', dict(selection_outcome='incorrect-output')), 'incorrect-output'),
            (('ok', dict(selection_outcome='output-unfinished')), 'output-unfinished'),
            (('cancelled', {}), 'not-run'),
        ]
        for (run_status, child), status in cases:
            self.assertEqual(self.outcome(run_status, child)['status'], status, (run_status, child))
        self.assertEqual({s for _, s in cases}, set(bj.SELECTION_STATUSES))

    # #2163: a returned solve whose output was cut is neither a completion time nor a censored
    # timeout, and its campaign class is kept apart from a time stop.
    def test_an_unfinished_output_is_not_a_time_stop(self):
        child = dict(selection_outcome='output-unfinished', reason='output_grace_seconds=450')
        out = self.outcome('ok', child)
        self.assertEqual((out['status'], out['completion_ms'], out['censored_at_ms']), ('output-unfinished', None, None))
        self.assertEqual(out['reason'], 'output_grace_seconds=450')
        read = bj.campaign_class(out, child)
        self.assertEqual(read['class'], 'output-unfinished')
        self.assertNotIn(read['class'], bj.CAMPAIGN_CLASSES)

    # A censored attempt carries its cap and never a finite completion time, in-solver stops included.
    def test_a_timeout_has_no_completion_time(self):
        for run_status, child in (('timeout', {}), ('ok', dict(selection_outcome='time-stop'))):
            o = self.outcome(run_status, child, cap=30)
            self.assertIsNone(o['completion_ms'])
            self.assertEqual(o['censored_at_ms'], 30_000.0)
        self.assertEqual(self.outcome()['completion_ms'], 2000.0)
        for status in ('memory-refusal', 'unsupported', 'incorrect-output'):
            self.assertIsNone(self.outcome('ok', dict(selection_outcome=status))['completion_ms'], status)

    # m33_qualify's `status`/`error`, RunStatus tags and the grobx driver's `stopped`/`certified` classify unaided.
    def test_legacy_child_reports_classify(self):
        legacy = [
            (dict(status='complete'), 'completed-unverified'),
            (dict(status='refused', error='Unsupported { reason: "graded orders only" }'), 'unsupported'),
            (dict(status='stopped', error='Budget(TooManyRows { limit: 10 })'), 'memory-refusal'),
            (dict(status='stopped', error='TooManyBasisElements { elements: 9, limit: 8 }'), 'memory-refusal'),
            (dict(status='stopped', error='TimeBudgetExceeded { progress: .. }'), 'timeout'),
            (dict(status='stopped', error='CertificationFailed { reason: "x" }'), 'incorrect-output'),
            (dict(status='stopped', error='InvalidOptions { reason: "x" }'), 'process-failure'),
            (dict(status='stopped', error='something new'), 'process-failure'),
            (dict(status='verified'), 'completed-verified'),
            (dict(status='unsupported'), 'unsupported'),
            (dict(status='failed', error='x'), 'process-failure'),
            (dict(status='stopped-by-limit', error='the computation did not finish within 30000 ms, and had '
                  'reached degree 4 after 30001 ms'), 'timeout'),
            (dict(status='stopped-by-limit', detail='the computation did not finish within 8 batches'),
             'memory-refusal'),
            (dict(status='ok'), 'completed-unverified'),
            # r1cs_import's and whole_route's own `outcome` key is theirs, not this schema's.
            (dict(outcome='refused'), 'completed-unverified'),
            (dict(stopped='deadline'), 'timeout'),
            (dict(stopped='memory'), 'memory-refusal'),
            (dict(stopped='cancel'), 'not-run'),
            (dict(certified=True, basis='[x]:\n'), 'completed-verified'),
            (dict(certified=False, flaw='not reduced'), 'incorrect-output'),
            (dict(certified=None, basis='[x]:\n'), 'completed-unverified'),
        ]
        for child, status in legacy:
            self.assertEqual(self.outcome('ok', child)['status'], status, child)

    # An independent reference upgrades a completion to verified on a match and makes a mismatch incorrect.
    def test_reference_digest_verifies_or_convicts(self):
        match = self.outcome('ok', dict(basis_sha256='d1'), reference='d1')
        self.assertEqual((match['status'], match['verified_by']), ('completed-verified', 'reference'))
        both = self.outcome('ok', dict(basis_sha256='d1', verified=True), reference='d1')
        self.assertEqual(both['verified_by'], 'runtime+reference')
        wrong = self.outcome('ok', dict(basis_sha256='d2', verified=True), reference='d1')
        self.assertEqual((wrong['status'], wrong['completion_ms']), ('incorrect-output', None))
        # No digest to compare is not a conviction: the completion stays unverified by reference.
        self.assertEqual(self.outcome('ok', {}, reference='d1')['status'], 'completed-unverified')

    # Charged costs come from the child; the independent audit is recorded apart and never charged.
    def test_costs_are_split_into_charged_and_audit(self):
        child = dict(selection_outcome='complete', costs_ns=dict(feature=1_000_000, verification=3_000_000, audit=5_000_000))
        o = self.outcome('ok', child)
        self.assertEqual(o['charged_ms'], dict(feature=1.0, verification=3.0))
        self.assertEqual(o['audit_ms'], dict(audit=5.0))
        with self.assertRaises(bj.JobError):
            self.outcome('ok', dict(selection_outcome='complete', costs_ns=dict(made_up=1)))

    # The record is plain JSON, versioned, and survives a round trip unchanged.
    def test_record_round_trips(self):
        o = self.outcome('ok', dict(selection_outcome='complete', acceptance='probabilistic', costs_ns=dict(probe=7)))
        self.assertEqual(o['schema'], bj.SELECTION_SCHEMA)
        self.assertEqual(json.loads(json.dumps(o)), o)
        self.assertEqual(o['acceptance'], 'probabilistic')
        with self.assertRaises(bj.JobError):
            self.outcome('ok', dict(selection_outcome='complete', acceptance='usually'))

    # An unknown `selection_outcome` is a harness bug, refused rather than folded into a status.
    def test_unknown_outcome_is_refused(self):
        with self.assertRaises(bj.JobError):
            self.outcome('ok', dict(selection_outcome='mostly-done'))


if __name__ == '__main__':
    unittest.main()
