#!/usr/bin/env python3
"""Run #2259's cells: each (field, row, arm, workers) as one process of `rows.rs`, bounded.

    run.py plan                                  the cells, one per line
    run.py run --driver B --msolve M --work DIR --out raw.jsonl [--only SUBSTRING]
    run.py --self-test

One attempt is one driver process. The runner watches that process and its direct children (the
msolve the adapter starts) by pid, and kills both when their resident memory passes `--rss-gib`
or the wall passes `--wall-s` plus a grace. The driver's own line is merged into the record, with
the outer wall, `wait4`'s peak RSS for the driver, the one-minute load at the start and the end,
and how the attempt ended: `completed`, `refused`, `wall`, `memory` or `error`.

Order: a first pass runs every arm of a (field, row, workers) cell once. Arms whose first attempt
took under a minute get two more passes, each starting one arm later than the last. A Zeebra arm
that completed is read once more with `--stages`, which is not a timing. A Zeebra arm refused by
a budget is tried once more with `--live-gib`. An arm that did not finish at one size is not
started at a larger one and is recorded as `skipped`.
"""
import argparse
import json
import os
import platform
import subprocess
import sys
import tempfile
import time

ZEEBRA = ('adaptive', 'f4', 'sig')
SIZES = (10, 11, 12, 13)
WORKERS = (1, 8)
BOOLEAN_ROWS = ('bool-n20-m20-s1', 'bool-n22-m22-s1')
SHORT_S = 60.0


def cells():
    """Every (field, row, arms) in the order they run, smallest first within a ladder."""
    out = []
    for n in SIZES:
        out.append(('gf2', f'mq-n{n}-m{n}-s1', ZEEBRA + ('msolve', 'msolve-f4')))
    for n in SIZES:
        out.append(('gf256', f'mq-n{n}-m{n}-s1', ZEEBRA + ('msolve', 'msolve-f4')))
    out.append(('gf2in256', 'mq-n12-m12-s1', ('adaptive', 'msolve')))
    for row in BOOLEAN_ROWS:
        out.append(('gf2', row, ZEEBRA + ('msolve', 'msolve-boolean')))
    return out


def ladder(field, row, arm, workers):
    """The key under which a failure stops larger sizes: the row's family, not its size."""
    return (field, row.split('-')[0], arm, workers)


def rotated(arms, turn):
    turn %= len(arms)
    return list(arms[turn:]) + list(arms[:turn])


def classify(line, killed):
    """How an attempt ended, from the runner's kill reason and the driver's line."""
    if killed:
        return killed
    if line is None:
        return 'error'
    status = line.get('status')
    if status == 'completed':
        return 'completed'
    error = str(line.get('error', ''))
    if status == 'stopped-by-limit' or 'Time' in error or 'Wall' in error or 'Deadline' in error:
        return 'wall'
    if status == 'refused':
        return 'refused'
    return 'error'


def children(pid):
    """(pid, rss_bytes) of `pid` and of its direct children, by parent pid."""
    listing = subprocess.run(['ps', '-axo', 'pid=,ppid=,rss='], capture_output=True, text=True)
    found = []
    for row in listing.stdout.splitlines():
        parts = row.split()
        if len(parts) == 3 and (parts[0] == str(pid) or parts[1] == str(pid)):
            found.append((int(parts[0]), int(parts[2]) * 1024))
    return found


def attempt(argv, wall_s, rss_bytes, grace_s=90.0):
    """Run one driver process to its end or to a limit. Returns the record's outer half."""
    load_start = os.getloadavg()[0]
    started = time.time()
    clock = time.monotonic()
    with tempfile.TemporaryFile('w+') as stdout_file, tempfile.TemporaryFile('w+') as stderr_file:
        process = subprocess.Popen(argv, stdout=stdout_file, stderr=stderr_file)
        killed = None
        peak_tree = 0
        while True:
            # `wait4` and not `poll`, so the driver's own resource usage is read at the reap.
            reaped, status, usage = os.wait4(process.pid, os.WNOHANG)
            if reaped:
                break
            time.sleep(0.25)
            tree = children(process.pid)
            peak_tree = max(peak_tree, sum(rss for _, rss in tree))
            over_wall = time.monotonic() - clock > wall_s + grace_s
            if over_wall or peak_tree > rss_bytes:
                killed = 'wall' if over_wall else 'memory'
                # The child first, so it is never left behind its parent.
                for pid, _ in tree:
                    if pid != process.pid:
                        try:
                            os.kill(pid, 9)
                        except ProcessLookupError:
                            pass
                os.kill(process.pid, 9)
                _, status, usage = os.wait4(process.pid, 0)
                break
        process.returncode = status
        outer = time.monotonic() - clock
        stdout_file.seek(0)
        stderr_file.seek(0)
        stdout = stdout_file.read()
        stderr = stderr_file.read()
    line = None
    for text in stdout.splitlines():
        if text.startswith('{'):
            line = json.loads(text)
    # `ru_maxrss` is bytes on macOS and kilobytes on Linux.
    unit = 1 if sys.platform == 'darwin' else 1024
    return {
        'outcome': classify(line, killed),
        'outer_wall_s': round(outer, 3),
        'exit_status': status,
        'driver_maxrss_bytes': usage.ru_maxrss * unit,
        'sampled_tree_rss_bytes': peak_tree,
        'load1_start': round(load_start, 2),
        'load1_end': round(os.getloadavg()[0], 2),
        'started_unix': round(started),
        'stderr_tail': stderr[-400:] if line is None or killed else '',
        'line': line,
    }


def placed(path):
    """`path` with the home directory written as `$HOME`: a record names no user."""
    home = os.path.expanduser('~')
    return '$HOME' + path[len(home):] if path == home or path.startswith(home + os.sep) else path


def session(args):
    def text(argv):
        try:
            return subprocess.run(argv, capture_output=True, text=True).stdout.strip()
        except OSError:
            return ''
    return {
        'kind': 'session',
        'commit': text(['git', 'rev-parse', 'HEAD']),
        'dirty': bool(text(['git', 'status', '--porcelain', '--untracked-files=no'])),
        'machine': platform.machine(),
        'system': f'{platform.system()} {platform.release()}',
        'cpu': text(['sysctl', '-n', 'machdep.cpu.brand_string']),
        'logical_cpus': os.cpu_count(),
        'memory_bytes': int(text(['sysctl', '-n', 'hw.memsize']) or 0),
        'rustc': text(['rustc', '--version']),
        'msolve': placed(os.path.realpath(args.msolve)),
        'msolve_version': text([args.msolve, '-V']),
        'wall_s': args.wall_s,
        'rss_gib': args.rss_gib,
        'pinned': False,
        'figures': 'development',
    }


def run(args):
    os.makedirs(args.work, exist_ok=True)
    out = open(args.out, 'a', encoding='utf-8')

    def write(record):
        out.write(json.dumps(record, sort_keys=True) + '\n')
        out.flush()

    write(session(args))
    stopped = {}
    for field, row, arms in cells():
        if args.only and args.only not in f'{field}:{row}':
            continue
        for workers in WORKERS:
            def one(arm, repetition, stages=False, live_gib=None):
                key = ladder(field, row, arm, workers)
                base = {'kind': 'attempt', 'field': field, 'row': row, 'arm': arm,
                        'workers': workers, 'repetition': repetition, 'stages': stages,
                        'live_gib': live_gib}
                if key in stopped and stopped[key] != row:
                    write({**base, 'outcome': 'skipped',
                           'reason': f'{stopped[key]} did not finish on this arm'})
                    return None
                argv = [args.driver, '--field', field, '--row', row, '--engine', arm,
                        '--workers', str(workers), '--wall-s', str(args.wall_s),
                        '--msolve', args.msolve, '--work-dir', args.work]
                if stages:
                    argv.append('--stages')
                if live_gib:
                    argv += ['--live-gib', str(live_gib)]
                record = {**base, **attempt(argv, args.wall_s, args.rss_gib << 30)}
                write(record)
                print(f"{field} {row} {arm} w{workers} r{repetition}"
                      f"{' stages' if stages else ''}: {record['outcome']} "
                      f"{record['outer_wall_s']} s", file=sys.stderr, flush=True)
                # The adapter's scratch files are large at thirteen variables.
                for name in os.listdir(args.work):
                    os.remove(os.path.join(args.work, name))
                return record

            first = {}
            lifted = {}
            for arm in arms:
                record = one(arm, 0)
                if record and record['outcome'] == 'refused' and arm in ZEEBRA:
                    lifted[arm] = args.live_gib
                    record = one(arm, 0, live_gib=args.live_gib)
                first[arm] = record
                if record and record['outcome'] != 'completed':
                    stopped.setdefault(ladder(field, row, arm, workers), row)
            short = [arm for arm in arms
                     if first[arm] and first[arm]['outcome'] == 'completed'
                     and first[arm]['outer_wall_s'] < SHORT_S]
            for repetition in (1, 2):
                for arm in rotated(short, repetition):
                    one(arm, repetition, live_gib=lifted.get(arm))
            for arm in arms:
                if arm in ZEEBRA and first[arm] and first[arm]['outcome'] == 'completed':
                    one(arm, 0, stages=True, live_gib=lifted.get(arm))
    out.close()


def self_test():
    assert rotated(('a', 'b', 'c'), 1) == ['b', 'c', 'a']
    assert rotated(('a', 'b', 'c'), 3) == ['a', 'b', 'c']
    assert classify({'status': 'completed'}, None) == 'completed'
    assert classify({'status': 'completed'}, 'memory') == 'memory'
    assert classify({'status': 'refused', 'error': 'TimeLimitExceeded { .. }'}, None) == 'wall'
    assert classify({'status': 'refused', 'error': 'TooManyLiveBytes'}, None) == 'refused'
    assert classify({'status': 'stopped-by-limit'}, None) == 'wall'
    assert classify(None, None) == 'error'
    assert ladder('gf2', 'mq-n12-m12-s1', 'sig', 8) == ladder('gf2', 'mq-n13-m13-s1', 'sig', 8)
    assert ladder('gf2', 'mq-n12-m12-s1', 'sig', 8) != ladder('gf2', BOOLEAN_ROWS[0], 'sig', 8)
    assert placed(os.path.expanduser('~/opt/bin/msolve')) == '$HOME/opt/bin/msolve'
    assert placed('/opt/homebrew/bin/msolve') == '/opt/homebrew/bin/msolve'
    plan = cells()
    assert len(plan) == 11 and plan[0][1] == 'mq-n10-m10-s1'
    assert all('msolve' in arms for _, _, arms in plan)
    record = attempt([sys.executable, '-c', 'print(\'{"status": "completed"}\')'], 5, 1 << 40)
    assert record['outcome'] == 'completed' and record['line'] == {'status': 'completed'}
    record = attempt([sys.executable, '-c', 'import time; time.sleep(30)'], 0, 1 << 40, grace_s=0.5)
    assert record['outcome'] == 'wall' and record['outer_wall_s'] < 10
    print('run.py: self-test passed')


def main():
    if sys.argv[1:] == ['--self-test']:
        self_test()
        return 0
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest='command', required=True)
    commands.add_parser('plan')
    runner = commands.add_parser('run')
    runner.add_argument('--driver', required=True)
    runner.add_argument('--msolve', required=True)
    runner.add_argument('--work', required=True)
    runner.add_argument('--out', required=True)
    runner.add_argument('--only')
    runner.add_argument('--wall-s', type=int, default=1200)
    runner.add_argument('--rss-gib', type=int, default=24)
    runner.add_argument('--live-gib', type=int, default=20)
    args = parser.parse_args()
    if args.command == 'plan':
        for field, row, arms in cells():
            for workers in WORKERS:
                print(field, row, f'w{workers}', ','.join(arms))
        return 0
    run(args)
    return 0


if __name__ == '__main__':
    sys.exit(main())
