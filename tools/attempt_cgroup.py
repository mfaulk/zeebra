#!/usr/bin/env python3
"""One cgroup per attempt, with a memory cap over the solver, every child and the verifier (#1729).

    tools/attempt_cgroup.py probe                        rc 0 usable, 1 memory not delegated, 2 could not tell
    tools/attempt_cgroup.py run --memory-max BYTES [--unit NAME] [--slice SLICE] -- <command> [args...]

An attempt runs in a transient systemd scope of the user manager, so every process it starts, a
double-forked one included, is charged to one `memory.current`. `RSS` guards (tools/rss-guard.sh)
watch one process; two children that each fit can exceed the ceiling together, and only the cgroup
sees that.

The cap is enforced without a kernel OOM kill. `MemoryHigh` is the cap: above it the kernel
throttles the cgroup's allocations, and `Watch` reads `memory.current` and ends the whole cgroup
through `cgroup.kill` once it is at the cap on two consecutive polls. `MemoryMax`, 1/16 above
the cap, is the backstop if the watcher dies. A kernel kill is avoided on purpose: a desktop session
reports any memcg OOM kill in the user manager as "memory nearly full" although the machine has
memory to spare. The scope is placed in a slice of its own, never `app.slice`.

`settle` runs after the attempt's leader has exited: it kills whatever the leader left behind,
waits for the cgroup to empty, and returns the record (`outcome` is `within-cap` or `memory-cap`).
`run` exits with the command's status and prints that record on stderr as one JSON line.

Test seams: ZEEBRA_ATTEMPT_CGROUP_ROOT relocates /sys/fs/cgroup; `Systemd` is replaced by a fake.
"""
import argparse
import json
import os
import subprocess
import sys
import threading
import time
from pathlib import Path

SLICE = 'zbattempt.slice'
BENCH_SLICE = 'zbbench.slice'
POLL_SECONDS = 0.1
SETTLE_SECONDS = 10.0


def cgroup_root():
    return Path(os.environ.get('ZEEBRA_ATTEMPT_CGROUP_ROOT', '/sys/fs/cgroup'))


def backstop(cap):
    return cap + max(cap // 16, 64 << 20)


def own_slice(cgroup_text=None):
    """The slice an attempt's scope goes in: the bench slice when the runner is inside a
    reservation's, else the dedicated one. Never the caller's own, which may be `app.slice`."""
    if cgroup_text is None:
        try:
            cgroup_text = Path('/proc/self/cgroup').read_text()
        except OSError:
            cgroup_text = ''
    return BENCH_SLICE if f'/{BENCH_SLICE}/' in cgroup_text else SLICE


def prefix(unit, cap, slice_=None):
    """The argv that puts a command in the capped scope. `systemd-run --scope` execs the command in
    its own process, so the caller's child is still the command's first process."""
    return ['systemd-run', '--user', '--scope', '--quiet', '--unit', unit, '--slice', slice_ or own_slice(),
            '-p', f'MemoryHigh={cap}', '-p', f'MemoryMax={backstop(cap)}', '-p', 'MemorySwapMax=0',
            '-p', 'OOMPolicy=kill', '--']


class Systemd:
    """The two questions asked of the user manager."""

    def show(self, unit):
        r = subprocess.run(['systemctl', '--user', 'show', f'{unit}.scope', '-p', 'ActiveState', '-p', 'Result',
                            '-p', 'ControlGroup'], capture_output=True, text=True)
        return dict(line.split('=', 1) for line in r.stdout.splitlines() if '=' in line)

    def reset(self, unit):
        subprocess.run(['systemctl', '--user', 'reset-failed', f'{unit}.scope'], capture_output=True)


def _read(path):
    try:
        return path.read_text()
    except OSError:
        return None


def _int(path):
    text = _read(path)
    try:
        return int(text.strip()) if text else None
    except ValueError:
        return None


def procs(directory):
    text = _read(directory / 'cgroup.procs') if directory else None
    return [int(p) for p in text.split()] if text else []


def oom_kills(directory):
    for line in (_read(directory / 'memory.events') or '').splitlines() if directory else []:
        key, _, value = line.partition(' ')
        if key == 'oom_kill':
            return int(value)
    return 0


def kill(directory):
    """SIGKILL every process of the cgroup at once; no process can fork its way out of that."""
    try:
        (directory / 'cgroup.kill').write_text('1')
        return True
    except OSError:
        return False


def breach(samples, cap):
    """Whether the last two reads of `memory.current` are both at the cap. One read can be page
    cache the kernel is about to reclaim under `MemoryHigh`; anonymous memory with no swap stays."""
    return len(samples) >= 2 and all(s is not None and s >= cap for s in samples[-2:])


class Watch(threading.Thread):
    """Ends the cgroup once it is at its cap, and keeps what it saw for the record."""

    def __init__(self, unit, cap, systemd=None, poll=POLL_SECONDS):
        super().__init__(daemon=True)
        self.unit, self.cap, self.systemd, self.poll = unit, cap, systemd or Systemd(), poll
        self.done = threading.Event()
        self.directory, self.peak, self.breached, self.kernel_kills, self.samples = None, None, None, 0, []

    def locate(self):
        path = self.systemd.show(self.unit).get('ControlGroup')
        if path:
            self.directory = cgroup_root() / path.lstrip('/')
        return self.directory

    def poll_once(self):
        if self.directory is None and self.locate() is None:
            return
        current = _int(self.directory / 'memory.current')
        for seen in (current, _int(self.directory / 'memory.peak')):
            if seen is not None:
                self.peak = max(self.peak or 0, seen)
        self.kernel_kills = max(self.kernel_kills, oom_kills(self.directory))
        self.samples = (self.samples + [current])[-2:]
        if self.breached is None and breach(self.samples, self.cap) and kill(self.directory):
            self.breached = dict(memory_current_bytes=current)

    def run(self):
        while not self.done.wait(self.poll):
            self.poll_once()

    def stop(self):
        self.done.set()
        if self.is_alive():
            self.join()


def settle(unit, cap, watch=None, systemd=None, timeout=SETTLE_SECONDS, poll=POLL_SECONDS, slice_=None):
    """The attempt's cgroup record, once its leader has exited. Whatever is still in the cgroup then
    is a descendant the leader did not reap: it is killed and counted, and `descendants_left` is
    what survived that, which is 0 unless the kernel refused the kill."""
    systemd = systemd or Systemd()
    if watch is not None:
        watch.stop()
    directory = watch.directory if watch is not None else None
    killed, result, deadline = 0, '', time.monotonic() + timeout
    kernel_kills = watch.kernel_kills if watch is not None else 0
    breached = watch.breached if watch is not None else None
    while True:
        state = systemd.show(unit)
        result = state.get('Result', '') or result
        if state.get('ControlGroup'):
            directory = cgroup_root() / state['ControlGroup'].lstrip('/')
        left = procs(directory)
        kernel_kills = max(kernel_kills, oom_kills(directory))
        if not left and state.get('ActiveState') != 'active':
            break
        if left and not killed and breached is None:
            killed = len(left) if kill(directory) else 0
        if time.monotonic() >= deadline:
            break
        time.sleep(poll)
    systemd.reset(unit)
    capped = breached is not None or result == 'oom-kill' or kernel_kills > 0
    return dict(unit=unit, slice=slice_, memory_cap_bytes=cap, memory_backstop_bytes=backstop(cap),
                outcome='memory-cap' if capped else 'within-cap',
                stopped_by=('watcher' if breached is not None else 'kernel') if capped else None,
                memory_at_stop_bytes=breached['memory_current_bytes'] if breached else None,
                memory_peak_bytes=watch.peak if watch is not None else None,
                descendants_killed=killed, descendants_left=len(left))


def probe(controllers=None):
    """0 when a capped scope can be made, 1 when the memory controller is not delegated to the user
    manager, 2 when that could not be read. `tools/bench-reserve.sh setup` prints the delegation."""
    if controllers is None:
        uid = os.getuid()
        controllers = cgroup_root() / f'user.slice/user-{uid}.slice/user@{uid}.service/cgroup.controllers'
    text = _read(Path(controllers))
    if text is None:
        return 2
    return 0 if 'memory' in text.split() else 1


def run(command, cap, unit=None, slice_=None):
    unit = unit or f'zb-attempt-{os.getpid()}-{time.monotonic_ns()}'
    slice_ = slice_ or own_slice()
    child = subprocess.Popen(prefix(unit, cap, slice_) + list(command))
    watch = Watch(unit, cap)
    watch.start()
    rc = child.wait()
    record = settle(unit, cap, watch, slice_=slice_)
    print(json.dumps(dict(record, exit=rc), sort_keys=True), file=sys.stderr)
    return rc if rc >= 0 else 128 - rc


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    sub.add_parser('probe')
    r = sub.add_parser('run')
    r.add_argument('--memory-max', type=int, required=True)
    r.add_argument('--unit')
    r.add_argument('--slice')
    r.add_argument('argv', nargs=argparse.REMAINDER)
    a = p.parse_args(argv)
    if a.command == 'probe':
        rc = probe()
        print({0: 'usable', 1: 'the memory controller is not delegated to the user manager',
               2: 'could not read the user manager\'s cgroup.controllers'}[rc], file=sys.stderr if rc else sys.stdout)
        return rc
    command = a.argv[1:] if a.argv[:1] == ['--'] else a.argv
    if not command or a.memory_max <= 0:
        p.error('run needs a positive --memory-max and a command')
    return run(command, a.memory_max, a.unit, a.slice)


if __name__ == '__main__':
    sys.exit(main())
