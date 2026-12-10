#!/usr/bin/env python3
"""Whole-CCD worker placement: plan it, and refuse a launch that is not on it (#1729).

    tools/bench_placement.py plan --workers 1,8,16,32,64 [--smt-workers 128]
    tools/bench_placement.py check --workers 64 --cpus 0-63 [--smt]

`plan` prints the `run` keys of a `bench-job` manifest: `cpus` ordered so that the first `w` are `w`
physical cores packed onto whole CCDs with their SMT siblings idle, the mask of every worker
count, and `session: whole-box` when a count needs every CCD. A count in `--smt-workers` takes
both threads of each core. `check` exits 0 for a valid placement, 1 for a finding and 2 when the
topology could not be read; its launch affinity is this process's own, so
`taskset -c 8-23 tools/bench_placement.py check --workers 64 --cpus 0-63` is the 64-worker launch
confined to two CCDs.

Test seams: ZEEBRA_BENCH_RESERVE_SYS relocates /sys/devices/system/cpu (as in bench-reserve.sh)
and ZEEBRA_BENCH_PLACEMENT_ALLOWED states the launch's affinity as a CPU list.
"""
import argparse
import json
import os
import re
import sys
from pathlib import Path

# M42 plan §5 (#1803): no scored read is whole-box. Thirty-two workers take four of the bench host's
# eight CCDs and leave four to other agents; a manifest asking for more states why
# (`run.workers_reason`, checked by `bench-job submit`).
WORKER_CAP = 32


class TopologyError(Exception):
    pass


def expand(cpus):
    out = []
    for part in str(cpus).strip().split(','):
        m = re.fullmatch(r'\s*(\d+)(?:-(\d+))?\s*', part)
        if not m or (m[2] and int(m[2]) < int(m[1])):
            raise ValueError(f'malformed cpu list {cpus!r}')
        out += range(int(m[1]), int(m[2] or m[1]) + 1)
    return out


def compress(ids):
    runs = []
    for c in sorted(set(ids)):
        if runs and c == runs[-1][1] + 1:
            runs[-1][1] = c
        else:
            runs.append([c, c])
    return ','.join(str(a) if a == b else f'{a}-{b}' for a, b in runs)


def sys_root():
    return Path(os.environ.get('ZEEBRA_BENCH_RESERVE_SYS', '/sys/devices/system/cpu'))


def topology(root=None):
    """{cpu: (ccd, core)} for every online CPU: the L3 it shares and the lowest thread of its core."""
    root = Path(root) if root else sys_root()
    try:
        out = {}
        for c in expand((root / 'online').read_text()):
            ccd = int((root / f'cpu{c}/cache/index3/id').read_text())
            siblings = expand((root / f'cpu{c}/topology/thread_siblings_list').read_text())
            out[c] = (ccd, min(siblings))
        return out
    except (OSError, ValueError) as e:
        raise TopologyError(f'cannot read the CPU topology under {root}: {e}') from None


def launch_affinity():
    stated = os.environ.get('ZEEBRA_BENCH_PLACEMENT_ALLOWED')
    return set(expand(stated)) if stated else set(os.sched_getaffinity(0))


def _ccd_cores(topo):
    cores = {}
    for ccd, core in topo.values():
        cores.setdefault(ccd, set()).add(core)
    return cores


def placement_problem(cpus, workers, topo, allowed=None, smt=False):
    """Why `cpus` is not `workers` workers on whole CCDs, or None. Without `smt` every worker has a
    core to itself and its sibling thread is left idle; with it the workers fill both threads of
    each core. `allowed` is the launch's affinity: a CPU outside it is one `taskset` would drop
    silently, leaving the workers on fewer CPUs than they were counted for."""
    cpus = list(cpus)
    if len(cpus) != workers or len(set(cpus)) != len(cpus):
        return f'{workers} workers need {workers} distinct CPUs, not {compress(cpus) or "none"}'
    unknown = [c for c in cpus if c not in topo]
    if unknown:
        return f'CPUs {compress(unknown)} are not online'
    if allowed is not None and not set(cpus) <= set(allowed):
        return (f'{workers} workers on {compress(cpus)}: CPUs {compress(set(cpus) - set(allowed))} are outside '
                f'the launch affinity {compress(allowed)} ({len(set(allowed))} CPUs)')
    cores = {}
    for c in cpus:
        cores.setdefault(topo[c][1], []).append(c)
    if smt:
        threads = {}
        for c, (_, core) in topo.items():
            threads.setdefault(core, set()).add(c)
        partial = [core for core, used in cores.items() if set(used) != threads[core]]
        if partial:
            return f'an SMT arm takes every thread of its cores; core(s) {compress(partial)} are split'
    else:
        shared = sorted(c for used in cores.values() if len(used) > 1 for c in used)
        if shared:
            return f'CPUs {compress(shared)} share a core: SMT siblings must stay idle'
    per_ccd = _ccd_cores(topo)
    used = {}
    for core in cores:
        used.setdefault(topo[core][0], set()).add(core)
    size = max(len(v) for v in per_ccd.values())
    need = -(-len(cores) // size)
    if len(used) != need:
        return (f'{len(cores)} cores spread over {len(used)} CCDs ({compress(used)}); '
                f'whole-CCD placement packs them onto {need}')
    partial = sorted(ccd for ccd, held in used.items() if held != per_ccd[ccd])
    if len(partial) > (1 if len(cores) % size else 0):
        return f'CCDs {compress(partial)} are only partly used'
    return None


def describe(cpus, topo, smt=False):
    """The mask an attempt ran on, for its record."""
    return dict(mask=compress(cpus), cpus=len(set(cpus)), ccds=sorted({topo[c][0] for c in cpus if c in topo}),
                smt='paired' if smt else 'idle')


def plan(workers, smt_workers, topo):
    """`run` keys for a manifest whose attempts take the first `w` CPUs of `run.cpus`: one thread of
    each core in CCD order, then the sibling threads in the same order."""
    order = sorted({core for _, core in topo.values()}, key=lambda core: (topo[core][0], core))
    siblings = [c for core in order for c in sorted(topo) if topo[c][1] == core and c != core]
    cpus = order + siblings
    counts = sorted(set(workers) | set(smt_workers))
    if max(counts) > len(cpus):
        raise ValueError(f'{max(counts)} workers do not fit on {len(cpus)} CPUs')
    masks = {}
    for w in counts:
        smt = w in smt_workers
        problem = placement_problem(cpus[:w], w, topo, smt=smt)
        if problem:
            raise ValueError(f'{w} workers: {problem}')
        masks[str(w)] = describe(cpus[:w], topo, smt)
    whole = any(len(m['ccds']) == len(_ccd_cores(topo)) for m in masks.values())
    listed = ','.join(map(str, cpus)) if cpus != sorted(cpus) else compress(cpus)
    out = dict(cpus=listed, workers=counts, placement='whole-ccd', masks=masks)
    if smt_workers:
        out['smt_workers'] = sorted(smt_workers)
    if whole:
        out['session'] = 'whole-box'
    return out


def _counts(text):
    return [int(w) for w in text.split(',') if w]


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    pl = sub.add_parser('plan')
    pl.add_argument('--workers', type=_counts, required=True)
    pl.add_argument('--smt-workers', type=_counts, default=[])
    ck = sub.add_parser('check')
    ck.add_argument('--workers', type=int, required=True)
    ck.add_argument('--cpus', required=True)
    ck.add_argument('--smt', action='store_true')
    a = p.parse_args(argv)
    try:
        topo = topology()
    except TopologyError as e:
        print(f'bench-placement: {e}', file=sys.stderr)
        return 2
    try:
        if a.command == 'plan':
            print(json.dumps(plan(a.workers, a.smt_workers, topo), indent=1))
            return 0
        cpus = expand(a.cpus)
    except ValueError as e:
        print(f'bench-placement: {e}', file=sys.stderr)
        return 2
    allowed = launch_affinity()
    problem = placement_problem(cpus, a.workers, topo, allowed, a.smt)
    if problem:
        print(f'bench-placement: refused: {problem}', file=sys.stderr)
        return 1
    print(json.dumps(dict(describe(cpus, topo, a.smt), affinity=compress(allowed))))
    return 0


if __name__ == '__main__':
    sys.exit(main())
