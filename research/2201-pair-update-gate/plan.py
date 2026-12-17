#!/usr/bin/env python3
"""The jobs of #2201's pinned re-read of the pair update, as declared before any attempt.

    plan.py JOB --agent ID --before BIN --after BIN --fix BIN --catalog DIR [--mode MODE] > job.json
    plan.py --list

#2018's `plan.py` with a third arm: `fix`, the #2201 pair update on #1936's tree
(`measured/2201-fix-on-1936`), beside `after` (#1936) and `before` (its parent). The rows, the
command line, the placement and the repetitions are #2018's, so the cells pair with its tables.
The AIR job adds the `--stages` twins of all three arms.
"""
import argparse
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('plan2018', HERE.parent / '2018-pair-update-guards' / 'plan.py')
base = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)

FIX = '65c9294dea8266474ff65ff2d6ee6c42a8df824b'  # measured/2201-fix-on-1936
ROWS = ('named', 'air', 'cyclic5')
# The first read's one row past 1.02 (Cyclic-5 at one worker, a 1 ms call, median 1.022 over 9
# pairs, inconclusive), again with three times the pairs and only the two arms the gate compares.
CYCLIC5 = ([r for r in base.NAMED if r[1] == 'cyclic-5@m31'], 'f4', [1, 8], False, 27, 300, 360, 16 << 30, 1800)
JOBS = dict(base.JOBS, cyclic5=CYCLIC5)
ARMS = dict(named=('before', 'after', 'fix'), air=('before', 'after', 'fix'), cyclic5=('before', 'fix'))


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=ROWS)
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--before', type=pathlib.Path)
    p.add_argument('--after', type=pathlib.Path)
    p.add_argument('--fix', type=pathlib.Path)
    p.add_argument('--catalog', type=pathlib.Path)
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    if a.list or not a.job:
        for name in ROWS:
            rows, engine, workers, staged, reps, *_ = JOBS[name]
            print(f"{name}: {len(rows)} rows, --engine {engine}, workers {workers}, {reps} repetitions, "
                  f"arms {', '.join(ARMS[name])}{' and their -stages twins' if staged else ''}")
        return
    rows, engine, workers, staged, reps, wall, cap, rss, budget = JOBS[a.job]
    every = dict(before=(a.before, base.BEFORE), after=(a.after, base.AFTER), fix=(a.fix, FIX))
    commits = {n: every[n] for n in ARMS[a.job]}
    arms = [base.arm(n, b, c, engine, workers, wall, False) for n, (b, c) in commits.items()]
    if staged:
        arms += [base.arm(f'{n}-stages', b, c, engine, workers, wall, True) for n, (b, c) in commits.items()]
    job = {
        'schema': 'bench-job-manifest-v1', 'mode': a.mode,
        'context': dict(issue=2201, agent=a.agent, job=f'm44-2201-{a.job}'),
        'arms': arms,
        'instances': [base.instance(n, i, j, a.catalog) for n, i, j in rows],
        'run': dict(workers=workers, cpus=base.CPUS, placement='whole-ccd', repetitions=reps,
                    interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=3600,
                    limits=dict(wall_seconds=cap, kill_after_seconds=60, rss_bytes=rss, live_bytes=None,
                                output_bytes=1 << 30, aggregate_wall_seconds=budget * 2)),
    }
    print(json.dumps(job, indent=1))


if __name__ == '__main__':
    main()
