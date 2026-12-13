#!/usr/bin/env python3
"""The jobs of M43 package N's bench-host attribution (#1898), as declared before any read.

    plan.py JOB --agent ID --binary M34_MATRIX --commit SHA [--mode publication|dev] > job.json
    plan.py --list

Each job is `research/1805-r-adoption/adoption_manifest.py` over package A's Z0 jobs: A's rows,
records, limits and command line, with two arms of one binary built from `main`, whose defaults
are the routes read: `stages` (`--stages`, which attributes time) and `wall` (the unstaged call).
"""
import argparse
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST = HERE.parent / '1805-r-adoption' / 'adoption_manifest.py'
JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
PLANTED, W1 = 'b67448f651aa', 'e1c8aa3a9789'
ROWS = ['m31/mq-dense-20-s20', 'gf31/mq-dense-20-s20']

# job: (base, workers, repetitions, budget seconds, arms); the budget is the estimate plus one cap
JOBS = {
    'n-w32': (PLANTED, '32', 9, 2500, ['stages', 'wall']),
    'n-w8-w16': (PLANTED, '8,16', 3, 2500, ['stages', 'wall']),
    'n-w1': (W1, '1', 1, 2500, ['stages']),
}
EXTRA = dict(stages='--stages', wall='')


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--binary', type=pathlib.Path)
    p.add_argument('--commit')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    if a.list or not a.job:
        for name, (_, workers, repetitions, budget, arms) in JOBS.items():
            print(f"{name}: workers {workers}, {repetitions} repetitions, budget {budget} s, "
                  f"arms {', '.join(arms)}; rows {', '.join(ROWS)}")
        return
    base, workers, repetitions, budget, arms = JOBS[a.job]
    argv = [sys.executable, str(MANIFEST), '--issue', '1898', '--label', a.job, '--agent', a.agent,
            '--job-prefix', 'm43-n', '--budget-s', str(budget), '--repetitions', str(repetitions),
            '--workers', workers, '--mode', a.mode, '--cpus', '8-39', '--base', str(JOBS_ROOT / base)]
    for row in ROWS:
        argv += ['--row', row]
    for name in arms:
        argv += ['--arm', '|'.join([name, str(a.binary), a.commit, '', EXTRA[name]])]
    sys.exit(subprocess.run(argv).returncode)


if __name__ == '__main__':
    main()
