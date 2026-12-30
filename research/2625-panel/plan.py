#!/usr/bin/env python3
"""M48 A, the standing panel re-read on 0.12.0 (#2625): every job, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] [--only ARM,...] > jobs/JOB.json
    plan.py --list

M45's panel (`research/2279-panel/plan.py`) with the same rows, records, command lines, limits and
comparand binaries; the Zeebra arm is Z0, the `m34_matrix` of tag `v0.12.0`
(`research/2624-baseline/build-z0.json`). Every 32-worker cell, the AIR rows included, is read again
in a `*-s2` job on a local calendar day other than the first session's (protocol 7.5 rule 4).
"""
import argparse
import copy
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUDGET = 23400  # 6.5 h: A's 8 h less the baseline cells (0.75 h) and the guards

spec = importlib.util.spec_from_file_location('plan_2279', ROOT / 'research/2279-panel/plan.py')
P = importlib.util.module_from_spec(spec)
spec.loader.exec_module(P)

Z0 = json.loads((ROOT / 'research/2624-baseline/build-z0.json').read_text())
P.FINAL = (Z0['commit'], Z0['sha256'])
P.WORK = P.JOBS_ROOT / 'work-2625'
RECIPE = (f'git archive {Z0["commit"]} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release '
          '--locked -j24 --example m34_matrix (research/2624-baseline/build.sh)')

# M45's `air-point` jobs (Zeebra's point entry against grobx's lex pipeline) were that milestone's
# package P clause, not the standing panel against the three basis arms, and are not re-read.
FIRST = ['w32', 'w32-held', 'w32-long', 'w1', 'w8', 'w8-long', 'air', 'air-tall', 'w8-held',
         'w1-held']
JOBS = copy.deepcopy(P.JOBS)
# The second session: the 32-worker cells of every job that has one, each at 32 workers alone.
SECOND = []
for name in FIRST:
    job = JOBS[name]
    if 32 not in job['workers']:
        continue
    s2 = dict(copy.deepcopy(job), workers=[32])
    if len(job['workers']) > 1:  # the estimate of a mixed job, scaled by its share of worker counts
        s2['estimate'] = job['estimate'] // len(job['workers'])
    JOBS[f'{name}-s2'] = s2
    SECOND.append(f'{name}-s2')
P.JOBS = JOBS
ORDER = FIRST + SECOND


def manifest(name, agent, mode, reps=None, only=None):
    m = P.manifest(name, agent, mode, reps, only)
    for arm in m['arms']:
        if arm.get('library') == 'zeebra' and 'build' in arm:
            arm['build']['recipe'] = RECIPE
    m['context'] = dict(issue=2625, agent=agent, job=f'm48-a-panel-{name}')
    return m


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=ORDER + P.CONDITIONAL)
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    p.add_argument('--repetitions', type=int, help='in place of the declared count: a cut, recorded in the README')
    p.add_argument('--only', help='comma-separated arm names: a cut, recorded in the README')
    a = p.parse_args()
    if a.list or not a.job:
        for name in ORDER:
            j = JOBS[name]
            print(f"{name}: {j['reps']} repetitions at {j['workers']}, estimate {j['estimate']} s")
        total = sum(JOBS[n]['estimate'] for n in ORDER)
        print(f'declared ({len(ORDER)} jobs): {total} s = {total / 3600:.2f} h of {BUDGET / 3600:.1f} h')
        return
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions, a.only.split(',') if a.only else None),
                     indent=1))


if __name__ == '__main__':
    main()
