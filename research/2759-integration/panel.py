#!/usr/bin/env python3
"""M49 I, the standing panel on the final tree (#2759): every job, declared before any attempt.

    panel.py JOB --agent ID [--mode publication|dev] [--repetitions N] [--only ARM,...] > jobs/panel-JOB.json
    panel.py --list

M48 I's `research/2631-integration/panel.py` (M48 A's panel jobs, M45's rows, records, command
lines, limits and comparand binaries in `research/2279-panel/plan.py`) with M49's final tree as
the Zeebra arm (`build-final.json`, `l0`, no flag). Plan section 3 I asks every grobx cell at 1 and
8 workers on at least three pairs, so the three jobs that read one are read on three: `w1`,
`w8-long` and `air-tall`. Every job with a 32-worker cell has a `-s2` job at 32 workers, read on
a later local day than every session-1 32-worker attempt (protocol 7.5 rule 4).
"""
import argparse
import copy
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]

spec = importlib.util.spec_from_file_location('plan_2279', ROOT / 'research/2279-panel/plan.py')
P = importlib.util.module_from_spec(spec)
spec.loader.exec_module(P)

FINAL = json.loads((HERE / 'build-final.json').read_text())
P.FINAL = (FINAL['commit'], FINAL['sha256'])
P.WORK = P.JOBS_ROOT / 'work-2759'

FIRST = ['w32', 'w32-held', 'w32-long', 'w8', 'w8-held', 'w8-long', 'air', 'air-tall', 'w1', 'w1-held']
# One repetition in M48 A's panel; three here, so each grobx cell at 1 and 8 workers holds three
# pairs. The estimate scales with the repetitions.
THREE = ['w1', 'w8-long', 'air-tall']
JOBS = copy.deepcopy(P.JOBS)
for name in THREE:
    JOBS[name]['estimate'] *= 3 // JOBS[name]['reps']
    JOBS[name]['reps'] = 3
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
            arm['build']['recipe'] = FINAL['recipe']
    m['context'] = dict(issue=2759, agent=agent, job=f'm49-i-panel-{name}')
    return m


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=ORDER)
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
        print(f'declared ({len(ORDER)} jobs): {total} s = {total / 3600:.2f} h')
        return
    if not a.agent:
        p.error('a job needs --agent')
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions, a.only.split(',') if a.only else None),
                     indent=1))


if __name__ == '__main__':
    main()
