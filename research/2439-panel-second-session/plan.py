#!/usr/bin/env python3
"""The standing panel's second 32-worker session (#2439, protocol 7.5 rule 4).

    plan.py JOB --agent ID [--mode publication|dev] > jobs/JOB.json
    plan.py --list

The three 32-worker jobs of `research/2279-panel/plan.py` (`w32`, `w32-held`, `w32-long`) with the
same rows, command lines, limits and pinned binaries: that module builds each manifest, and this
one changes the job's context and the comparands' kept-output directory, so that a manifest names
a new job. To be run on a local calendar day other than 2026-12-26, the first session's.
"""
import argparse
import datetime
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FIRST_SESSION = datetime.date(2026, 12, 26)

spec = importlib.util.spec_from_file_location('plan_2279', ROOT / 'research/2279-panel/plan.py')
P = importlib.util.module_from_spec(spec)
spec.loader.exec_module(P)
P.WORK = P.JOBS_ROOT / 'work-2439'
ORDER = ['w32', 'w32-held', 'w32-long']


def manifest(name, agent, mode):
    m = P.manifest(name, agent, mode)
    m['context'] = dict(issue=2439, agent=agent, job=f'm46-panel-second-session-{name}')
    return m


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=ORDER)
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    if a.list or not a.job:
        for name in ORDER:
            j = P.JOBS[name]
            print(f"{name}: {j['reps']} repetitions at {j['workers']}, estimate {j['estimate']} s")
        print(f"the session: {sum(P.JOBS[n]['estimate'] for n in ORDER)} s; #2279 spent 2,736 s on these jobs")
        if datetime.date.today() == FIRST_SESSION:
            print(f'today is {FIRST_SESSION}, the first session: do not submit')
        return
    print(json.dumps(manifest(a.job, a.agent, a.mode), indent=1))


if __name__ == '__main__':
    main()
