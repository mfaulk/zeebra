#!/usr/bin/env python3
"""The jobs of M43's adoption read of package V (#1845, #1778), as declared before any read.

    plan.py JOB --agent ID [--small BASE.json] [--z0 DIR] > job.json
    plan.py --list

Each job is `research/1805-r-adoption/adoption_manifest.py` over a job that holds the row's record
(package A's conversion job at Z0 for D = 16,807, M42's for Katsura-13 and -14) or, for the small
Katsura rows, over `small_base.py`'s base manifest. Every arm is Z0's own `m34_matrix` under other
flags. `--z0` is package A's build directory. The jobs run in the order of `ORDER`; a job is
entered only while its budget fits what is left of the package's four hours.
"""
import argparse
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST = HERE.parent / '1805-r-adoption' / 'adoption_manifest.py'
JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
Z0 = '9b61b17146f98443ad2b1c0fb4346b9183c4b0ba'
POINT, K13, K14 = '5bc0aab1256c', 'a0773ea59f70', '97ddaf561c16'
SMALL = 'small'

FLIP = '--dependence-workers 16'
WALK = '--conversion classical --border-ceiling 64G'
NO_CEILING = '-border-ceiling'  # K14's base line carries the ceiling; the default arms drop it


def team(members, prefix=WALK):
    return f'{prefix} --dependence-workers {members}'


# job: (bases, workers, repetitions, budget seconds, estimate in minutes, solver wall or None, arms)
# `bench-job` refuses a budget under one attempt's cap, and refuses an attempt once the job's child
# wall plus one attempt's cap passes the budget. So a short job lowers the solver's wall, and a
# budget is the job's estimate with a margin plus one attempt's cap. The four hours are kept by
# the order: a job is entered only while its estimate fits what is left.
# arm: (name, extra argv, worker counts or None for all)
JOBS = {
    # Katsura-10 to -12 (D = 512 to 2,048), where the default route may be the walk itself.
    'v-small': ([SMALL], '1,8,16,32', 5, 900, 10, 120,
                [('z0', '', None), ('flip', FLIP, None)]),
    # The gate's row, D = 16,807: the default with and without the flip, and the route's own team at 32.
    'v-point': ([POINT], '16,32', 3, 5900, 86, None,
                [('z0', '', None), ('flip', FLIP, None), ('ww32', '--wiedemann-workers 32', [32])]),
    # The corrective job: the third repetition's 32-worker cells, which `v-point`'s cap refused.
    'v-point-fix': ([POINT], '32', 1, 1750, 17, 600,
                    [('z0', '', None), ('flip', FLIP, None), ('ww32', '--wiedemann-workers 32', None)]),
    # Katsura-13 (D = 4,096): the default route, and the forced walk on one thread and on its team.
    'v-k13': ([K13], '8,16,32', 3, 2520, 27, 600,
              [('z0', '', None), ('flip', FLIP, None), ('walk', WALK, [8]),
               ('team8', team(8), [8, 16]), ('team16', team(16), [16, 32]), ('team32', team(32), [32])]),
    # Katsura-14 (D = 8,192): the forced walk on a team of 8 under the border ceiling (#1778's read).
    'v-k14-w8': ([K14], '8', 3, 4400, 46, 1300,
                 [('team8', team(8, '--conversion classical'), None)]),
    'v-k14-guard': ([K14], '16', 3, 1250, 11, 400,
                    [('z0', NO_CEILING, None), ('flip', f'{NO_CEILING} {FLIP}', None)]),
    'v-k14-stop': ([K14], '8', 1, 300, 1, 120,
                   [('walk-no-ceiling', f'{NO_CEILING} --conversion classical --dependence-workers 8', None)]),
    'v-k14-w16': ([K14], '16', 1, 2760, 22, 1200,
                  [('team8', team(8, '--conversion classical'), None),
                   ('team16', team(16, '--conversion classical'), None)]),
    'v-point-w8': ([POINT], '8', 1, 2350, 21, 900,
                   [('z0', '', None), ('flip', FLIP, None)]),
}
ORDER = ['v-small', 'v-point', 'v-point-fix', 'v-k13', 'v-k14-w8', 'v-k14-guard', 'v-k14-stop', 'v-k14-w16', 'v-point-w8']


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--z0', type=pathlib.Path, default=pathlib.Path('/buildcache/cargo-target/zeebra-1908'))
    p.add_argument('--small', help="small_base.py's base manifest")
    p.add_argument('--budget-s', type=int, help='in place of the declared budget')
    a = p.parse_args()
    if a.list or not a.job:
        for name in ORDER:
            _, workers, repetitions, budget, estimate, _, arms = JOBS[name]
            print(f"{name}: workers {workers}, {repetitions} repetitions, about {estimate} min, budget {budget} s; "
                  + '; '.join(f"{arm}{'@' + ','.join(map(str, only)) if only else ''}"
                              f"{' (' + extra + ')' if extra else ''}" for arm, extra, only in arms))
        print(f'about {sum(JOBS[name][4] for name in ORDER)} min in all')
        return
    bases, workers, repetitions, budget, _, wall, arms = JOBS[a.job]
    binary = a.z0 / 'target/release/examples/m34_matrix'
    argv = [sys.executable, str(MANIFEST), '--issue', '1845', '--label', a.job, '--agent', a.agent,
            '--budget-s', str(a.budget_s or budget), '--repetitions', str(repetitions), '--workers', workers,
            '--mode', 'dev', '--cpus', '8-39'] + (['--wall-s', str(wall)] if wall else [])
    for base in bases:
        argv += ['--base', a.small if base == SMALL else str(JOBS_ROOT / base)]
    for name, extra, only in arms:
        argv += ['--arm', '|'.join([name, str(binary), Z0, '', extra, '', ','.join(map(str, only or ()))])]
    out = subprocess.run(argv, capture_output=True, text=True)
    if out.returncode:
        sys.exit(out.stderr)
    manifest = json.loads(out.stdout)
    manifest['context']['job'] = f'm43-adoption-{a.job}'
    print(json.dumps(manifest, indent=1))


if __name__ == '__main__':
    main()
