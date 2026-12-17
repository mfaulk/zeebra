#!/usr/bin/env python3
"""The jobs of M44 package G's bench-host reads (#2160, #1778), as declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] > job.json
    plan.py --list

Z0 is M43's Z0 (`9b61b171`, the pinned binaries of #1908, never rebuilt). `main` is the tree at
`MAIN`, built from a `git archive` into an empty target directory. Rows, records and limits are
package A's (#2145) and M43's jobs under /buildcache/bench-jobs, checked by hash through
`research/2145-z0/plan.py`, whose helpers are reused.
"""
import argparse
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('z0plan', HERE.parent / '2145-z0' / 'plan.py')
z0plan = importlib.util.module_from_spec(spec)
spec.loader.exec_module(z0plan)

JOBS_ROOT = z0plan.JOBS_ROOT
WORK = pathlib.Path('/buildcache/cargo-target/zeebra-2160')
MAIN = '7e10f19d'
MAIN_BIN = WORK / 'target/release/examples/m34_matrix'
POINT, K13, K14 = '5bc0aab1256c', 'a0773ea59f70', '97ddaf561c16'
PT, K13_ROW, K14_ROW = ('goldilocks/pt-poseidon2-rf2-rp3-s0', 'wide64/conv-katsura-13',
                        'wide64/conv-katsura-14')

MOMENTS = ['--moment-certificate']
CEILINGS = ['--memory-ceiling', '64G', '--border-ceiling', '64G']
TEAM = ['--conversion', 'classical', '--dependence-workers', '{workers}']

# job: (base job, row, base arm, workers, repetitions, aggregate budget s, attempt cap s,
#       rss bytes or None for the base's 64 GiB, required, arms)
# arm: (name, binary 'z0' or 'main', extra argv, workers or None for the job's)
# The budget is the job's estimate plus one attempt's cap, which the journal charges ahead.
GIB = 1 << 30
JOBS = {
    # Goldilocks R_P = 3 point task: Z0, main, and main with the moment certificate, stages kept.
    'point': (POINT, PT, 'zeebra-point', [16, 32], 3, 7800, 1800, None, True,
              [('z0', 'z0', []), ('main', 'main', []), ('main-moments', 'main', MOMENTS)]),
    # #1778: the border ceiling at D = 4,096 against Z0 and against main without it.
    'k13': (K13, K13_ROW, 'zeebra-lex', [8, 16], 3, 2700, 700, None, True,
            [('z0', 'z0', []), ('main', 'main', []), ('main-ceilings', 'main', CEILINGS)]),
    # #1778: D = 8,192 under the discovery tier (30 min, 64 GiB), the walk on a team of N.
    'k14': (K14, K14_ROW, 'z0-default', [8, 16], 3, 6600, 1500, None, True,
            [('main-ceilings-team', 'main', CEILINGS + TEAM)]),
    # Optional. The construction denominator #1778 lacks at D = 8,192: the same walk without the
    # ceilings, under a 160 GiB limit (M41 read 116.7 GiB at 8 workers). Memory-heavy.
    'k14-denominator': (K14, K14_ROW, 'z0-default', [8], 2, 4800, 1500, 160 * GIB, False,
                        [('main-noceil-team', 'main', TEAM)]),
    # Optional. A second session of the point task, Z0 beside the moment arm only.
    'point-repeat': (POINT, PT, 'zeebra-point', [16, 32], 3, 5550, 1800, None, False,
                     [('z0', 'z0', []), ('main-moments', 'main', MOMENTS)]),
}
ORDER = ['point', 'k13', 'k14', 'k14-denominator', 'point-repeat']


def main_arm(name, binary, extra, base, workers, cap):
    arm = dict(base)
    argv = list(base['argv'])
    argv[argv.index('--wall-s') + 1] = str(cap - 60)
    arm['argv'] = argv + extra
    recipe = ('git archive {} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
              'cargo build --release --locked -j24 --example m34_matrix')
    if binary == 'z0':
        path, digest = z0plan.Z0_M34
        arm.update(binary=z0plan.pinned(path, digest), sha256=digest, commit=z0plan.Z0,
                   build=dict(base['build'], recipe=recipe.format(z0plan.Z0)))
    else:
        digest = z0plan.sha(MAIN_BIN)
        arm.update(binary=str(MAIN_BIN), sha256=digest, commit=MAIN,
                   build=dict(base['build'], recipe=recipe.format(MAIN)))
    arm.update(name=name, workers=workers, library='zeebra')
    arm.pop('instances', None)
    return arm


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    if a.list or not a.job:
        for name in ORDER:
            base, row, _, workers, reps, budget, cap, _, required, arms = JOBS[name]
            print(f"{name} ({'required' if required else 'optional'}): {reps} repetitions, "
                  f"budget {budget} s, attempt cap {cap} s, workers {workers}; arms "
                  f"{', '.join(n for n, _, _ in arms)}; row {row}")
        return
    base_job, row, base_name, workers, reps, budget, cap, rss, required, arms = JOBS[a.job]
    instances = z0plan.instances_of(base_job, [row])
    if len(instances) != 1:
        raise SystemExit(f'{base_job} lacks {row}')
    base = z0plan.base_arm(base_job, base_name)
    built = [main_arm(name, binary, extra, base, workers, cap) for name, binary, extra in arms]
    run = json.loads((JOBS_ROOT / base_job / 'manifest.json').read_text())['run']
    limits = dict(run['limits'], aggregate_wall_seconds=budget, wall_seconds=cap)
    if rss:
        limits.update(rss_bytes=rss, memory_max_bytes=rss + 8 * GIB)
    run = dict(run, workers=workers, cpus='8-39', placement='whole-ccd', repetitions=reps,
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=600, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=2160 if a.job.startswith('point') else 1778,
                                       agent=a.agent, job=f'm44-g-{a.job}'),
                          arms=built, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
