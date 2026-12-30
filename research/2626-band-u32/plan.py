#!/usr/bin/env python3
"""M48 P, the build (#2626): 32-bit Shoup-reduced band cells against Z0, every job declared first.

    plan.py JOB --agent ID [--mode dev|publication] [--repetitions N] > jobs/JOB.json
    plan.py --list

Two binaries: Z0, the `m34_matrix` of tag `v0.12.0` from the pinned store (`build-z0.json` of
`research/2624-baseline`, SHA-256 `a4b53f90...`), and the candidate (`build-cand.json`, built by
`build.sh` from an archive of the commit it names). Both with no flag.

`ab` is the clock: planted MQ-20 at 2^31 - 1 at 1, 8 and 32 workers, the same at GF(31) at 8 (its
small lane has no band: a control), and the held-out bilinear 4x12 at BabyBear at 8 and 32, on
M48 A's command line (`research/2624-baseline/plan.py`, `C.WIDE`). `prof` is one
`perf record -e cycles:u` of each binary on planted MQ-20 at 2^31 - 1 at 1 and 8 workers, on
#1970's command line, so that its kernel cycles a product compare with that note's. The guards are
not here: they are read under #2590's protocol (`tools/guard_protocol.py manifest screen`).
"""
import argparse
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUDGET = 3 * 3600  # child wall for ab, prof and the guard screen, of P's remaining hours


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, ROOT / path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


C = load('plan_2277', 'research/2277-combined/plan.py')
A = load('plan_1970', 'research/1970-product-attribution/plan.py')

Z0 = ('8c8b6836a0e582c626f75b365193806cadbd0fe6',
      'a4b53f905b4ed8bc9d53fcca1ea6c62343de1758d41ba101945d6bb67dcae387')
RECIPE = ('git archive {} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 '
          '--example m34_matrix (research/2626-band-u32/build.sh for the candidate, '
          'research/2624-baseline/build.sh for Z0)')
M31, GF31 = 'm31/mq-dense-20-s20', 'gf31/mq-dense-20-s20'
PANEL = json.loads((ROOT / 'research/2279-panel/inputs.json').read_text())
ARMS = [('z0', 'z0', []), ('cand', 'cand', [])]


def binary(which):
    if which == 'z0':
        return Z0
    built = json.loads((HERE / 'build-cand.json').read_text())
    return built['commit'], built['sha256']


# job: repetitions, estimate s, attempt cap s, groups. group: (prefix, argv, workers, arms, rows).
# Estimates: #1970's calls (research/1970-product-attribution/tables.md), both arms at Z0's clock.
JOBS = {
    'ab': (5, 1500, 330, [('mq', C.WIDE, [1, 8, 32], ARMS, lambda: [M31]),
                          ('gf', C.WIDE, [8], ARMS, lambda: [GF31]),
                          ('bb', C.WIDE, [8, 32], ARMS, lambda: [C.BB])]),
}
PROF_ESTIMATE = 300


def ab(name, agent, mode, reps):
    C.JOBS, C.binary, C.RECIPE = JOBS, binary, RECIPE
    for row in (M31, GF31):
        C.rows().setdefault(row, C.inst(row, PANEL[row]['id'], PANEL[row]['sha256']))
    m = C.manifest(name, agent, mode, None, reps)
    m['context'] = dict(issue=2626, agent=agent, job=f'm48-p-build-{name}')
    return m


def prof(agent, mode, reps, wide=False):
    """#1970's `prof-z0` arm, and the same around the candidate, on planted MQ-20 at 2^31 - 1.
    `wide` adds `--band-width 8` to both: eight-row claims (#2250), where a `u32` column is one
    256-bit vector as in msolve's kernel."""
    arms = []
    suffix = '8' if wide else ''
    for name, which in ((f'prof{suffix}-z0', 'z0'), (f'prof{suffix}-cand', 'cand')):
        commit, digest = binary(which)
        arm = A.perf_arm(name, 'z0', [M31])
        path = str(C.SIG.store_path(digest))
        out = f'/buildcache/bench-jobs/work-2626/profile/{name}/{{slug}}-{{workers}}.perf.data'
        arm['argv'][arm['argv'].index('-o') + 1] = out
        arm.update(name=name, commit=commit, pinned={'z0': dict(path=path, sha256=digest)})
        if wide:
            arm['argv'] += ['--band-width', '8']
        arm['build']['recipe'] = 'the host perf; the solver is pinned: ' + RECIPE.format(commit)
        arms.append(arm)
        (pathlib.Path(out).parent).mkdir(parents=True, exist_ok=True)
    m = json.loads(A.campaign.MANIFEST.read_text())
    cap = A.campaign.comparand_grace(m, A.TIER, A.GRACE)[1]
    limits = dict(A.campaign.job_limits(m, A.TIER), wall_seconds=cap, kill_after_seconds=60, live_bytes=None,
                  output_bytes=1 << 30, aggregate_wall_seconds=PROF_ESTIMATE + cap + 60)
    run = dict(workers=[1, 8], cpus='8-39', placement='whole-ccd', repetitions=reps or 1,
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=3600, limits=limits)
    return dict(schema='bench-job-manifest-v1', mode=mode,
                context=dict(issue=2626, agent=agent, job=f'm48-p-build-prof{suffix}'),
                arms=arms, instances=[A.instance(M31, False)], run=run)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS) + ['prof', 'prof8'])
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='dev')
    p.add_argument('--repetitions', type=int)
    a = p.parse_args()
    if a.list or not a.job:
        for name, (reps, estimate, cap, groups) in JOBS.items():
            print(f'{name}: {reps} repetitions, estimate {estimate} s, attempt cap {cap} s')
        print(f'prof: 1 repetition, estimate {PROF_ESTIMATE} s; budget {BUDGET} s with the guard screen')
        return
    if a.job in ('prof', 'prof8'):
        m = prof(a.agent, a.mode, a.repetitions, wide=a.job == 'prof8')
    else:
        m = ab(a.job, a.agent, a.mode, a.repetitions)
    print(json.dumps(m, indent=1))


if __name__ == '__main__':
    main()
