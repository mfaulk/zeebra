#!/usr/bin/env python3
"""#2627: the one-thread census's jobs, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py --list | --budget | --estimate JOB

Two binaries of one commit, both from the pinned store (`build.sh`): `census`, built with
`--features research-one-thread`, and `base`, the tree as it ships. Arms:

    z0       Z0, 0.12.0 as released (`v0.12.0`, pinned by #2624), `--stages`: the denominator
    base     the shipped binary, `--stages`: the reference clock and digest
    idle     the census binary, `--stages --team-idle`: the stage split without the interval log
    levels   the census binary, `--stages --team-idle --one-thread`: each stage's wall by the
             number of threads computing

The command line is M46's census's (`research/2443-census/plan.py`), which is M44's wide one.
Estimates are child wall from M46's integration read (`docs/MILESTONE-WORKING-CORES.md` section 6).
"""
import argparse
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STORE = ROOT / 'tools' / 'pinned_store.py'
BUDGET = 10800  # 3.0 h of child wall of package S's 8
WIDE = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb',
        '--engine', 'adaptive', '--wall-s', '{wall}', '--live-budget-mb', '68720', '--matrix-side', '100000000',
        '--conversion-mb', '68720', '--conversion-dimension', '40000', '--memory-ceiling', '{rss_bytes}', '--stages']
FLAGS = dict(z0=[], base=[], idle=['--team-idle'], levels=['--team-idle', '--one-thread'])
ROWS = {
    'babybear/bilinear-4x12-s8014': ('bilinear-4x12-s8014@babybear',
                                     '032c3ec83bc1c521c7a01798d4b29d03beec155fe20a509c09058fcb004be157'),
    'babybear/bilinear-4x12-s1': ('bilinear-4x12-s1@babybear',
                                  'b7122f72cc03994569b5ea3b8a9e1e61d7b4ad26aa2d21ec7482b43e2c303286'),
    'babybear/bilinear-8x8-s1': ('bilinear-8x8-s1@babybear',
                                 'ee00d7f2cfbffbf70d7007301ba088dc48902c341a748db96f9ab5761412bc91'),
}
HELD, S1, B8 = ROWS
# job: repetitions, estimate s, engine wall s, groups. group: (prefix, workers, arms, rows).
JOBS = {
    # The held-out row and the panel's seed at 8 and 32 workers under the four arms. Per
    # repetition: 4 arms x 2 rows x (16.3 + 10.2) s.
    's412': (3, 800, 240, [('bb', [8, 32], ['z0', 'base', 'idle', 'levels'], [HELD, S1])]),
    # Bilinear 8x8 at BabyBear, 482 s a call on 0.12.0: the levels arm once, for the stages a
    # 4x12 build would touch.
    's8': (1, 700, 3600, [('b8', [32], ['levels'], [B8])]),
    # Added after s412: its 32-worker cells lost five attempts to the harness's flags, so they
    # are read once more. 4 arms x 2 rows x 10.4 s a repetition.
    's32r': (3, 450, 240, [('bb', [32], ['z0', 'base', 'idle', 'levels'], [HELD, S1])]),
}
ORDER = ['s412', 's8', 's32r']


def store_path(digest):
    done = subprocess.run([sys.executable, str(STORE), 'get', digest], capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(f'pinned store: {digest[:12]} rc {done.returncode}: {done.stderr.strip()}')
    return done.stdout.strip()


Z0 = ('8c8b6836a0e582c626f75b365193806cadbd0fe6',
      'a4b53f905b4ed8bc9d53fcca1ea6c62343de1758d41ba101945d6bb67dcae387')


def binary(arm):
    if arm == 'z0':
        return 'z0', *Z0
    which = 'base' if arm == 'base' else 'census'
    path = HERE / f'build-{which}.json'
    if not path.exists():
        raise SystemExit(f'plan.py: {path.name} is missing; run build.sh <commit> {which} first')
    built = json.loads(path.read_text())
    return which, built['commit'], built['sha256']


def manifest(name, agent, mode, reps=None):
    declared, estimate, wall, groups = JOBS[name]
    arms, used, workers = [], [], []
    for prefix, group_workers, group_arms, rows in groups:
        used += [r for r in rows if r not in used]
        workers += [w for w in group_workers if w not in workers]
        for arm in group_arms:
            which, commit, digest = binary(arm)
            features = ' --features research-one-thread' if which == 'census' else ''
            recipe = (f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release '
                      f'--locked -j24{features} --example m34_matrix (research/2627-one-thread/build.sh)')
            if which == 'z0':
                recipe = (f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release '
                          '--locked -j24 --example m34_matrix (Z0 of M48, v0.12.0, pinned by #2624)')
            arms.append(dict(name=f'{prefix}-{arm}', library='zeebra', contract='T-GB', configuration='dispatcher',
                             commit=commit, binary=store_path(digest), sha256=digest,
                             build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                                        recipe=recipe),
                             workers=group_workers, instances=rows,
                             argv=[str(wall) if w == '{wall}' else w for w in WIDE] + FLAGS[arm]))
    instances = [dict(name=n, params=dict(id=ROWS[n][0]),
                      inputs=dict(record=dict(path=store_path(ROWS[n][1]), sha256=ROWS[n][1]))) for n in used]
    cap = wall + 30
    limits = dict(wall_seconds=cap, kill_after_seconds=30, rss_bytes=68719476736, memory_max_bytes=73014444032,
                  live_bytes=None, output_bytes=1073741824, aggregate_wall_seconds=estimate + cap + 30)
    run = dict(workers=sorted(workers), cpus='8-39', placement='whole-ccd', repetitions=reps or declared,
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=1800, limits=limits)
    return dict(schema='bench-job-manifest-v1', mode=mode,
                context=dict(issue=2627, agent=agent, job=f'm48-s-census-{name}'),
                arms=arms, instances=instances, run=run)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=ORDER)
    p.add_argument('--list', action='store_true')
    p.add_argument('--budget', action='store_true')
    p.add_argument('--estimate', choices=ORDER)
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    p.add_argument('--repetitions', type=int, help='in place of the declared count: a cut, recorded in the README')
    a = p.parse_args()
    if a.budget:
        print(BUDGET)
    elif a.estimate:
        print(JOBS[a.estimate][1])
    elif a.list or not a.job:
        for name in ORDER:
            reps, estimate, wall, groups = JOBS[name]
            print(f'{name}: {reps} repetitions, estimate {estimate} s ({estimate / 3600:.2f} h), engine wall {wall} s; '
                  + '; '.join(f"{g[0]}: {', '.join(g[2])} on {', '.join(g[3])} at {g[1]}" for g in groups))
        print(f'all: {sum(JOBS[n][1] for n in ORDER)} s of {BUDGET} s')
    else:
        print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions), indent=1))


if __name__ == '__main__':
    main()
