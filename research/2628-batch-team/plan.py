#!/usr/bin/env python3
"""#2628: the development A/B of select and setup on the team, declared before any attempt.

    plan.py JOB --agent ID [--mode dev|publication] [--repetitions N] > jobs/JOB.json
    plan.py --list

Two binaries from the pinned store: `z0`, 0.12.0 as released (`v0.12.0`, pinned by #2624), and
`cand`, the candidate commit built by `tools/guard_protocol.py build --tree cand --layouts 1`
(build-cand.json). Arms:

    <g>-z0, <g>-cand     the scored command line (M46's `scored-h412`, no `--stages`)
    st-z0, st-cand       the same with `--stages`, as the census read it, for the stage split

The guards are read separately, with `tools/guard_protocol.py manifest screen`.
"""
import argparse
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STORE = ROOT / 'tools' / 'pinned_store.py'
WIDE = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb',
        '--engine', 'adaptive', '--wall-s', '{wall}', '--live-budget-mb', '68720', '--matrix-side', '100000000',
        '--conversion-mb', '68720', '--conversion-dimension', '40000', '--memory-ceiling', '{rss_bytes}']
ROWS = {
    'babybear/bilinear-4x12-s8014': ('bilinear-4x12-s8014@babybear',
                                     '032c3ec83bc1c521c7a01798d4b29d03beec155fe20a509c09058fcb004be157'),
    'babybear/bilinear-4x12-s1': ('bilinear-4x12-s1@babybear',
                                  'b7122f72cc03994569b5ea3b8a9e1e61d7b4ad26aa2d21ec7482b43e2c303286'),
    'babybear/bilinear-8x8-s1': ('bilinear-8x8-s1@babybear',
                                 'ee00d7f2cfbffbf70d7007301ba088dc48902c341a748db96f9ab5761412bc91'),
}
HELD, S1, B8 = ROWS
# job: repetitions, estimate s, engine wall s, groups. group: (prefix, workers, rows, staged).
JOBS = {
    # Held-out 4x12 at 8 and 32, the panel's seed at 32, and the held-out row staged at 32.
    # Per repetition: 2 arms x (16.6 + 10.4 + 10.4 + 11) s.
    'ab': (5, 600, 240, [('h', [8, 32], [HELD], False), ('s', [32], [S1], False),
                         ('st', [32], [HELD], True)]),
    # Bilinear 8x8 at BabyBear, 482 s a call on 0.12.0: two pairs, with peak RSS.
    'b8': (2, 2400, 3600, [('b8', [32], [B8], False)]),
}
ORDER = ['ab', 'b8']
Z0 = ('8c8b6836a0e582c626f75b365193806cadbd0fe6',
      'a4b53f905b4ed8bc9d53fcca1ea6c62343de1758d41ba101945d6bb67dcae387')


def store_path(digest):
    done = subprocess.run([sys.executable, str(STORE), 'get', digest], capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(f'pinned store: {digest[:12]} rc {done.returncode}: {done.stderr.strip()}')
    return done.stdout.strip()


def binary(arm):
    if arm == 'z0':
        return Z0
    path = HERE / 'build-cand.json'
    if not path.exists():
        raise SystemExit('plan.py: build-cand.json is missing; run guard_protocol.py build --tree cand first')
    built = json.loads(path.read_text())
    return built['commit'], built['sha256']


def manifest(name, agent, mode, reps=None):
    declared, estimate, wall, groups = JOBS[name]
    arms, used, workers = [], [], []
    for prefix, group_workers, rows, staged in groups:
        used += [r for r in rows if r not in used]
        workers += [w for w in group_workers if w not in workers]
        for arm in ('z0', 'cand'):
            commit, digest = binary(arm)
            note = 'Z0 of M48, v0.12.0, pinned by #2624' if arm == 'z0' else 'tools/guard_protocol.py build'
            recipe = (f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release '
                      f'--locked -j24 --example m34_matrix ({note})')
            argv = [str(wall) if w == '{wall}' else w for w in WIDE] + (['--stages'] if staged else [])
            arms.append(dict(name=f'{prefix}-{arm}', library='zeebra', contract='T-GB', configuration='dispatcher',
                             commit=commit, binary=store_path(digest), sha256=digest,
                             build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                                        recipe=recipe),
                             workers=group_workers, instances=rows, argv=argv))
    instances = [dict(name=n, params=dict(id=ROWS[n][0]),
                      inputs=dict(record=dict(path=store_path(ROWS[n][1]), sha256=ROWS[n][1]))) for n in used]
    cap = wall + 30
    limits = dict(wall_seconds=cap, kill_after_seconds=30, rss_bytes=68719476736, memory_max_bytes=73014444032,
                  live_bytes=None, output_bytes=1073741824, aggregate_wall_seconds=estimate + cap + 30)
    run = dict(workers=sorted(workers), cpus='8-39', placement='whole-ccd', repetitions=reps or declared,
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=1800, limits=limits)
    return dict(schema='bench-job-manifest-v1', mode=mode,
                context=dict(issue=2628, agent=agent, job=f'm48-s-batch-team-{name}'),
                arms=arms, instances=instances, run=run)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=ORDER)
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='dev')
    p.add_argument('--repetitions', type=int, help='in place of the declared count: a cut, recorded in the README')
    a = p.parse_args()
    if a.list or not a.job:
        for name in ORDER:
            reps, estimate, wall, groups = JOBS[name]
            print(f'{name}: {reps} repetitions, estimate {estimate} s, engine wall {wall} s; '
                  + '; '.join(f"{g[0]}: {', '.join(g[2])} at {g[1]}{' staged' if g[3] else ''}" for g in groups))
    else:
        print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions), indent=1))


if __name__ == '__main__':
    main()
