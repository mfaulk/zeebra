#!/usr/bin/env python3
"""#2443 and #2444: the cascade census's jobs, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py --list | --budget | --estimate JOB

Two binaries of one commit, both from the pinned store (`build.sh`): `census`, built with
`--features research-cascade-census`, and `base`, the tree as it ships. Arms:

    base     the shipped binary, `--stages`: the reference clock and digest
    plain    the census binary, `--stages`, nothing armed: what the compiled-in marks cost
    idle     the census binary, `--stages --team-idle`: #2444's stage split
    census   the census binary, `--stages --team-idle --cascade-census`: #2443's census
    sleep    the census arm with `--cascade-sleep-us 50`: a wait past its spins sleeps 50 microseconds
             where it would yield, a stand-in for parking that frees the cores and wakes late

The command line is M44's wide one, as #2273 and #2277 ran these rows. Estimates are child wall
from M45's records (`m45-s-signature.md` section 3, `m45-s-combined.md` section 6,
`m45-l-matched-cells.md`), with a tenth added to the armed arms.
"""
import argparse
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STORE = ROOT / 'tools' / 'pinned_store.py'
BUDGET = 9100  # 2.0 h of child wall of package C's 18, and 2 x 950 s for #2457's gate counts
WIDE = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb',
        '--engine', 'adaptive', '--wall-s', '{wall}', '--live-budget-mb', '68720', '--matrix-side', '100000000',
        '--conversion-mb', '68720', '--conversion-dimension', '40000', '--memory-ceiling', '{rss_bytes}', '--stages']
FLAGS = dict(base=[], plain=[], idle=['--team-idle'], census=['--team-idle', '--cascade-census'],
             sleep=['--team-idle', '--cascade-census', '--cascade-sleep-us', '50'])
ROWS = {
    'babybear/bilinear-4x12-s8014': ('bilinear-4x12-s8014@babybear',
                                     '032c3ec83bc1c521c7a01798d4b29d03beec155fe20a509c09058fcb004be157'),
    'goldilocks/bilinear-4x12-s1': ('bilinear-4x12-s1@goldilocks',
                                    '2392a6025d04a166e821f424cb28a4d80ac27ea833f445684b2932acd0d7b093'),
    'babybear/bilinear-8x8-s1': ('bilinear-8x8-s1@babybear',
                                 'ee00d7f2cfbffbf70d7007301ba088dc48902c341a748db96f9ab5761412bc91'),
    'goldilocks/bilinear-8x8-s1': ('bilinear-8x8-s1@goldilocks',
                                   '9205878ed134e58f351aa121e03fdea36230bd2db046c92d46020f79254dca8e'),
}
BB, GL, B8, G8 = ROWS
# job: repetitions, estimate s, engine wall s, groups. group: (prefix, workers, arms, rows).
JOBS = {
    # The held-out row at 8 and 32 workers under all four arms, and the same shape at Goldilocks
    # (#2444, item 3). Per repetition: 5 x (17 + 11.5) s and 2 x (49 + 24) s.
    'c412': (3, 1000, 240, [('bb', [8, 32], ['base', 'plain', 'idle', 'census', 'sleep'], [BB]),
                            ('gl', [8, 32], ['plain', 'census'], [GL])]),
    # Bilinear 8x8 at BabyBear, 815-823 s a call on M45's final tree: the census, its unarmed twin and the
    # sleeping waits.
    'c8bb': (1, 2600, 3600, [('b8', [32], ['plain', 'census', 'sleep'], [B8])]),
    # Bilinear 8x8 at Goldilocks, 2,691-2,695 s a call: the census alone.
    'c8gl': (1, 3000, 5400, [('g8', [32], ['census'], [G8])]),
    # The one re-read of the c412 attempts that ran beside another session's processes on
    # 2026-12-27: attempts 0-9 (00:53:28Z-00:58:31Z, two runs on CPUs 8-23 at 00:50:54Z-00:51:15Z
    # and about 00:54Z-00:58Z), attempt 11 (00:59:36Z-01:00:28Z, 27 compiler processes) and
    # attempts 26-31 (01:08:50Z-01:11:38Z, five cargo builds reported around 01:10Z).
    'c412r': (1, 250, 240, [('bb', [8, 32], ['base', 'plain', 'idle', 'census', 'sleep'], [BB])]),
    'c412g': (1, 200, 240, [('gl', [8, 32], ['plain', 'census'], [GL])]),
    # #2457's gate count, on a later commit's census binary: compute after a wait by the kind of
    # the wait, on the row the gate is set on and on the held-out 4x12 row.
    'gate': (1, 950, 3600, [('b8', [32], ['census'], [B8]), ('bb', [32], ['census'], [BB])]),
    # The same again on a third commit's binary, which also splits compute at the claim's last
    # announcement: the tails are what the second lane takes off the chain.
    'tail': (1, 950, 3600, [('b8', [32], ['census'], [B8]), ('bb', [32], ['census'], [BB])]),
}
ORDER = ['c412', 'c8bb', 'c8gl', 'c412r', 'c412g', 'gate', 'tail']


def store_path(digest):
    done = subprocess.run([sys.executable, str(STORE), 'get', digest], capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(f'pinned store: {digest[:12]} rc {done.returncode}: {done.stderr.strip()}')
    return done.stdout.strip()


def binary(arm):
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
            features = ' --features research-cascade-census' if which == 'census' else ''
            recipe = (f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release '
                      f'--locked -j24{features} --example m34_matrix (research/2443-census/build.sh)')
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
                context=dict(issue=2443, agent=agent, job=f'm46-c-census-{name}'),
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
