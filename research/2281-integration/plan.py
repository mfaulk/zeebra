#!/usr/bin/env python3
"""M45 I, the integration read (#2281): every job, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py --list

Arms, all from the pinned store: `z0` is Z0's `m34_matrix` (`7c194615`); `final` is the final
tree's (`1d0cf1e0`, research/2277-combined/build-final.json); `rc` is the release candidate's
(`build-rc.json`), `main` as it stood when package L's last read merged. No arm passes a flag.
Rows, command lines and limits are #2277's (`research/2277-combined/plan.py`), which imports them
from the four S reads: nothing is generated here.
"""
import argparse
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUDGET = 21600  # 6.0 h of child wall for this read and #2439's second panel session together

spec = importlib.util.spec_from_file_location('plan_2277', ROOT / 'research/2277-combined/plan.py')
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)

COMBINED_BINARY = C.binary
RECIPE = ('git archive {} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 '
          '--example m34_matrix (research/2281-integration/build.sh, the recipe of research/2161-integration/build.sh)')
Z0_RC = [('z0', 'z0', []), ('rc', 'rc', [])]
THREE = [('z0', 'z0', []), ('final', 'final', []), ('rc', 'rc', [])]
NEAR = 1.015  # a guard cell whose median paired ratio is above this on three pairs is re-read to nine


def binary(which):
    if which == 'rc':
        built = json.loads((HERE / 'build-rc.json').read_text())
        return built['commit'], built['sha256']
    return COMBINED_BINARY(which)


# job: repetitions, estimate s, attempt cap s, groups. group: (prefix, argv, workers, arms, rows).
JOBS = {
    # M40's 24 guard rows at 8 and 32 workers, three pairs a cell. Gate 1.02 of Z0.
    'guards': (3, 1500, 330, [('guard', C.GUARD, [8, 32], Z0_RC, C.guard_rows)]),
    # The held-out bilinear 4x12 row at 8 and 32 workers: the scaling clause on the release candidate.
    'h412': (3, 450, 270, [('wide', C.WIDE, [8, 32], THREE, lambda: [C.BB])]),
    # The AIR chain's point at heights 1 and 2 by the default point entry.
    'airpt': (3, 300, 630, [('airpt', C.point_argv('point', 120, False), [8, 32], THREE, lambda: C.AIR_POINT)]),
    # Six more pairs on every guard cell `guards` reads above NEAR; the rows are named at submission
    # (`--rows`), from `tables.py near`, and recorded in the README.
    'guards-near': (6, 600, 330, [('guard', C.GUARD, [8, 32], Z0_RC, lambda: [])]),
    # Added after `guards` was scored: bench-clock flags left four of its cells at 32 workers with
    # two pairs (none over 1.015). Three more repetitions of those cells (`--rows`), as #2277's
    # `confirm-short` did.
    'guards-short': (3, 60, 330, [('guard', C.GUARD, [32], Z0_RC, lambda: [])]),
}
ORDER = ['guards', 'h412', 'airpt', 'guards-near', 'guards-short']


def manifest(name, agent, mode, reps=None, near=None):
    if near is not None:
        declared, estimate, cap, groups = JOBS[name]
        workers = sorted({w for _, w in near})
        names = list(dict.fromkeys(n for n, _ in near))
        JOBS[name] = (declared, estimate, cap, [(groups[0][0], groups[0][1], workers, groups[0][3], lambda: names)])
    C.JOBS, C.binary, C.RECIPE = JOBS, binary, RECIPE
    m = C.manifest(name, agent, mode, None, reps)
    m['context'] = dict(issue=2281, agent=agent, job=f'm45-i-{name}')
    return m


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=ORDER)
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    p.add_argument('--repetitions', type=int, help='in place of the declared count: a cut, recorded in the README')
    p.add_argument('--rows', help='guards-near and guards-short: comma-separated ROW:WORKERS cells')
    a = p.parse_args()
    if a.list or not a.job:
        for name in ORDER:
            reps, estimate, cap, groups = JOBS[name]
            print(f'{name}: {reps} repetitions, estimate {estimate} s ({estimate / 3600:.2f} h), attempt cap {cap} s; '
                  + '; '.join(f"{g[0]}: {', '.join(x[0] for x in g[3])} on {len(g[4]())} rows at {g[2]}"
                              for g in groups))
        print(f'the read: {sum(JOBS[n][1] for n in ORDER)} s of {BUDGET} s')
        return
    near = None
    if a.rows:
        near = [(c.rsplit(':', 1)[0], int(c.rsplit(':', 1)[1])) for c in a.rows.split(',')]
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions, near), indent=1))


if __name__ == '__main__':
    main()
