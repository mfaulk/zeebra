#!/usr/bin/env python3
"""M48 A, the baseline cells (#2624): every job, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py --list

One arm, `z0`: the `m34_matrix` of tag `v0.12.0` (`build-z0.json`), from the pinned store, with no
flag. Rows, records and command lines are M45's (`research/2277-combined/plan.py`), as M46's
baseline read them (`research/2456-baseline/plan.py`). Nothing is generated here. The guards are
not in this plan: they are read under #2590's protocol with its own command.
"""
import argparse
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUDGET = 7200  # 2.0 h of child wall for the baseline cells; the guards and the panel hold the rest of A's 8 h

spec = importlib.util.spec_from_file_location('plan_2277', ROOT / 'research/2277-combined/plan.py')
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)

RECIPE = ('git archive {} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 '
          '--example m34_matrix (research/2624-baseline/build.sh, the recipe of research/2456-baseline/build.sh)')
Z0 = [('z0', 'z0', [])]
M31 = 'm31/mq-dense-20-s20'  # the bytes M45's panel read (research/2279-panel/inputs.json)
PANEL = json.loads((ROOT / 'research/2279-panel/inputs.json').read_text())


def binary(which):
    built = json.loads((HERE / 'build-z0.json').read_text())
    return built['commit'], built['sha256']


# job: repetitions, estimate s, attempt cap s, groups. group: (prefix, argv, workers, arms, rows).
# Estimates are child wall from M46's ledgers (research/2460-integration), one arm.
JOBS = {
    # Planted MQ-20 at 2^31 - 1, nine attempts at 1, 8 and 32: P's scored row is the 8-worker cell.
    'mq20': (9, 900, 330, [('wide', C.WIDE, [1, 8, 32], Z0, lambda: [M31])]),
    # The held-out bilinear 4x12 row, nine attempts at 8 and 32: S's scored row is the 32-worker cell.
    'h412': (9, 400, 270, [('wide', C.WIDE, [8, 32], Z0, lambda: [C.BB])]),
    # The AIR chain's basis at heights 1-4, 8 workers: W's rows.
    'air': (3, 300, 630, [('air', C.walled(C.F4.WIDE_ARGV, 600), [8], Z0, lambda: list(C.F4.AIR))]),
    # Bilinear 8x8 at BabyBear, 32 workers (481.6 s on M46's final tree): S's must-not-regress row.
    'b8x8-bb': (2, 1100, 3630, [('b8', C.walled(C.SIG.WIDE_ARGV, 3600), [32], Z0, lambda: [C.B8])]),
}
ORDER = ['mq20', 'h412', 'air', 'b8x8-bb']


def manifest(name, agent, mode, reps=None):
    C.JOBS, C.binary, C.RECIPE = JOBS, binary, RECIPE
    C.rows().setdefault(M31, C.inst(M31, PANEL[M31]['id'], PANEL[M31]['sha256']))
    m = C.manifest(name, agent, mode, None, reps)
    m['context'] = dict(issue=2624, agent=agent, job=f'm48-a-{name}')
    return m


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=ORDER)
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    p.add_argument('--repetitions', type=int, help='in place of the declared count: a cut, recorded in the README')
    a = p.parse_args()
    if a.list or not a.job:
        for name in ORDER:
            reps, estimate, cap, groups = JOBS[name]
            print(f'{name}: {reps} repetitions, estimate {estimate} s ({estimate / 3600:.2f} h), attempt cap {cap} s; '
                  + '; '.join(f"{g[0]}: {', '.join(x[0] for x in g[3])} on {len(g[4]())} rows at {g[2]}"
                              for g in groups))
        total = sum(JOBS[n][1] for n in ORDER)
        print(f'the baseline cells: {total} s of {BUDGET} s')
        return
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions), indent=1))


if __name__ == '__main__':
    main()
