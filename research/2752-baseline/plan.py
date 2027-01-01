#!/usr/bin/env python3
"""M49 A (#2752): the baseline cells, `main`'s development read and the panel's short cells, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py --list

Arms, from the pinned store, none with a flag: `z0` is the release link (`l0`) of tag `v0.13.0`
(`build-z0.json`, `tools/guard_protocol.py build`); `main` is `c44997c0`, the commit where the
M49 plan merged (`build-main.json`, one link). The baseline and `main` jobs use M45's rows, records
and command lines (`research/2277-combined/plan.py`) as M48 A and I read them
(`research/2624-baseline`, `research/2631-integration`). The `short-*` jobs are M48 I's panel jobs
(`research/2631-integration/panel.py`, M45's `research/2279-panel/plan.py`) with Z0 in place of
the final tree and only the Zeebra and grobx arms. The floor is `guard_protocol.py manifest floor`.
"""
import argparse
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUDGET = 5 * 3600  # plan section 2: package A's P620 child-wall hours, the floor included


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


C = _load('plan_2277', ROOT / 'research/2277-combined/plan.py')
P = _load('plan_2279', ROOT / 'research/2279-panel/plan.py')

BUILDS = {'z0': HERE / 'build-z0.json', 'main': HERE / 'build-main.json'}
PANEL = json.loads((ROOT / 'research/2279-panel/inputs.json').read_text())
MQ14 = P.MQ14
RECIPE = ('git archive {} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 '
          '--example m34_matrix (tools/guard_protocol.py build, link l0)')
Z0 = [('z0', 'z0', [])]
PAIR = [('z0', 'z0', []), ('main', 'main', [])]
AIR = C.walled(C.F4.WIDE_ARGV, 600)
B8 = C.walled(C.SIG.WIDE_ARGV, 3600)
LONG = C.walled(C.SIG.WIDE_ARGV, 600)  # MQ-14 at one worker takes 228 s, near WIDE's 240 s wall


def binary(which):
    path = BUILDS[which]
    if not path.exists():
        raise SystemExit(f'plan.py: {path.name} is missing; build that tree first')
    built = json.loads(path.read_text())
    return built['commit'], built['sha256']


# job: repetitions, estimate s, attempt cap s, groups. group: (prefix, argv, workers, arms, rows).
# Estimates are child wall from M48 A's and I's ledgers at 0.12.0's and the final tree's walls.
JOBS = {
    # The AIR chain's basis at heights 1-4 at 1, 8 and 32 workers (about 16 s of process wall an attempt).
    'air': (3, 700, 630, [('air', AIR, [1, 8, 32], Z0, lambda: list(C.F4.AIR))]),
    # The held-out bilinear 4x12 at 8 and 32 workers, nine attempts: S's scored row.
    'h412': (9, 400, 270, [('wide', C.WIDE, [8, 32], Z0, lambda: [C.BB])]),
    # Dense MQ-14 at BabyBear at 8 workers: D's row (40 s on the final tree). Its one-worker cell is
    # `short-w1`'s, three pairs beside grobx, so it is not read twice.
    'mq14': (3, 250, 630, [('mq14', LONG, [8], Z0, lambda: [MQ14])]),
    # Bilinear 8x8 at BabyBear at 32 workers, two attempts: S's must-not-regress row.
    'b8x8-bb': (2, 1100, 3630, [('b8', B8, [32], Z0, lambda: [C.B8])]),
    # Added after `air` was read: one attempt at height 1 at 8 workers was flagged (bench clock 5.8%
    # off), leaving two; that cell read once more.
    'air-reread': (1, 60, 630, [('air', AIR, [8], Z0, lambda: ['babybear/poseidon2-air-chain-1'])]),
    # `main` beside Z0 on the same cells, development mode: three pairs, MQ-14 and 8x8 on one.
    'main-air': (3, 1300, 630, [('air', AIR, [1, 8, 32], PAIR, lambda: list(C.F4.AIR))]),
    'main-h412': (3, 300, 270, [('wide', C.WIDE, [8, 32], PAIR, lambda: [C.BB])]),
    'main-mq14': (1, 650, 630, [('mq14', LONG, [1, 8], PAIR, lambda: [MQ14])]),
    'main-b8x8': (1, 1100, 3630, [('b8', B8, [32], PAIR, lambda: [C.B8])]),
}
# The panel's grobx cells at 1 and 8 workers short of three pairs (M48 I's panel-tables.md §1),
# Zeebra beside grobx in one job, three pairs. Bilinear 4x12 s1 at 8 workers (grobx 1/1) is added
# to the plan's list, which named its one-worker cell only.
SHORT = {
    'short-w1': P.basis([1], 3, 5600, {P.Z: P.SHORT, P.G: P.SHORT}),
    'short-w8': P.basis([8], 3, 800, {P.Z: [P.BILINEAR], P.G: [P.BILINEAR]}),
    'short-air': P.basis([1, 8, 32], 3, 1300, {P.Z: P.AIR[2:], P.G: P.AIR[2:]}),
}
ORDER = list(JOBS) + list(SHORT)


def manifest(name, agent, mode, reps=None):
    if name in SHORT:
        P.JOBS = dict(P.JOBS, **SHORT)
        P.FINAL = binary('z0')
        P.WORK = P.JOBS_ROOT / 'work-2752'
        m = P.manifest(name, agent, mode, reps)
        for arm in m['arms']:
            if arm.get('library') == 'zeebra':
                arm['build']['recipe'] = RECIPE.format(P.FINAL[0])
    else:
        C.JOBS, C.binary, C.RECIPE = JOBS, binary, RECIPE
        C.rows().setdefault(MQ14, C.inst(MQ14, PANEL[MQ14]['id'], PANEL[MQ14]['sha256']))
        m = C.manifest(name, agent, mode, None, reps)
    m['context'] = dict(issue=2752, agent=agent, job=f'm49-a-{name}')
    return m


def estimate(name):
    return SHORT[name]['estimate'] if name in SHORT else JOBS[name][1]


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=ORDER)
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default=None,
                   help='default: dev for main-*, publication otherwise')
    p.add_argument('--repetitions', type=int, help='in place of the declared count: a cut, recorded in the README')
    a = p.parse_args()
    if a.list or not a.job:
        for name in ORDER:
            print(f'{name}: estimate {estimate(name)} s')
        total = sum(estimate(n) for n in ORDER)
        print(f'declared ({len(ORDER)} jobs): {total} s = {total / 3600:.2f} h, the floor apart, of {BUDGET} s')
        return
    if not a.agent:
        p.error('a job needs --agent')
    mode = a.mode or ('dev' if a.job.startswith('main-') else 'publication')
    print(json.dumps(manifest(a.job, a.agent, mode, a.repetitions), indent=1))


if __name__ == '__main__':
    main()
