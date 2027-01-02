#!/usr/bin/env python3
"""M49 I, the integration read (#2759): every job, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py --list

M48 I's `research/2631-integration/plan.py` with M49's trees and cells. Arms, all from the pinned
store and none with a flag: `z0` is the release link `l0` of tag `v0.13.0`
(`research/2752-baseline/build-z0.json`); `final` is the candidate's release link
(`build-final.json`, `tools/guard_protocol.py build`). The guard stages are the protocol's own
manifests; `prefreeze` adds the scored rows to the screen so that one job reads the guards and the
peaks. Rows, records and command lines are M45's (`research/2277-combined/plan.py`) as M48 I and
M49 A read them. The grobx and msolve-as-it-ships arms are M48 A's panel arms by hash
(`research/2631-integration/comparand-arms.json`). MQ-14 beside grobx and the AIR chain at 1 and
32 workers beside grobx are cells of the panel on the final tree (`panel.py`).
"""
import argparse
import copy
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STORE = '/buildcache/bench-jobs/pinned'
BUDGET = 13 * 3600  # plan section 2: package I's P620 child-wall hours


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


C = _load('plan_2277', ROOT / 'research/2277-combined/plan.py')
G = _load('guard_protocol', ROOT / 'tools/guard_protocol.py')

BUILDS = {'z0': ROOT / 'research/2752-baseline/build-z0.json', 'final': HERE / 'build-final.json'}
PANEL = json.loads((ROOT / 'research/2279-panel/inputs.json').read_text())
MQ14 = 'babybear/mq-full-14-s0'
COMPARAND_ARMS = ROOT / 'research/2631-integration/comparand-arms.json'
WORK = '/buildcache/bench-jobs/work-2759'
ARMS = [('z0', 'z0', []), ('final', 'final', [])]
FINAL = [('final', 'final', [])]
AIR = C.walled(C.F4.WIDE_ARGV, 600)
B8 = C.walled(C.SIG.WIDE_ARGV, 3600)
LONG = C.walled(C.SIG.WIDE_ARGV, 600)  # M49 A's MQ-14 line
COMPARAND_CAP = 2070  # a comparand arm's 1,740 s wall, its 300 s output grace and 30 s

# job: repetitions, estimate s, attempt cap s, groups, comparands. group: (prefix, argv, workers,
# arms, rows); comparands: (prefix, engine, workers, rows). Estimates are child wall at M49 A's Z0
# process walls (research/2752-baseline) and M48 I's ledger.
JOBS = {
    # Added to the guard screen: the scored rows' peaks, three pairs, before the freeze. The
    # held-out 4x12 at 8 and 32, the AIR chain at 8, MQ-14 at 8.
    'prefreeze': (3, 600, 630, [('wide', C.WIDE, [8, 32], ARMS, lambda: [C.BB]),
                                ('air', AIR, [8], ARMS, lambda: list(C.F4.AIR)),
                                ('mq14', LONG, [8], ARMS, lambda: [MQ14])], []),
    # Bilinear 8x8 at BabyBear's peak before the freeze: one pair (451 s an arm on Z0).
    'prefreeze-b8': (1, 1000, 3630, [('b8', B8, [32], ARMS, lambda: [C.B8])], []),
    # Session 1. The AIR chain's basis, heights 1-4 at 8 workers, nine pairs against Z0.
    'air': (9, 1000, 630, [('air', AIR, [8], ARMS, lambda: list(C.F4.AIR))], []),
    # Added after `air` stopped on its aggregate wall at 67 of 72 attempts (its estimate, 1,000 s,
    # was under the 1,140 s M48 I's `air` took, and the budget holds back one 630 s attempt cap):
    # heights 2-4 once more, both arms, so each cell holds nine pairs with this job's.
    'air-rest': (1, 400, 630, [('air', AIR, [8], ARMS, lambda: list(C.F4.AIR)[1:])], []),
    # The same rows, the final tree beside grobx 0.202.2, nine pairs (M48 I's `air-comparands`
    # without msolve, which no AIR clause names).
    'air-grobx': (9, 1400, COMPARAND_CAP, [('airc', AIR, [8], FINAL, lambda: list(C.F4.AIR))],
                  [('airc', 'grobx', [8], lambda: list(C.F4.AIR))]),
    # Held-out bilinear 4x12 s8014 at BabyBear: Z0 and the final tree at 8 and 32 workers, msolve as
    # it ships beside them at 32, nine repetitions (the 32-worker cells' session 1, the 8-worker
    # cell's only session).
    'h412-s1': (9, 900, COMPARAND_CAP, [('wide', C.WIDE, [8, 32], ARMS, lambda: [C.BB])],
                [('wide', 'msolve', [32], lambda: [C.BB])]),
    # Bilinear 8x8 at BabyBear, 32 workers, three pairs (S's must-not-regress row), session 1.
    'b8bb-s1': (3, 3000, 3630, [('b8', B8, [32], ARMS, lambda: [C.B8])], []),
    # Session 2, on a later local day than every session-1 attempt of the same row.
    'h412-s2': (9, 500, COMPARAND_CAP, [('wide', C.WIDE, [32], ARMS, lambda: [C.BB])],
                [('wide', 'msolve', [32], lambda: [C.BB])]),
    'b8bb-s2': (3, 3000, 3630, [('b8', B8, [32], ARMS, lambda: [C.B8])], []),
}
# The guard stages, built by the protocol's own manifest: (stage, workers or cells, estimate s).
GUARDS = {
    'prefreeze': ('screen', [1, 8, 32], 2600),
}
ORDER = ['prefreeze', 'prefreeze-b8', 'air', 'air-rest', 'air-grobx', 'h412-s1', 'b8bb-s1', 'h412-s2', 'b8bb-s2']
SESSION2 = ['h412-s2', 'b8bb-s2']


def build(tree):
    path = BUILDS[tree]
    if not path.exists():
        raise SystemExit(f'plan.py: {path.name} is missing; build that tree first')
    return G.read_build(path)


def binary(which):
    built = build(which)
    return built['commit'], built['sha256']


def comparand(prefix, engine, workers, rows, job):
    arm = copy.deepcopy(next(a for a in json.loads(COMPARAND_ARMS.read_text()) if a['name'] == engine))
    arm['name'] = f'{prefix}-{engine}'
    arm['instances'] = rows
    arm['workers'] = workers
    at = arm['argv'].index('--work-dir') + 1
    arm['argv'][at] = f'{WORK}/kept/{job}/{engine}/{{instance}}-{{workers}}-{{rep}}'
    return arm


def zeebra(name, agent, mode, reps):
    C.JOBS = {k: v[:4] for k, v in JOBS.items()}
    C.binary = binary
    C.rows().setdefault(MQ14, C.inst(MQ14, PANEL[MQ14]['id'], PANEL[MQ14]['sha256']))
    m = C.manifest(name, agent, mode, None, reps)
    for arm in m['arms']:  # the build record's recipe, the protocol's
        arm['build']['recipe'] = build(arm['name'].rsplit('-', 1)[1])['recipe']
    limits = m['run']['limits']
    for prefix, engine, workers, rows in JOBS[name][4]:
        m['arms'].append(comparand(prefix, engine, workers, rows(), name))
        limits.update(kill_after_seconds=60)
    limits['aggregate_wall_seconds'] = JOBS[name][1] + limits['wall_seconds'] + limits['kill_after_seconds']
    return m


def manifest(name, agent, mode, reps=None):
    if name in GUARDS:
        stage, what, estimate = GUARDS[name]
        builds = {t: build(t) for t in ('z0', 'final')}
        m = G.manifest(stage, builds, agent=agent, issue=2759, store=STORE, mode=mode, repetitions=reps,
                       workers=what)
        if name in JOBS:  # the scored rows' peaks ride on the screen
            extra = zeebra(name, agent, mode, reps or m['run']['repetitions'])
            m['arms'] += extra['arms']
            known = {i['name'] for i in m['instances']}
            m['instances'] += [i for i in extra['instances'] if i['name'] not in known]
            m['run']['workers'] = sorted(set(m['run']['workers']) | set(extra['run']['workers']))
            m['run']['limits']['wall_seconds'] = max(m['run']['limits']['wall_seconds'], JOBS[name][2])
            m['run']['limits']['aggregate_wall_seconds'] += JOBS[name][1] + JOBS[name][2]
        m['context'] = dict(issue=2759, agent=agent, job=f'm49-i-{name}')
        return m
    m = zeebra(name, agent, mode, reps)
    m['context'] = dict(issue=2759, agent=agent, job=f'm49-i-{name}')
    return m


def estimate(name):
    return GUARDS.get(name, (None, None, 0))[2] + (JOBS[name][1] if name in JOBS else 0)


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
            parts = []
            if name in GUARDS:
                parts.append(f'guard {GUARDS[name][0]} at {GUARDS[name][1]}')
            if name in JOBS:
                reps, _, cap, groups, comps = JOBS[name]
                parts += [f"{g[0]}: {', '.join(x[0] for x in g[3])} on {len(g[4]())} rows at {g[2]}, "
                          f'{reps} repetitions, cap {cap} s' for g in groups]
                parts += [f'{c[0]}: {c[1]} on {len(c[3]())} rows at {c[2]}' for c in comps]
            print(f"{name}{' (session 2)' if name in SESSION2 else ''}: estimate {estimate(name)} s; "
                  + '; '.join(parts))
        total = sum(estimate(n) for n in ORDER)
        print(f'declared: {total} s = {total / 3600:.2f} h of {BUDGET / 3600:.0f} h (the panel on the final tree '
              'is declared in panel.py)')
        return
    if not a.agent:
        p.error('a job needs --agent')
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions), indent=1))


if __name__ == '__main__':
    main()
