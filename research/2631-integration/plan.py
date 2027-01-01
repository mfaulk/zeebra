#!/usr/bin/env python3
"""M48 I, the integration read (#2631): every job, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py --list

Arms, all from the pinned store and none with a flag: `z0` is the `m34_matrix` of tag `v0.12.0`
(`research/2590-guard-protocol/build-z0.json`, link `l0`); `final` is the candidate tree's release
link (`build-final.json`, written by `tools/guard_protocol.py build`). The guard stages are the
protocol's own manifests (`guard_protocol.manifest`); `prefreeze` adds the scored rows to the
screen so that one job reads the guards and the peaks. Rows, records and command lines are M45's
(`research/2277-combined/plan.py`) as M48 A's baseline read them (`research/2624-baseline`); the
comparand arms are M48 A's panel's (`research/2625-panel/jobs/air-*.json`, on the
`research/2624-m48-baseline` branch), by hash. Nothing is generated here.
"""
import argparse
import copy
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STORE = '/buildcache/bench-jobs/pinned'
BUDGET = 14 * 3600  # plan section 2: package I's P620 child-wall hours


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


C = _load('plan_2277', ROOT / 'research/2277-combined/plan.py')
G = _load('guard_protocol', ROOT / 'tools/guard_protocol.py')

BUILDS = {'z0': ROOT / 'research/2590-guard-protocol/build-z0.json', 'final': HERE / 'build-final.json'}
M31 = 'm31/mq-dense-20-s20'  # planted MQ-20 at 2^31 - 1, the bytes M45's panel read
PANEL = json.loads((ROOT / 'research/2279-panel/inputs.json').read_text())
GL8 = 'goldilocks/bilinear-8x8-s1'
GL8_RECORD = '9205878ed134e58f351aa121e03fdea36230bd2db046c92d46020f79254dca8e'
GIB = 1 << 30
# #2278's selected-tier line for 8x8 at Goldilocks, as M46's scored read ran it
# (research/2457-second-lane/scored.py).
SELECTED = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb',
            '--engine', 'adaptive', '--wall-s', '13920', '--live-budget-mb', '274878', '--matrix-side', '100000000',
            '--conversion-mb', '274878', '--conversion-dimension', '40000', '--stages', '--heartbeat', '{heartbeat}',
            '--memory-ceiling', '{rss_bytes}']
SELECTED_LIMITS = dict(wall_seconds=14400, kill_after_seconds=60, rss_bytes=256 * GIB, memory_max_bytes=272 * GIB)
# M48 A's panel jobs, committed on its branch: the grobx and msolve-as-it-ships arms, by hash.
COMPARAND_ARMS = HERE / 'comparand-arms.json'
WORK = '/buildcache/bench-jobs/work-2631'
ARMS = [('z0', 'z0', []), ('final', 'final', [])]
WIDE_ROWS = lambda: [M31, C.BB]  # noqa: E731
AIR = C.walled(C.F4.WIDE_ARGV, 600)
B8 = C.walled(C.SIG.WIDE_ARGV, 3600)

# job: repetitions, estimate s, attempt cap s, groups. group: (prefix, argv, workers, arms, rows).
# Estimates are two arms at M48 A's Z0 process walls (research/2624-baseline), M46's for Goldilocks.
JOBS = {
    # Added to the guard screen: the scored rows' peaks, three pairs, before the freeze.
    'prefreeze': (3, 700, 330, [('wide', C.WIDE, [8, 32], ARMS, WIDE_ROWS),
                                ('air', AIR, [8], ARMS, lambda: list(C.F4.AIR))]),
    # Bilinear 8x8 at BabyBear's peak before the freeze: one pair (482 s an arm on Z0).
    'prefreeze-b8': (1, 1000, 3630, [('b8', B8, [32], ARMS, lambda: [C.B8])]),
    # Session 1: planted MQ-20 at 2^31 - 1 and the held-out 4x12 at 8 and 32 workers, nine pairs.
    'wide-s1': (9, 900, 270, [('wide', C.WIDE, [8, 32], ARMS, WIDE_ROWS)]),
    # Added after `wide-s1` was scored: two attempts of MQ-20 at 32 workers were flagged on the bench
    # clock, leaving seven pairs; that cell read once more, two pairs, in session 1.
    'wide-s1-reread': (2, 60, 270, [('wide', C.WIDE, [32], ARMS, lambda: [M31])]),
    # Session 2: their 32-worker cells, submitted on a later local day than session 1's last attempt.
    'wide-s2': (9, 350, 270, [('wide', C.WIDE, [32], ARMS, WIDE_ROWS)]),
    # Added after `wide-s2` was scored: flagged attempts (bench clock, busy SMT siblings) left MQ-20
    # at 32 workers at four pairs and the held-out 4x12 at eight; each read once more, in session 2.
    'wide-s2-reread-mq': (5, 120, 270, [('wide', C.WIDE, [32], ARMS, lambda: [M31])]),
    'wide-s2-reread-h412': (1, 60, 270, [('wide', C.WIDE, [32], ARMS, lambda: [C.BB])]),
    # The AIR chain's basis, heights 1-4 at 8 workers, nine pairs (66 s of process wall a repetition).
    'air': (9, 1300, 630, [('air', AIR, [8], ARMS, lambda: list(C.F4.AIR))]),
    # The same rows, the final tree beside grobx and msolve as it ships, nine repetitions: the
    # comparand arms are added below, as M46's `air-comparands` job did.
    'air-comparands': (9, 1800, 2070, [('airc', AIR, [8], [('final', 'final', [])], lambda: list(C.F4.AIR))]),
    # Added after `air-comparands` stopped on its aggregate wall at 95 of 108 attempts (the budget
    # holds back one attempt cap, 2,070 s, which the estimate did not cover): the two repetitions
    # it did not finish, the same arms, so every cell holds nine complete repetitions.
    'air-comparands-rest': (2, 700, 2070, [('airc', AIR, [8], [('final', 'final', [])], lambda: list(C.F4.AIR))]),
    # Bilinear 8x8 at BabyBear, 32 workers, three pairs a session (plan section 3: a long row).
    'b8bb-s1': (3, 3000, 3630, [('b8', B8, [32], ARMS, lambda: [C.B8])]),
    'b8bb-s2': (3, 3000, 3630, [('b8', B8, [32], ARMS, lambda: [C.B8])]),
    # Bilinear 8x8 at Goldilocks, 32 workers, three pairs a session (1,147 s an arm on M46's final tree).
    'b8gl-s1': (3, 7200, 14400, [('g8', SELECTED, [32], ARMS, lambda: [GL8])]),
    'b8gl-s2': (3, 7200, 14400, [('g8', SELECTED, [32], ARMS, lambda: [GL8])]),
}
# The guard stages, built by the protocol's own manifest: (stage, workers or cells, estimate s).
GUARDS = {
    'prefreeze': ('screen', [1, 8, 32], 2600),
    # Declared before the screen (#2590's due layout read on the candidate): both counts.
    'prefreeze-layout': ('layout', [('babybear/mq-full-11-s0', 8), ('babybear/mq-full-11-s0', 32)], 200),
    # Added after the freeze, before session 2: the 32-worker guard screen again on a later day, as
    # M46 read its 32-worker guards in two sessions. A cell it leaves due gets one layout read.
    'guards-s2': ('screen', [32], 500),
}
ORDER = ['prefreeze', 'prefreeze-layout', 'prefreeze-b8', 'wide-s1', 'wide-s1-reread', 'air', 'air-comparands', 'air-comparands-rest', 'b8bb-s1', 'b8gl-s1',
         'wide-s2', 'wide-s2-reread-mq', 'wide-s2-reread-h412', 'guards-s2', 'b8bb-s2', 'b8gl-s2']


def build(tree):
    path = BUILDS[tree]
    if not path.exists():
        raise SystemExit(f'plan.py: {path.name} is missing; build that tree first')
    return G.read_build(path)


def binary(which):
    built = build(which)
    return built['commit'], built['sha256']


def zeebra(name, agent, mode, reps):
    C.JOBS, C.binary = JOBS, binary
    C.rows().setdefault(M31, C.inst(M31, PANEL[M31]['id'], PANEL[M31]['sha256']))
    C.rows().setdefault(GL8, C.inst(GL8, 'bilinear-8x8-s1@goldilocks', GL8_RECORD))
    m = C.manifest(name, agent, mode, None, reps)
    for arm in m['arms']:  # the build record's recipe, the protocol's
        arm['build']['recipe'] = build(arm['name'].rsplit('-', 1)[1])['recipe']
    if name.startswith('b8gl'):
        m['run']['limits'].update(SELECTED_LIMITS)
        m['run']['mode_wait_seconds'] = 3600
    limits = m['run']['limits']
    limits['aggregate_wall_seconds'] = JOBS[name][1] + limits['wall_seconds'] + limits['kill_after_seconds']
    if name.startswith('air-comparands'):
        comparands = json.loads(COMPARAND_ARMS.read_text())
        for arm in comparands:
            arm = copy.deepcopy(arm)
            engine = arm['name']
            arm['name'] = f'airc-{engine}'
            arm['instances'] = list(C.F4.AIR)
            arm['workers'] = [8]
            at = arm['argv'].index('--work-dir') + 1
            arm['argv'][at] = f'{WORK}/kept/air/{engine}/{{instance}}-{{workers}}-{{rep}}'
            m['arms'].append(arm)
        limits.update(kill_after_seconds=60)
    return m


def manifest(name, agent, mode, reps=None):
    if name in GUARDS:
        stage, what, estimate = GUARDS[name]
        builds = {t: build(t) for t in ('z0', 'final')}
        kw = dict(cells=what) if stage == 'layout' else dict(workers=what)
        m = G.manifest(stage, builds, agent=agent, issue=2631, store=STORE, mode=mode, repetitions=reps, **kw)
        if name in JOBS:  # the scored rows' peaks ride on the screen
            extra = zeebra(name, agent, mode, reps or m['run']['repetitions'])
            m['arms'] += extra['arms']
            known = {i['name'] for i in m['instances']}
            m['instances'] += [i for i in extra['instances'] if i['name'] not in known]
            m['run']['workers'] = sorted(set(m['run']['workers']) | set(extra['run']['workers']))
            m['run']['limits']['aggregate_wall_seconds'] += JOBS[name][1]
        m['context'] = dict(issue=2631, agent=agent, job=f'm48-i-{name}')
        return m
    m = zeebra(name, agent, mode, reps)
    m['context'] = dict(issue=2631, agent=agent, job=f'm48-i-{name}')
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
                reps, _, cap, groups = JOBS[name]
                parts += [f"{g[0]}: {', '.join(x[0] for x in g[3])} on {len(g[4]())} rows at {g[2]}, "
                          f'{reps} repetitions, cap {cap} s' for g in groups]
            print(f'{name}: estimate {estimate(name)} s; ' + '; '.join(parts))
        total = sum(estimate(n) for n in ORDER)
        print(f'declared: {total} s = {total / 3600:.2f} h of {BUDGET / 3600:.0f} h (the panel on the final tree '
              'is declared separately)')
        return
    if not a.agent:
        p.error('a job needs --agent')
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions), indent=1))


if __name__ == '__main__':
    main()
