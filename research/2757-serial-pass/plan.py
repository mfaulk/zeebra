#!/usr/bin/env python3
"""M49 S (#2757): #2725's read against Z0, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py --list

Arms, from the pinned store, none with a flag unless named: `z0` is `v0.13.0`'s release link
(`research/2752-baseline/build-z0.json`); `cand` is `2b87c3b9`, #2725's merge (PR #2733), its
release link (`build-cand.json`, `tools/guard_protocol.py build`, three links for a layout read).
`ab` and `b8` use M45's command lines as M49 A read them (`research/2752-baseline/plan.py`). The
`l412` job is #2627's census (`research/2627-one-thread/plan.py`) re-applied: its `census` binary is
`cand`'s tree plus the instrument (`build-census.sh`, `build-census.json`), its `base` is `cand` and
its `z0` is Z0, so that census's `tables.py` reads the records unchanged. The guard screen is
`guard_protocol.py manifest screen --build <z0> --build build-cand.json`.
"""
import argparse
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUDGET = 4 * 3600  # plan section 2: package S's P620 hours, this issue and #2758's build


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


C = _load('plan_2277', ROOT / 'research/2277-combined/plan.py')
CENSUS = _load('plan_2627', ROOT / 'research/2627-one-thread/plan.py')

BUILDS = {'z0': ROOT / 'research/2752-baseline/build-z0.json', 'cand': HERE / 'build-cand.json'}
RECIPE = ('git archive {} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 '
          '--example m34_matrix (tools/guard_protocol.py build, link l0)')
S1 = 'babybear/bilinear-4x12-s1'  # the panel's seed, #2627's record
PAIR = [('z0', 'z0', []), ('cand', 'cand', [])]
B8 = C.walled(C.SIG.WIDE_ARGV, 3600)


def binary(which):
    path = BUILDS[which]
    if not path.exists():
        raise SystemExit(f'plan.py: {path.name} is missing; build that tree first')
    built = json.loads(path.read_text())
    return built['commit'], built['sha256']


# job: repetitions, estimate s, attempt cap s, groups. group: (prefix, argv, workers, arms, rows).
# Estimates are two arms at M49 A's Z0 process walls (research/2752-baseline).
JOBS = {
    # Held-out 4x12 at 8 and 32 workers and the panel's seed at 32, five pairs.
    'ab': (5, 500, 270, [('wide', C.WIDE, [8, 32], PAIR, lambda: [C.BB]),
                         ('seed', C.WIDE, [32], PAIR, lambda: [S1])]),
    # Bilinear 8x8 at BabyBear at 32 workers, two pairs, for its clock and peak (451 s an arm on Z0).
    'b8': (2, 2000, 3630, [('b8', B8, [32], PAIR, lambda: [C.B8])]),
    # Re-read, staged after `ab`: busy SMT siblings flagged 12 of its 20 attempts at 32 workers.
    'ab32-reread': (4, 300, 270, [('wide', C.WIDE, [32], PAIR, lambda: [C.BB]),
                                  ('seed', C.WIDE, [32], PAIR, lambda: [S1])]),
}
# #2627's census jobs on top of #2725: the held-out row at 32 workers under its four arms.
CENSUS_JOBS = {
    'l412': (3, 400, 240, [('bb', [32], ['z0', 'base', 'idle', 'levels'], [CENSUS.HELD])]),
    # Re-read, staged after `l412`: busy SMT siblings flagged 11 of its 12 attempts.
    'l412-reread': (3, 400, 240, [('bb', [32], ['z0', 'base', 'idle', 'levels'], [CENSUS.HELD])]),
}
ORDER = list(JOBS) + list(CENSUS_JOBS)


def census_binary(arm):
    if arm == 'z0':
        return ('z0', *binary('z0'))
    if arm == 'base':
        return ('base', *binary('cand'))
    built = json.loads((HERE / 'build-census.json').read_text())
    return 'census', built['commit'], built['sha256']


def manifest(name, agent, mode, reps=None):
    if name in CENSUS_JOBS:
        CENSUS.JOBS, CENSUS.binary = CENSUS_JOBS, census_binary
        m = CENSUS.manifest(name, agent, mode, reps)
        for arm in m['arms']:
            if arm['name'].endswith(('-z0', '-base')):
                arm['build']['recipe'] = RECIPE.format(arm['commit'])
            else:
                arm['build']['recipe'] += ' + the instrument, research/2757-serial-pass/build-census.sh'
    else:
        C.JOBS, C.binary, C.RECIPE = JOBS, binary, RECIPE
        C.rows().setdefault(S1, C.inst(S1, CENSUS.ROWS[S1][0], CENSUS.ROWS[S1][1]))
        m = C.manifest(name, agent, mode, None, reps)
    m['context'] = dict(issue=2757, agent=agent, job=f'm49-s-{name}')
    return m


def estimate(name):
    return (CENSUS_JOBS if name in CENSUS_JOBS else JOBS)[name][1]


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
            print(f'{name}: estimate {estimate(name)} s')
        total = sum(estimate(n) for n in ORDER)
        print(f'declared ({len(ORDER)} jobs): {total} s = {total / 3600:.2f} h, the guard screen apart, of {BUDGET} s')
        return
    if not a.agent:
        p.error('a job needs --agent')
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions), indent=1))


if __name__ == '__main__':
    main()
