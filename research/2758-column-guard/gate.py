#!/usr/bin/env python3
"""M49 S (#2758): the column-local head guard's gate read against Z0, declared before any attempt.

    gate.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    gate.py --list

Arms, from the pinned store, none with a flag: `z0` is `v0.13.0`'s release link
(`research/2752-baseline/build-z0.json`); `guard` is the guard's commit on `main` after #2757, its
release link (`build-guard.json`, `tools/guard_protocol.py build`, three links for a layout read).
`ab` and `b8` are #2757's jobs of the same names (`research/2757-serial-pass/plan.py`) with `guard`
in place of `cand`, so the two reads compare cell for cell. The plan's gate (MILESTONE-EVERY-CELL
section 3 S) is held-out 4x12 at 32 workers at or below 0.85 of Z0. The guard screen is
`guard_protocol.py manifest screen --build <z0> --build build-guard.json`.
"""
import argparse
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUDGET = 4 * 3600  # plan section 2: package S's P620 hours, #2757 and this issue


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


C = _load('plan_2277', ROOT / 'research/2277-combined/plan.py')
CENSUS = _load('plan_2627', ROOT / 'research/2627-one-thread/plan.py')  # for the seed row's record

BUILDS = {'z0': ROOT / 'research/2752-baseline/build-z0.json', 'guard': HERE / 'build-guard.json'}
RECIPE = ('git archive {} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 '
          '--example m34_matrix (tools/guard_protocol.py build, link l0)')
S1 = 'babybear/bilinear-4x12-s1'  # the panel's seed, #2627's record
PAIR = [('z0', 'z0', []), ('guard', 'guard', [])]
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
    # Re-read, staged after `ab`: busy SMT siblings flagged all ten of its attempts at 32 workers.
    'ab32-reread': (5, 300, 270, [('wide', C.WIDE, [32], PAIR, lambda: [C.BB]),
                                  ('seed', C.WIDE, [32], PAIR, lambda: [S1])]),
    # Re-read, staged after `b8`: busy siblings flagged three of its four attempts, both `guard`'s.
    'b8-reread': (2, 2000, 3630, [('b8', B8, [32], PAIR, lambda: [C.B8])]),
}
ORDER = list(JOBS)


def manifest(name, agent, mode, reps=None):
    C.JOBS, C.binary, C.RECIPE = JOBS, binary, RECIPE
    C.rows().setdefault(S1, C.inst(S1, CENSUS.ROWS[S1][0], CENSUS.ROWS[S1][1]))
    m = C.manifest(name, agent, mode, None, reps)
    m['context'] = dict(issue=2758, agent=agent, job=f'm49-s-guard-{name}')
    return m


def estimate(name):
    return JOBS[name][1]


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
