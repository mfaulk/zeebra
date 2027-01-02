#!/usr/bin/env python3
"""M49 C's first build (#2754): `G_min` for the pair update and the reducer search, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py --list

Arms, from the pinned store, none with a flag: `z0` is `v0.13.0`'s release link
(`research/2752-baseline/build-z0.json`); `cand` is this branch's build, its release link
(`build-cand.json`, `tools/guard_protocol.py build`, three links for a layout read). The AIR rows
and command line are M45's (`research/2277-combined/plan.py`) as M49 A's `air` job read them
(`research/2752-baseline/plan.py`). The guard screen is `guard_protocol.py manifest screen --build
<z0> --build build-cand.json`, and its re-reads `reread.py`.
"""
import argparse
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUDGET = 9 * 3600 - 2304  # plan section 2: package C's P620 hours, less the count's 0.64 (#2753)


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


C = _load('plan_2277', ROOT / 'research/2277-combined/plan.py')

BUILDS = {'z0': ROOT / 'research/2752-baseline/build-z0.json', 'cand': HERE / 'build-cand.json'}
RECIPE = ('git archive {} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 '
          '--example m34_matrix (tools/guard_protocol.py build, link l0)')
PAIR = [('z0', 'z0', []), ('cand', 'cand', [])]
AIR = C.walled(C.F4.WIDE_ARGV, 600)


def binary(which):
    path = BUILDS[which]
    if not path.exists():
        raise SystemExit(f'plan.py: {path.name} is missing; build that tree first')
    built = json.loads(path.read_text())
    return built['commit'], built['sha256']


# job: repetitions, estimate s, attempt cap s, groups. group: (prefix, argv, workers, arms, rows).
# Estimate: M49 A's `main-air`, the same two-arm job on Z0's process walls (1300 s).
JOBS = {
    # The AIR chain's basis at heights 1-4 at 1, 8 and 32 workers, three pairs.
    'ab': (3, 1300, 630, [('air', AIR, [1, 8, 32], PAIR, lambda: list(C.F4.AIR))]),
    # Re-read, staged after `ab`: busy SMT siblings and off-median bench clocks flagged 17 of its
    # 72 attempts, leaving six of the eight 8- and 32-worker cells short of three clean pairs.
    'ab-reread': (2, 600, 630, [('air', AIR, [8, 32], PAIR, lambda: list(C.F4.AIR))]),
}
ORDER = list(JOBS)


def manifest(name, agent, mode, reps=None):
    C.JOBS, C.binary, C.RECIPE = JOBS, binary, RECIPE
    m = C.manifest(name, agent, mode, None, reps)
    m['context'] = dict(issue=2754, agent=agent, job=f'm49-c-gmin-{name}')
    return m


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
            print(f'{name}: estimate {JOBS[name][1]} s')
        total = sum(JOBS[n][1] for n in ORDER)
        print(f'declared ({len(ORDER)} jobs): {total} s = {total / 3600:.2f} h, the guard screen apart, of {BUDGET} s')
        return
    if not a.agent:
        p.error('a job needs --agent')
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions), indent=1))


if __name__ == '__main__':
    main()
