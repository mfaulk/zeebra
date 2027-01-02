#!/usr/bin/env python3
"""M49 C's second build (#2755): the re-projection, the A/B and the staged read, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py --list

`reproject` reads `main` (`build-main.json`, `main` at `b6d67ae4`, which carries #2754's `G_min`
and #2769's minimization) plain and with `--stages` at AIR heights 1-4 at 8 and 32 workers: the
count's two Zeebra arms (`research/2753-air-count/plan.py`) on today's tree, no Z0 and no grobx.
The count's models then project each remaining hypothesis on `main`'s call (`reproject.py`).

`ab` is #2754's A/B (`research/2754-gmin/plan.py`): `z0`, `v0.13.0`'s release link
(`research/2752-baseline/build-z0.json`), against `cand`, this branch's release link
(`build-cand.json`), at heights 1-4 at 1, 8 and 32 workers, five pairs a cell. `staged` reads
`cand` with `--stages` (the count's instrument, never a timing) beside `main-staged`, so the
dispatcher's scan can be read on both trees. The guard screen is `guard_protocol.py manifest
screen --build <z0> --build build-cand.json`.
"""
import argparse
import copy
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUDGET = 9 * 3600 - 6480  # plan section 2: package C's P620 hours, less the 1.80 the count and #2754 used

RECIPE = ('git archive {} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 '
          '--example m34_matrix (tools/guard_protocol.py build, link l0)')


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


P = _load('plan_2279', ROOT / 'research/2279-panel/plan.py')
C = _load('plan_2277', ROOT / 'research/2277-combined/plan.py')
BUILDS = {'z0': ROOT / 'research/2752-baseline/build-z0.json', 'main': HERE / 'build-main.json',
          'cand': HERE / 'build-cand.json'}


def binary(which):
    path = BUILDS[which]
    if not path.exists():
        raise SystemExit(f'plan.py: {path.name} is missing; build that tree first')
    built = json.loads(path.read_text())
    return built['commit'], built['sha256']


def main_build():
    return binary('main')


# job: workers, repetitions, estimate (child wall, s), rows. Estimate: the count's Zeebra attempts,
# about 16 s of process wall a Zeebra attempt over the four heights, two arms.
JOBS = {
    'reproject': ([8, 32], 3, 800, P.AIR),
    # The staged read: `main` and `cand` with `--stages`, two repetitions (attribution only).
    'staged': ([1, 8, 32], 2, 1100, P.AIR),
}
# #2754's A/B on C's manifest: repetitions, estimate s, attempt cap s, groups. Estimate: #2754's
# `ab`, 1300 s for three pairs, scaled to five.
AB = {
    'ab': (5, 2200, 630, [('air', C.walled(C.F4.WIDE_ARGV, 600), [1, 8, 32],
                           [('z0', 'z0', []), ('cand', 'cand', [])], lambda: list(C.F4.AIR))]),
}
ORDER = list(JOBS) + list(AB)


def manifest(name, agent, mode, reps=None):
    if name in AB:
        C.JOBS, C.binary, C.RECIPE = AB, binary, RECIPE
        m = C.manifest(name, agent, mode, None, reps)
        m['context'] = dict(issue=2755, agent=agent, job=f'm49-c-second-{name}')
        return m
    workers, declared, estimate, rows = JOBS[name]
    P.JOBS = {name: P.basis(workers, declared, estimate, {P.Z: rows})}
    P.FINAL = main_build()
    P.WORK = P.JOBS_ROOT / 'work-2755'
    m = P.manifest(name, agent, mode, reps)
    z = next(a for a in m['arms'] if a.get('library') == 'zeebra')
    pick = ((('main', 'main', []), ('main-staged', 'main', ['--stages'])) if name == 'reproject'
            else (('main-staged', 'main', ['--stages']), ('cand-staged', 'cand', ['--stages'])))
    arms = []
    for arm, tree, extra in pick:
        commit, digest = binary(tree)
        a = copy.deepcopy(z)
        a.update(name=arm, commit=commit, sha256=digest, binary=P.stored(digest, arm), argv=z['argv'] + extra)
        a['build']['recipe'] = RECIPE.format(commit)
        arms.append(a)
    m['arms'] = arms
    m['context'] = dict(issue=2755, agent=agent, job=f'm49-c-second-{name}')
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
        est = {**{n: j[2] for n, j in JOBS.items()}, **{n: j[1] for n, j in AB.items()}}
        for name in ORDER:
            print(f'{name}: estimate {est[name]} s')
        total = sum(est.values())
        print(f'declared ({len(ORDER)} jobs): {total} s = {total / 3600:.2f} h, of {BUDGET} s')
        return
    if not a.agent:
        p.error('a job needs --agent')
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions), indent=1))


if __name__ == '__main__':
    main()
