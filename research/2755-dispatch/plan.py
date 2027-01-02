#!/usr/bin/env python3
"""M49 C's second build (#2755): the re-projection on `main` after `G_min`, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py --list

`reproject` reads `main` (`build-main.json`, `main` at `b6d67ae4`, which carries #2754's `G_min`
and #2769's minimization) plain and with `--stages` at AIR heights 1-4 at 8 and 32 workers: the
count's two Zeebra arms (`research/2753-air-count/plan.py`) on today's tree, no Z0 and no grobx.
The count's models then project each remaining hypothesis on `main`'s call (`reproject.py`).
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


def main_build():
    built = json.loads((HERE / 'build-main.json').read_text())
    return built['commit'], built['sha256']


# job: workers, repetitions, estimate (child wall, s), rows. Estimate: the count's Zeebra attempts,
# about 16 s of process wall a Zeebra attempt over the four heights, two arms.
JOBS = {
    'reproject': ([8, 32], 3, 800, P.AIR),
}
ORDER = list(JOBS)


def manifest(name, agent, mode, reps=None):
    workers, declared, estimate, rows = JOBS[name]
    commit, digest = main_build()
    P.JOBS = {name: P.basis(workers, declared, estimate, {P.Z: rows})}
    P.FINAL = (commit, digest)
    P.WORK = P.JOBS_ROOT / 'work-2755'
    m = P.manifest(name, agent, mode, reps)
    z = next(a for a in m['arms'] if a.get('library') == 'zeebra')
    arms = []
    for arm, extra in (('main', []), ('main-staged', ['--stages'])):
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
        for name in ORDER:
            print(f'{name}: estimate {JOBS[name][2]} s')
        total = sum(JOBS[n][2] for n in ORDER)
        print(f'declared ({len(ORDER)} jobs): {total} s = {total / 3600:.2f} h, of {BUDGET} s')
        return
    if not a.agent:
        p.error('a job needs --agent')
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions), indent=1))


if __name__ == '__main__':
    main()
