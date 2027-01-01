#!/usr/bin/env python3
"""M49 C (#2753): the AIR chain's count, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py --list

One job, heights 1-4 at 1, 8 and 32 workers, four arms interleaved: `z0` is tag `v0.13.0`'s
release link (`59cf4c56...e2f4`, package A's `build-z0.json` on branch `m49-a-baseline`), the
timing; `main` is `main` at `923d31af` (`build-main.json`), which carries #2749's counters, with no
flag; `main-staged` is the same binary with `--stages`, the stage clocks and work counters, never a
timing; `grobx` is grobx 0.202.2 through the scored driver, whose kept report holds its round lines
and its peak. The Zeebra and grobx arms are M48 I's panel arms (`research/2279-panel/plan.py`), as
package A's `short-air` job read them.
"""
import argparse
import copy
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUDGET = 2 * 3600  # the count's share of C's 9 P620 hours (issue #2753)

Z0 = ('8e34a8d0542903af8c7d6d39fb2be3ebd24477b1',
      '59cf4c56f4f019332539923a232a00023bf90320bca80916dc01a953cee3e2f4')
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


# job: workers, repetitions, estimate (child wall, s), rows. Estimate: package A's AIR attempts,
# about 16 s of process wall a Zeebra attempt over the four heights, three Zeebra arms and grobx.
JOBS = {
    'count': ([1, 8, 32], 3, 2400, P.AIR),
}
ORDER = list(JOBS)


def manifest(name, agent, mode, reps=None):
    workers, declared, estimate, rows = JOBS[name]
    P.JOBS = {name: P.basis(workers, declared, estimate, {P.Z: rows, P.G: rows})}
    P.FINAL = Z0
    P.WORK = P.JOBS_ROOT / 'work-2753'
    m = P.manifest(name, agent, mode, reps)
    z = next(a for a in m['arms'] if a.get('library') == 'zeebra')
    z['name'], z['build']['recipe'] = 'z0', RECIPE.format(Z0[0])
    commit, digest = main_build()
    arms = [z]
    for arm, extra in (('main', []), ('main-staged', ['--stages'])):
        a = copy.deepcopy(z)
        a.update(name=arm, commit=commit, sha256=digest, binary=P.stored(digest, arm), argv=z['argv'] + extra)
        a['build']['recipe'] = RECIPE.format(commit)
        arms.append(a)
    arms += [a for a in m['arms'] if a.get('library') != 'zeebra']
    m['arms'] = arms
    m['context'] = dict(issue=2753, agent=agent, job=f'm49-c-air-{name}')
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
            print(f'{name}: estimate {JOBS[name][2]} s')
        total = sum(JOBS[n][2] for n in ORDER)
        print(f'declared ({len(ORDER)} jobs): {total} s = {total / 3600:.2f} h, of {BUDGET} s')
        return
    if not a.agent:
        p.error('a job needs --agent')
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions), indent=1))


if __name__ == '__main__':
    main()
