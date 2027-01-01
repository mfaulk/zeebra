#!/usr/bin/env python3
"""M49 D (#2772): the pinned paired read of the dense band against Z0, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py --list

Arms, from the pinned store, none with a flag: `z0` is the release link (`l0`) of tag `v0.13.0`
(package A's `research/2752-baseline/build-z0.json`); `cand` is this branch's release link
(`build-cand.json`, `tools/guard_protocol.py build`). Rows, records and command lines are package
A's (`research/2752-baseline/plan.py`, on M45's `research/2277-combined/plan.py`), so each cell is
read as A read Z0. The guard screen is `guard_protocol.py manifest screen`.
"""
import argparse
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUDGET = int(2.06 * 3600)  # D's 3 P620 hours less #2756's 0.44, kept near 2.5 h in all


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


C = _load('plan_2277', ROOT / 'research/2277-combined/plan.py')
P = _load('plan_2279', ROOT / 'research/2279-panel/plan.py')

# Z0's build record is package A's (PR #2764); it is copied here so this read does not depend on
# that branch merging first.
BUILDS = {'z0': HERE / 'build-z0.json', 'cand': HERE / 'build-cand.json'}
PANEL = json.loads((ROOT / 'research/2279-panel/inputs.json').read_text())
MQ14, MINRANK = P.MQ14, P.MINRANK
RECIPE = ('git archive {} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 '
          '--example m34_matrix (tools/guard_protocol.py build, link l0)')
PAIR = [('z0', 'z0', []), ('cand', 'cand', [])]
LONG = C.walled(C.SIG.WIDE_ARGV, 600)  # MQ-14 at one worker takes 228 s on Z0
B8 = C.walled(C.SIG.WIDE_ARGV, 3600)


def binary(which):
    path = BUILDS[which]
    if not path.exists():
        raise SystemExit(f'plan.py: {path.name} is missing; build that tree first')
    built = json.loads(path.read_text())
    return built['commit'], built['sha256']


# job: repetitions, estimate s, attempt cap s, groups. group: (prefix, argv, workers, arms, rows).
# Estimates are process wall from A's Z0 attempts, the candidate taken at Z0's.
JOBS = {
    # D's row at 1 and 8 workers, MinRank at 1 and 8, held-out bilinear 4x12 at 8 and 32: every
    # scored cell with dense lane batches that the admission rule reaches, three pairs a cell.
    'pairs': (3, 2700, 630, [
        ('mq14', LONG, [1, 8], PAIR, lambda: [MQ14]),
        ('minrank', LONG, [1, 8], PAIR, lambda: [MINRANK]),
        ('wide', C.WIDE, [8, 32], PAIR, lambda: [C.BB]),
    ]),
    # Bilinear 8x8 at BabyBear at 32 workers, two pairs (about 0.5 h): S's must-not-regress row.
    'b8x8': (2, 1900, 3630, [('b8', B8, [32], PAIR, lambda: [C.B8])]),
}
ORDER = list(JOBS)


def manifest(name, agent, mode, reps=None):
    C.JOBS, C.binary, C.RECIPE = JOBS, binary, RECIPE
    table = C.rows()
    table.setdefault(MQ14, C.inst(MQ14, PANEL[MQ14]['id'], PANEL[MQ14]['sha256']))
    m = C.manifest(name, agent, mode, None, reps)
    m['context'] = dict(issue=2772, agent=agent, job=f'm49-d-dense-band-{name}')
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
            print(f'{name}: estimate {JOBS[name][1]} s')
        print(f'declared: {sum(j[1] for j in JOBS.values())} s, the guard screen apart, of {BUDGET} s')
        return
    if not a.agent:
        p.error('a job needs --agent')
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions), indent=1))


if __name__ == '__main__':
    main()
