#!/usr/bin/env python3
"""M46 I, the integration read (#2460): the jobs this directory adds, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] [--rows ROW:WORKERS,...] > jobs/JOB.json
    plan.py --list

Arms, all from the pinned store and none with a flag: `z0` is the `m34_matrix` of tag `v0.11.0`
(`4d6333ae`); `final` is the final tree's (`research/2457-second-lane/build-final.json`); `base`
and `probe` are `main` before the freeze and that commit with draft #2517 rebased onto it
(`build-base.json`, `build-probe.json`). Guard rows, command lines and limits are #2277's
(`research/2277-combined/plan.py`); the comparand arms are M45's panel's
(`research/2279-panel/jobs/air-c84b5f7b51ff.json`), by hash. Nothing is generated here.

The other jobs of the read keep their own scripts: the scored cells of C are
`research/2457-second-lane/scored.py` (`h412`, `b8bb`, `b8gl`), and the AIR chain's basis against
Z0 is `research/1916-wide-ring/pinned_manifest.py`.
"""
import argparse
import copy
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STORE = '/buildcache/bench-jobs/pinned/sha256/'

spec = importlib.util.spec_from_file_location('plan_2277', ROOT / 'research/2277-combined/plan.py')
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)

Z0 = ('4d6333aef628e448ea94102e3d7349cbfdd85b01', '13aef68bbaa3bf997c985d1891aa9bd98f4e4e011f7ea18ae872030d4c0c441b')
RECIPE = ('git archive {} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 '
          '--example m34_matrix (research/2457-second-lane/build.sh; Z0: research/2456-baseline/build.sh)')
Z0_FINAL = [('z0', 'z0', []), ('final', 'final', [])]
# The draft's own command line and records (job `054700c0cdbd`), at the worker count it read.
PROBE_ARGV = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'point',
              '--engine', 'adaptive', '--wall-s', '300', '--memory-ceiling', '{rss_bytes}']
PROBE_ROWS = [
    ('babybear/katsura-12', 'katsura-12@babybear',
     '570c82259c45783e81f8f6166bbaf49f3ca95be9b8dca0b294416eb8c3f9bed3/babybear__katsura-12.record.record.json'),
    ('m31/katsura-7', 'katsura-7@m31',
     '725b0c191c4e8ffacd1ae2045130dcb38c3256c2acb5af80d05ec77f6859c752/m31__katsura-7.record.json'),
    ('babybear/poseidon2-air-chain-1', 'poseidon2-air-chain-1@babybear',
     'eb421da82beeb02b4dad399b06780084c0331201345abb2c8c3bfdbbca48426c/babybear__poseidon2-air-chain-1.record.json'),
    ('babybear/poseidon2-air-chain-2', 'poseidon2-air-chain-2@babybear',
     '33fcca7ff98087a8a369819591fc8ff3ba0c900242d1b5299cae6448e461972b/babybear__poseidon2-air-chain-2.record.json'),
]
AIR_RECORDS = dict((name, (row_id, path)) for name, row_id, path in PROBE_ROWS[2:])
AIR_RECORDS.update({
    'babybear/poseidon2-air-chain-3': (
        'poseidon2-air-chain-3@babybear',
        'a3a9e55538464dcd2464278b4d0d37d9b33a3e1b42adc095d48b9c9a593f62a4/babybear__poseidon2-air-chain-3.record.record.json'),
    'babybear/poseidon2-air-chain-4': (
        'poseidon2-air-chain-4@babybear',
        'ff281b7a3bb714459ae3f04062df6462d8a26b6de00ef750bed889bc8f721011/babybear__poseidon2-air-chain-4.record.record.json'),
})
PANEL_AIR = ROOT / 'research/2279-panel/jobs/air-c84b5f7b51ff.json'
WORK = '/buildcache/bench-jobs/work-2460'


def binary(which):
    if which == 'z0':
        return Z0
    path = (ROOT / 'research/2457-second-lane/build-final.json') if which == 'final' else HERE / f'build-{which}.json'
    if not path.exists():
        raise SystemExit(f'plan.py: {path.name} is missing; build that arm first')
    built = json.loads(path.read_text())
    return built['commit'], built['sha256']


# job: repetitions, estimate s, attempt cap s, groups. group: (prefix, argv, workers, arms, rows).
# The guard estimates are #2456's `guards` (1,293 s for one arm at three counts) for two arms.
JOBS = {
    # M40's 24 guard rows at 1, 8 and 32 workers, three pairs a cell. Gate 1.02 of Z0.
    'guards': (3, 3000, 330, [('guard', C.GUARD, [1, 8, 32], Z0_FINAL, C.guard_rows)]),
    # The second session of the 32-worker guard cells, on a day after the first.
    'guards-s2': (3, 1100, 330, [('guard', C.GUARD, [32], Z0_FINAL, C.guard_rows)]),
    # Added after `guards` was scored. One re-read of the five cells that had an attempt flagged
    # (four on the bench clock, one on a busy SMT sibling), three more pairs each: `--rows`.
    'guards-reread': (3, 200, 330, [('guard', C.GUARD, [1, 8, 32], Z0_FINAL, lambda: [])]),
    # Added after `guards` was scored: the four cells above 1.015 of Z0 on three pairs
    # (`katsura-12@babybear` at 8 workers reads 1.021 [1.016, 1.026]), six more pairs each, as
    # #2281's `guards-near` did: `--rows`.
    'guards-near': (6, 600, 330, [('guard', C.GUARD, [1, 8, 32], Z0_FINAL, lambda: [])]),
}
EXTRA = {
    'probe': (9, 300, 330), 'air-comparands': (3, 900, 2070),
    # Added after `probe` was scored: Katsura-7's call is 5 ms and its nine pairs read
    # 0.987 [0.910, 1.052], an interval that reaches past 1.02. The same row alone, 45 more pairs.
    'probe-k7': (45, 60, 330),
}
ORDER = ['probe', 'probe-k7', 'guards', 'air-comparands', 'guards-reread', 'guards-near', 'guards-s2']


def zeebra_arm(name, which, argv):
    commit, digest = binary(which)
    return dict(name=name, library='zeebra', contract='T-GB', configuration='dispatcher', commit=commit,
                binary=STORE + digest + '/m34_matrix', sha256=digest,
                build=dict(C.SIG.BUILD, recipe=RECIPE.format(commit)), argv=argv)


def instance(name, row_id, path):
    return dict(name=name, params=dict(id=row_id),
                inputs=dict(record=dict(path=STORE + path, sha256=path.split('/')[0])))


def probe(agent, mode, reps, name='probe'):
    """#2339's decision: `main` against `main` with #2517, the draft's rows at 8 workers."""
    declared, estimate, cap = EXTRA[name]
    rows = PROBE_ROWS if name == 'probe' else [r for r in PROBE_ROWS if r[0] == 'm31/katsura-7']
    limits = dict(wall_seconds=cap, kill_after_seconds=30, rss_bytes=68719476736, memory_max_bytes=73014444032,
                  live_bytes=None, output_bytes=1073741824, aggregate_wall_seconds=estimate + cap + 30)
    return dict(schema='bench-job-manifest-v1', mode=mode,
                context=dict(issue=2339, agent=agent, job=f'm46-i-{name}-decision'),
                arms=[zeebra_arm('probe-base', 'base', PROBE_ARGV), zeebra_arm('probe-cand', 'probe', PROBE_ARGV)],
                instances=[instance(*row) for row in rows],
                run=dict(workers=[8], cpus='8-39', placement='whole-ccd', repetitions=reps or declared,
                         interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=1800, limits=limits))


def air_comparands(agent, mode, reps):
    """The final tree beside grobx and msolve as it ships on the AIR chain's basis, 8 workers."""
    declared, estimate, cap = EXTRA['air-comparands']
    panel = json.loads(PANEL_AIR.read_text())
    by_name = {a['name']: a for a in panel['arms']}
    arms = [zeebra_arm('airc-final', 'final', by_name['zeebra']['argv'])]
    for name in ('grobx', 'msolve'):
        arm = copy.deepcopy(by_name[name])
        arm.pop('instances', None)
        arm['name'] = f'airc-{name}'  # `<group>-<arm>`, as every other job here
        at = arm['argv'].index('--work-dir') + 1
        arm['argv'][at] = f'{WORK}/kept/air/{name}/{{instance}}-{{workers}}-{{rep}}'
        arms.append(arm)
    limits = dict(panel['run']['limits'], aggregate_wall_seconds=estimate + cap + 60)
    return dict(schema='bench-job-manifest-v1', mode=mode,
                context=dict(issue=2460, agent=agent, job='m46-i-air-comparands'),
                arms=arms, instances=[instance(n, *v) for n, v in AIR_RECORDS.items()],
                run=dict(panel['run'], workers=[8], repetitions=reps or declared, limits=limits))


def manifest(name, agent, mode, reps=None, cells=None):
    if name in ('probe', 'probe-k7'):
        return probe(agent, mode, reps, name)
    if name == 'air-comparands':
        return air_comparands(agent, mode, reps)
    if cells is not None:
        declared, estimate, cap, groups = JOBS[name]
        by = {}
        for row, workers in cells:
            by.setdefault(workers, []).append(row)
        # One job cannot give a row two worker sets, so a count is a group: `guard<N>-z0`, `guard<N>-final`.
        JOBS[name] = (declared, estimate, cap, [(f'guard{w}', C.GUARD, [w], Z0_FINAL, lambda rows=rows: rows)
                                                for w, rows in sorted(by.items())])
    C.JOBS, C.binary, C.RECIPE = JOBS, binary, RECIPE
    m = C.manifest(name, agent, mode, None, reps)
    m['context'] = dict(issue=2460, agent=agent, job=f'm46-i-{name}')
    return m


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=ORDER)
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    p.add_argument('--repetitions', type=int, help='in place of the declared count: a cut, recorded in the README')
    p.add_argument('--rows', help='guards-reread and guards-near: comma-separated ROW:WORKERS cells')
    a = p.parse_args()
    if a.list or not a.job:
        for name in ORDER:
            if name in EXTRA:
                reps, estimate, cap = EXTRA[name]
                print(f'{name}: {reps} repetitions, estimate {estimate} s ({estimate / 3600:.2f} h), attempt cap {cap} s')
                continue
            reps, estimate, cap, groups = JOBS[name]
            print(f'{name}: {reps} repetitions, estimate {estimate} s ({estimate / 3600:.2f} h), attempt cap {cap} s; '
                  + '; '.join(f"{g[0]}: {', '.join(x[0] for x in g[3])} on {len(g[4]())} rows at {g[2]}"
                              for g in groups))
        return
    if not a.agent:
        p.error('a job needs --agent')
    cells = [(c.rsplit(':', 1)[0], int(c.rsplit(':', 1)[1])) for c in a.rows.split(',')] if a.rows else None
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions, cells), indent=1))


if __name__ == '__main__':
    main()
