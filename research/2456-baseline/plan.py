#!/usr/bin/env python3
"""M46 A, the baseline cells (#2456): every job, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] [--rows ROW:WORKERS,...] > jobs/JOB.json
    plan.py --list

One arm, `z0`: the `m34_matrix` of tag `v0.11.0` (`build-z0.json`), from the pinned store, with no
flag. Rows, records and command lines are M45's: the guard rows, the held-out bilinear 4x12 seed
and the AIR chain from #2277 (`research/2277-combined/plan.py`), bilinear 8x8 at BabyBear from its
`b8x8` job and at Goldilocks from #2278's `z-bilinear` job. Nothing is generated here.
"""
import argparse
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUDGET = 14400  # 4.0 h of child wall for these jobs and #2439's three together
SECOND_SESSION = 4700  # #2439's declared estimates (research/2439-panel-second-session/plan.py)

spec = importlib.util.spec_from_file_location('plan_2277', ROOT / 'research/2277-combined/plan.py')
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)

RECIPE = ('git archive {} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 '
          '--example m34_matrix (research/2456-baseline/build.sh, the recipe of research/2161-integration/build.sh)')
Z0 = [('z0', 'z0', [])]
GL8 = 'goldilocks/bilinear-8x8-s1'
GL8_RECORD = '9205878ed134e58f351aa121e03fdea36230bd2db046c92d46020f79254dca8e'  # the record #2278 read
GIB = 1 << 30
# #2278's selected-tier line for the Goldilocks row (`z-bilinear`), which read 2,691 s and 33.5 GiB.
SELECTED = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb',
            '--engine', 'adaptive', '--wall-s', '13920', '--live-budget-mb', '274878', '--matrix-side', '100000000',
            '--conversion-mb', '274878', '--conversion-dimension', '40000', '--stages', '--heartbeat', '{heartbeat}',
            '--memory-ceiling', '{rss_bytes}']
SELECTED_LIMITS = dict(wall_seconds=14400, kill_after_seconds=60, rss_bytes=256 * GIB, memory_max_bytes=272 * GIB)


def binary(which):
    built = json.loads((HERE / 'build-z0.json').read_text())
    return built['commit'], built['sha256']


# job: repetitions, estimate s, attempt cap s, groups. group: (prefix, argv, workers, arms, rows).
# Estimates are child wall from M45's ledgers (research/2277-combined/tables.md section 0), halved
# where that job ran two arms.
JOBS = {
    # M40's 24 guard rows at 1, 8 and 32 workers, three attempts a cell (#2277 `guards`: 2,763 s, two arms).
    'guards': (3, 1500, 330, [('guard', C.GUARD, [1, 8, 32], Z0, C.guard_rows)]),
    # The held-out bilinear 4x12 row, nine attempts at 8 and 32 (#2277 `confirm-4x12`: 757 s, two arms).
    'h412': (9, 450, 270, [('wide', C.WIDE, [8, 32], Z0, lambda: [C.BB])]),
    # The AIR chain's basis at heights 1-4, 8 workers (#2279: 0.6, 2.6, 5.2 and 11.3 s a call, and
    # the load of a 0.1-1.9 GB record outside it).
    'air': (3, 450, 630, [('air', C.walled(C.F4.WIDE_ARGV, 600), [8], Z0, lambda: list(C.F4.AIR))]),
    # Bilinear 8x8 at BabyBear, 32 workers, #2277's `b8x8` line (811 s on the M45 candidate).
    'b8x8-bb': (2, 1700, 3630, [('b8', C.walled(C.SIG.WIDE_ARGV, 3600), [32], Z0, lambda: [C.B8])]),
    # Bilinear 8x8 at Goldilocks, 32 workers, #2278's selected-tier line (2,691 s on the M45 final tree).
    'b8x8-gl': (1, 2800, 14400, [('b8', SELECTED, [32], Z0, lambda: [GL8])]),
    # Added after `guards` ran: one more attempt of every guard cell that had an attempt flagged.
    # The cells are named at submission (`--rows`), one arm a worker count (`guard-z0w<N>`).
    'guards-reread': (1, 60, 330, []),
    # Added on the second day: another session's unpinned run overlapped attempts 0-5 of `guards`.
    # Two of those cells were already re-read; one more attempt of the other four (`--rows`).
    'guards-overlap': (1, 30, 330, []),
}
ORDER = ['guards', 'h412', 'air', 'b8x8-bb', 'b8x8-gl', 'guards-reread', 'guards-overlap']


def manifest(name, agent, mode, reps=None, cells=None):
    if cells is not None:
        declared, estimate, cap, _ = JOBS[name]
        by = {}
        for row, workers in cells:
            by.setdefault(workers, []).append(row)
        JOBS[name] = (declared, estimate, cap, [('guard', C.GUARD, [w], [(f'z0w{w}', 'z0', [])], lambda rows=rows: rows)
                                                for w, rows in sorted(by.items())])
    C.JOBS, C.binary, C.RECIPE = JOBS, binary, RECIPE
    C.rows().setdefault(GL8, C.inst(GL8, 'bilinear-8x8-s1@goldilocks', GL8_RECORD))
    m = C.manifest(name, agent, mode, None, reps)
    m['context'] = dict(issue=2456, agent=agent, job=f'm46-a-{name}')
    if name == 'b8x8-gl':
        limits = m['run']['limits']
        limits.update(SELECTED_LIMITS)
        limits['aggregate_wall_seconds'] = JOBS[name][1] + limits['wall_seconds'] + limits['kill_after_seconds']
        m['run']['mode_wait_seconds'] = 3600
    return m


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=ORDER)
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    p.add_argument('--repetitions', type=int, help='in place of the declared count: a cut, recorded in the README')
    p.add_argument('--rows', help='guards-reread and guards-overlap: comma-separated ROW:WORKERS cells')
    a = p.parse_args()
    if a.list or not a.job:
        for name in ORDER:
            reps, estimate, cap, groups = JOBS[name]
            print(f'{name}: {reps} repetitions, estimate {estimate} s ({estimate / 3600:.2f} h), attempt cap {cap} s; '
                  + '; '.join(f"{g[0]}: {', '.join(x[0] for x in g[3])} on {len(g[4]())} rows at {g[2]}"
                              for g in groups))
        total = sum(JOBS[n][1] for n in ORDER)
        print(f'the baseline: {total} s; with #2439 ({SECOND_SESSION} s): {total + SECOND_SESSION} s of {BUDGET} s')
        return
    cells = [(c.rsplit(':', 1)[0], int(c.rsplit(':', 1)[1])) for c in a.rows.split(',')] if a.rows else None
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions, cells), indent=1))


if __name__ == '__main__':
    main()
