#!/usr/bin/env python3
"""#2457's scored read: Z0 against the final tree, declared before any attempt.

    scored.py JOB --session 1|2 --agent ID > jobs/scored-JOB-sN.json
    scored.py --list

Two arms with no flag, interleaved in pairs (`interleave: rotate`), publication mode, CPUs 8-39:
`z0`, the `m34_matrix` of tag `v0.11.0` from the pinned store, and `final`, the commit in
`build-final.json` (`build.sh COMMIT final`). Rows, records and command lines are the ones Z0 was
read with (#2456): the held-out 4x12 row on #2277's wide line, bilinear 8x8 at BabyBear on its
`b8x8` line, and at Goldilocks on #2278's selected-tier line, copied here. A 32-worker cell is read
in two sessions on different days; the session is in the job's name and sets the pairs.
"""
import argparse
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]

spec = importlib.util.spec_from_file_location('plan_2277', ROOT / 'research/2277-combined/plan.py')
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)

Z0 = ('4d6333aef628e448ea94102e3d7349cbfdd85b01', '13aef68bbaa3bf997c985d1891aa9bd98f4e4e011f7ea18ae872030d4c0c441b')
RECIPE = ('git archive {} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 '
          '--example m34_matrix (research/2457-second-lane/build.sh; Z0: research/2456-baseline/build.sh)')
ARMS = [('z0', 'z0', []), ('final', 'final', [])]
GL8 = 'goldilocks/bilinear-8x8-s1'
GL8_RECORD = '9205878ed134e58f351aa121e03fdea36230bd2db046c92d46020f79254dca8e'
GIB = 1 << 30
SELECTED = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb',
            '--engine', 'adaptive', '--wall-s', '13920', '--live-budget-mb', '274878', '--matrix-side', '100000000',
            '--conversion-mb', '274878', '--conversion-dimension', '40000', '--stages', '--heartbeat', '{heartbeat}',
            '--memory-ceiling', '{rss_bytes}']
SELECTED_LIMITS = dict(wall_seconds=14400, kill_after_seconds=60, rss_bytes=256 * GIB, memory_max_bytes=272 * GIB)
# job: pairs by session, seconds of child wall a pair, attempt cap s, group.
# A pair is Z0's call and the dev read's ratio of it (`dev-ab.md`), with the record loads.
JOBS = {
    # 8 and 32 workers: (17.0 + 11.5) s at Z0, about 0.93 of that on the lane, and four loads.
    'h412': ({1: 9, 2: 9}, 100, 270, ('wide', C.WIDE, [8, 32], ARMS, lambda: [C.BB])),
    # 817 s at Z0 and about 510 s on the lane.
    'b8bb': ({1: 5, 2: 5}, 1350, 3630, ('b8', C.walled(C.SIG.WIDE_ARGV, 3600), [32], ARMS, lambda: [C.B8])),
    # 2,674 s at Z0 and, at the BabyBear ratio, about 1,700 s on the lane. Three pairs a session
    # on the refrozen tree (#2460): six in all, the five-pair rule's count with one to spare.
    'b8gl': ({1: 3, 2: 3}, 4500, 14400, ('g8', SELECTED, [32], ARMS, lambda: [GL8])),
}
ORDER = ['h412', 'b8bb', 'b8gl']


def binary(which):
    if which == 'z0':
        return Z0
    path = HERE / 'build-final.json'
    if not path.exists():
        raise SystemExit('scored.py: build-final.json is missing; run build.sh <commit> final first')
    built = json.loads(path.read_text())
    return built['commit'], built['sha256']


def estimate(name, session):
    pairs, per_pair, _, _ = JOBS[name]
    return pairs[session] * per_pair


def manifest(name, session, agent):
    pairs, _, cap, group = JOBS[name]
    C.JOBS = {name: (pairs[session], estimate(name, session), cap, [group])}
    C.binary, C.RECIPE = binary, RECIPE
    C.rows().setdefault(GL8, C.inst(GL8, 'bilinear-8x8-s1@goldilocks', GL8_RECORD))
    m = C.manifest(name, agent, 'publication')
    m['context'] = dict(issue=2457, agent=agent, job=f'm46-c-scored-{name}-s{session}')
    if name == 'b8gl':
        limits = m['run']['limits']
        limits.update(SELECTED_LIMITS)
        limits['aggregate_wall_seconds'] = estimate(name, session) + limits['wall_seconds'] + limits['kill_after_seconds']
        m['run']['mode_wait_seconds'] = 3600
    return m


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=ORDER)
    p.add_argument('--list', action='store_true')
    p.add_argument('--session', type=int, choices=(1, 2))
    p.add_argument('--agent')
    a = p.parse_args()
    if a.list or not a.job:
        for session in (1, 2):
            for name in ORDER:
                pairs, _, cap, group = JOBS[name]
                seconds = estimate(name, session)
                print(f'session {session} {name}: {pairs[session]} pairs at {group[2]}, estimate {seconds} s '
                      f'({seconds / 3600:.2f} h), attempt cap {cap} s')
            total = sum(estimate(n, session) for n in ORDER)
            print(f'session {session}: {total} s ({total / 3600:.2f} h)')
        return
    if not a.session or not a.agent:
        p.error('a job needs --session and --agent')
    print(json.dumps(manifest(a.job, a.session, a.agent), indent=1))


if __name__ == '__main__':
    main()
