#!/usr/bin/env python3
"""M48 N (#2630): the one job, declared before any attempt.

    plan.py --agent ID [--mode publication|dev] > jobs/probe.json

One binary, the `m34_matrix` of tag `v0.12.0` (M48's Z0) from the pinned store, no flag. Two arms
at 32 workers, one attempt each, both with `--stages --heartbeat`:

- `b8` runs bilinear 8x8 at BabyBear to completion on M46's scored line (#2460 `scored-b8bb`), for
  the per-batch rates of the 0.12.0 tree that the model needs and that no committed record holds.
- `b9` runs bilinear 9x9 at BabyBear on M44's selected-tier line (#2137 `9x9`) under a 1,500 s
  wall: the probe. The engine has no stop-at-degree flag, so the wall is the stop; the reply's
  per-batch list carries every batch through degree 9 and the open degree-10 batch. M44 finished
  degree 9 at 760 s, so 1,500 s leaves twice that.
"""
import argparse
import json

GIB = 1 << 30
PIN = '/buildcache/bench-jobs/pinned/sha256'
BIN_SHA = 'a4b53f905b4ed8bc9d53fcca1ea6c62343de1758d41ba101945d6bb67dcae387'
COMMIT = '8c8b6836a0e582c626f75b365193806cadbd0fe6'
RECORDS = {
    'babybear/bilinear-8x8-s1': ('bilinear-8x8-s1@babybear', 'ee00d7f2cfbffbf70d7007301ba088dc48902c341a748db96f9ab5761412bc91',
                                 'babybear__bilinear-8x8-s1.record.json'),
    'babybear/bilinear-9x9-s1': ('bilinear-9x9-s1@babybear', 'eae90fb752d12fd649aa34c42d8eaabf2f963323760d688b2ce08a2bfdaa61d9',
                                 'babybear__bilinear-9x9-s1.record.json'),
}
COMMON = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb',
          '--engine', 'adaptive']
# #2460 scored-b8bb's line, its 64 GiB ceiling written out so the job's larger limit does not reach it.
B8 = COMMON + ['--wall-s', '3600', '--live-budget-mb', '68720', '--matrix-side', '100000000', '--conversion-mb', '68720',
               '--conversion-dimension', '40000', '--memory-ceiling', str(64 * GIB), '--stages', '--heartbeat', '{heartbeat}']
# #2137 9x9's selected-tier line, the wall cut to the probe's.
B9 = COMMON + ['--wall-s', '1500', '--live-budget-mb', '274878', '--matrix-side', '100000000', '--conversion-mb', '274878',
               '--conversion-dimension', '40000', '--stages', '--heartbeat', '{heartbeat}', '--memory-ceiling', '{rss_bytes}']
RECIPE = ('git archive 8c8b6836a0e582c626f75b365193806cadbd0fe6 | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 '
          '--example m34_matrix (M48 Z0, tag v0.12.0, research/2457-second-lane/build.sh); from the pinned store, not rebuilt')


def arm(name, argv, instance):
    return dict(name=name, library='zeebra', contract='T-GB', configuration='dispatcher', commit=COMMIT,
                binary=f'{PIN}/{BIN_SHA}/m34_matrix', sha256=BIN_SHA,
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)', recipe=RECIPE),
                workers=[32], instances=[instance], argv=argv)


def manifest(agent, mode):
    instances = [dict(name=n, params=dict(id=i), inputs=dict(record=dict(path=f'{PIN}/{s}/{f}', sha256=s)))
                 for n, (i, s, f) in RECORDS.items()]
    return {
        'schema': 'bench-job-manifest-v1', 'mode': mode,
        'context': dict(issue=2630, agent=agent, job='m48-n-9x9-probe'),
        'arms': [arm('b8', B8, 'babybear/bilinear-8x8-s1'), arm('b9', B9, 'babybear/bilinear-9x9-s1')],
        'instances': instances,
        'run': dict(workers=[32], cpus='8-39', placement='whole-ccd', repetitions=1, interleave='rotate', seeds=[0],
                    retries=0, mode_wait_seconds=3600,
                    limits=dict(wall_seconds=3630, kill_after_seconds=60, rss_bytes=256 * GIB,
                                memory_max_bytes=272 * GIB, live_bytes=None, output_bytes=1 << 30,
                                # 8x8 about 490 s, the probe 1,500 s, plus one full cap (#1856).
                                aggregate_wall_seconds=2000 + 3690)),
    }


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--agent', required=True)
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    print(json.dumps(manifest(a.agent, a.mode), indent=1))


if __name__ == '__main__':
    main()
