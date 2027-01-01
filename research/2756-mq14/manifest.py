#!/usr/bin/env python3
"""Write the #2756 dev jobs on MQ-14 at BabyBear, at 1 and 8 workers, one read a cell.

`route`: the default route, plain and staged, and the forced signature engine staged.
`band`: the forced signature engine staged, as shipped and with every lane batch in the four-row
band (`--band-min-sparse 0`), rotated."""

import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from research_records import sha256_file  # noqa: E402

RECORD = ('/buildcache/bench-jobs/pinned/sha256/d6d716668f7f0af5e3d3484fba7545977c89f1cb74b4af4501127ccc1a8900d6/'
          'babybear__mq-full-14-s0.record.json')
# M48 I's panel argv (research/2279-panel/plan.py, `zeebra_arm`), engine replaced per arm.
LIMITS = ['--wall-s', '1740', '--live-budget-mb', '68720', '--matrix-side', '100000000', '--conversion-mb', '68720',
          '--conversion-dimension', '40000', '--memory-ceiling', '{rss_bytes}']
JOBS = {
    'route': {'plain': ['adaptive'], 'staged': ['adaptive', '--stages'], 'sig-staged': ['sig', '--stages']},
    'band': {'sig-staged': ['sig', '--stages'], 'sig-band0': ['sig', '--stages', '--band-min-sparse', '0']},
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path, help='m34_matrix built with --features research-sigf4')
    parser.add_argument('--commit', required=True)
    parser.add_argument('--agent', required=True)
    parser.add_argument('--job', choices=JOBS, default='route')
    parser.add_argument('--repetitions', type=int, default=1)
    parser.add_argument('--label', help='job label suffix, default the job name')
    args = parser.parse_args()
    binary = str(args.binary.resolve())
    arms = []
    for name, engine in JOBS[args.job].items():
        arms.append(dict(
            name=name, commit=args.commit, binary=binary, sha256=sha256_file(args.binary), library='zeebra',
            build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                       recipe=f'git archive {args.commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build '
                              '--release --locked -j24 --features research-sigf4 --example m34_matrix'),
            argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb',
                  '--engine', *engine, *LIMITS]))
    manifest = {
        'schema': 'bench-job-manifest-v1', 'mode': 'dev',
        'context': {'issue': 2756, 'agent': args.agent, 'job': f'm49-d-mq14-{args.label or args.job}'},
        'arms': arms,
        'instances': [{'name': 'babybear/mq-full-14-s0', 'params': {'id': 'mq-full-14-s0@babybear'},
                       'inputs': {'record': {'path': RECORD, 'sha256': Path(RECORD).parent.name}}}],
        'run': {'workers': [1, 8], 'cpus': '8-23', 'placement': 'whole-ccd', 'repetitions': args.repetitions,
                'interleave': 'rotate', 'seeds': [0], 'retries': 0,
                'limits': {'wall_seconds': 2070, 'kill_after_seconds': 60, 'rss_bytes': 68719476736,
                           'live_bytes': None, 'aggregate_wall_seconds': 3600}},
    }
    print(json.dumps(manifest, indent=1))


if __name__ == '__main__':
    main()
