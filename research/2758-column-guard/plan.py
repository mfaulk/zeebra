#!/usr/bin/env python3
"""#2758: the development A/B of the column-local head guard, declared before any attempt.

    plan.py ab --agent ID > jobs/ab.json

Two binaries, each built by `tools/guard_protocol.py build --layouts 1` from an archive of its
commit: `base`, `main` at 70e1ff98 (#2725 in; build-base.json), and `cand`, the guard's commit
(build-cand.json). Arms:

    h-base, h-cand     held-out bilinear 4x12 at BabyBear, M46's wide command line, 8 and 32 workers
    st-base, st-cand   the same at 32 workers with `--stages`, for the elimination stage's wall

A development read: `cand` / `base`, paired per repetition. Not against Z0 (`v0.13.0`), whose
pinned binary and A/B are #2757's.
"""
import argparse
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STORE = ROOT / 'tools' / 'pinned_store.py'
WIDE = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb',
        '--engine', 'adaptive', '--wall-s', '240', '--live-budget-mb', '68720', '--matrix-side', '100000000',
        '--conversion-mb', '68720', '--conversion-dimension', '40000', '--memory-ceiling', '{rss_bytes}']
HELD = 'babybear/bilinear-4x12-s8014'
RECORD = ('bilinear-4x12-s8014@babybear', '032c3ec83bc1c521c7a01798d4b29d03beec155fe20a509c09058fcb004be157')
# (prefix, workers, staged); per repetition about 2 x (17 + 11 + 11) s.
GROUPS = [('h', [8, 32], False), ('st', [32], True)]
REPETITIONS = 5


def store_path(digest):
    done = subprocess.run([sys.executable, str(STORE), 'get', digest], capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(f'pinned store: {digest[:12]} rc {done.returncode}: {done.stderr.strip()}')
    return done.stdout.strip()


def binary(arm):
    path = HERE / f'build-{arm}.json'
    if not path.exists():
        raise SystemExit(f'plan.py: {path.name} is missing; run guard_protocol.py build --tree {arm} first')
    built = json.loads(path.read_text())
    return built['commit'], built['sha256']


def manifest(agent):
    arms, workers = [], []
    for prefix, group_workers, staged in GROUPS:
        workers += [w for w in group_workers if w not in workers]
        for arm in ('base', 'cand'):
            commit, digest = binary(arm)
            recipe = (f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release '
                      '--locked -j24 --example m34_matrix (tools/guard_protocol.py build)')
            arms.append(dict(name=f'{prefix}-{arm}', library='zeebra', contract='T-GB', configuration='dispatcher',
                             commit=commit, binary=store_path(digest), sha256=digest,
                             build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                                        recipe=recipe),
                             workers=group_workers, instances=[HELD],
                             argv=WIDE + (['--stages'] if staged else [])))
    instances = [dict(name=HELD, params=dict(id=RECORD[0]),
                      inputs=dict(record=dict(path=store_path(RECORD[1]), sha256=RECORD[1])))]
    limits = dict(wall_seconds=270, kill_after_seconds=30, rss_bytes=68719476736, memory_max_bytes=73014444032,
                  live_bytes=None, output_bytes=1073741824, aggregate_wall_seconds=900)
    run = dict(workers=sorted(workers), cpus='8-39', placement='whole-ccd', repetitions=REPETITIONS,
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=1800, limits=limits)
    return dict(schema='bench-job-manifest-v1', mode='dev',
                context=dict(issue=2758, agent=agent, job='m49-s-column-guard-ab'),
                arms=arms, instances=instances, run=run)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', choices=['ab'])
    p.add_argument('--agent', required=True)
    a = p.parse_args()
    print(json.dumps(manifest(a.agent), indent=1))


if __name__ == '__main__':
    main()
