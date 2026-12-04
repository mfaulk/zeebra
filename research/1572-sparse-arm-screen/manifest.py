#!/usr/bin/env python3
"""The bench-job manifest for #1572's sparse-arm screen (M38 package S, step 1).

    manifest.py --binary BIN --commit SHA --agent ID [--repetitions N] > manifest.json

BIN is `sparse_arm_screen` built from SHA with `--release --features research-lane-census`. One
instance runs both families in one process, so every attempt carries a whole go-rule reading;
`verdict.py` takes the median over attempts.
"""
import argparse
import hashlib
import json
import pathlib

FAMILIES = 'eco-13,katsura-12'


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--binary', required=True)
    p.add_argument('--commit', required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--repetitions', type=int, default=9)
    a = p.parse_args()
    binary = pathlib.Path(a.binary)
    arm = dict(
        name='screen', commit=a.commit, binary=str(binary),
        sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),
        build=dict(profile='release', flags='.cargo/config.toml (x86-64-v3)',
                   recipe=f'git archive {a.commit} | tar -x; cargo build --release '
                          '--features research-lane-census --example sparse_arm_screen'),
        argv=['--families', '{families}', '--products', '4000000', '--window', '64',
              '--rounds', '31', '--sample-ms', '100'])
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='dev',
        context=dict(issue=1572, agent=a.agent, job='sparse-arm-screen'),
        arms=[arm],
        instances=[dict(name='m31-eco-13-katsura-12', params=dict(families=FAMILIES))],
        run=dict(workers=[1], cpus='8-23', repetitions=a.repetitions, interleave='rotate',
                 seeds=[0], retries=0,
                 limits=dict(wall_seconds=900, kill_after_seconds=30, rss_bytes=8589934592,
                             live_bytes=None))), indent=1))


if __name__ == '__main__':
    main()
