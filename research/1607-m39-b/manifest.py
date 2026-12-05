#!/usr/bin/env python3
"""The bench-job manifest for #1607's band screen (M39 package B, step 1).

    manifest.py --binary BIN --commit SHA --agent ID --traces DIR [--repetitions N] > manifest.json

BIN is `band_screen` built from SHA with `--release`. DIR holds #1606's four full traces
(`research/1606-band-census/census.py trace`); each is checked against
`research/1606-band-census/traces.sha256` before it is named. One instance reads all four in one
process, so every attempt carries a whole reading of the rule; `verdict.py` reads the attempts.
"""
import argparse
import hashlib
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
# Input key -> trace file stem, which is the family name the harness prints.
TRACES = dict(eco='eco-13', katsura='katsura-12', chandrasekhar='gen-chandrasekhar-h-12',
              mq='mq-full-12-s0')


def digests():
    out = {}
    for line in open(HERE.parent / '1606-band-census' / 'traces.sha256'):
        name, _, rest = line.partition(':')
        out[name.strip()] = rest.rsplit('sha256', 1)[1].strip()
    return out


def sha256(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--binary', required=True)
    p.add_argument('--commit', required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--traces', required=True)
    p.add_argument('--repetitions', type=int, default=9)
    a = p.parse_args()
    expected, inputs = digests(), {}
    for key, stem in TRACES.items():
        path = pathlib.Path(a.traces).resolve() / f'{stem}.bandtrace'
        digest = sha256(path)
        if digest != expected[stem]:
            raise SystemExit(f'{path}: sha256 {digest} is not #1606\'s {expected[stem]}')
        inputs[key] = dict(path=str(path), sha256=digest)
    binary = pathlib.Path(a.binary)
    arm = dict(
        name='screen', commit=a.commit, binary=str(binary), sha256=sha256(binary),
        build=dict(profile='release', flags='.cargo/config.toml (x86-64-v3)',
                   recipe=f'git archive {a.commit} | tar -x; cargo build --release '
                          '--example band_screen'),
        argv=['--traces', ','.join(f'{{inputs[{key}]}}' for key in TRACES),
              '--rounds', '31', '--sample-ms', '100'])
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='dev',
        context=dict(issue=1607, agent=a.agent, job='band-screen'),
        arms=[arm],
        instances=[dict(name='m31-band-traces', params={}, inputs=inputs)],
        run=dict(workers=[1], cpus='8-23', repetitions=a.repetitions, interleave='rotate',
                 seeds=[0], retries=0,
                 limits=dict(wall_seconds=900, kill_after_seconds=30, rss_bytes=8589934592,
                             live_bytes=None))), indent=1))


if __name__ == '__main__':
    main()
