#!/usr/bin/env python3
"""The scalar sequence's adoption read (#1779, m42-s-dependence-stage.md §6): one bench-job manifest.

    s_seq_manifest.py M34_MATRIX COMMIT AGENT WORKERS CPUS TEAMS

Row `pt-poseidon2-rf2-rp3-s1@goldilocks` (D = 16,807, held out), `--task point --stages`, the
basis forced to conventional F4 and the conversion to the Wiedemann route at WORKERS in every
arm, so that the arms differ in the sequence's team alone (TEAMS, e.g. `1,8,16`). The limits are
the discovery tier's; a job with a one-member arm takes a two-hour wall for every arm, since the
one-thread sequence does not fit the tier's 30 minutes.
"""
import hashlib
import os
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / 'tools'))
import campaign_manifest as campaign  # noqa: E402

W = pathlib.Path(os.environ.get('ADOPTION_WORK', '/buildcache/cargo-target/zeebra-1805'))  # holds inputs/
ROW = 'pt-poseidon2-rf2-rp3-s1@goldilocks'
binary, commit, agent, workers, cpus, teams = sys.argv[1:7]
teams = [int(t) for t in teams.split(',')]
m = json.loads(campaign.MANIFEST.read_text())
record = W / 'inputs/goldilocks/pt-poseidon2-rf2-rp3-s1/record.json'


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


flags = campaign.flags(m, 'discovery', 'f4')
limits = dict(campaign.job_limits(m, 'discovery'), kill_after_seconds=60, live_bytes=None,
              output_bytes=1073741824, aggregate_wall_seconds=14400)
if 1 in teams:
    limits['wall_seconds'] = 7200
    flags[flags.index('--wall-s') + 1] = str(7200 - 60)
arms = [dict(
    name=f'team-{team}', commit=commit, binary=binary, sha256=sha(binary), library='zeebra', contract='T-PT1',
    build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
               recipe=f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                      'cargo build --release --locked --example m34_matrix'),
    argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'point',
          '--stages', '--conversion', 'wiedemann', '--wiedemann-workers', str(team)] + flags)
    for team in teams]
print(json.dumps(dict(
    schema='bench-job-manifest-v1', mode='dev',
    context=dict(issue=1779, agent=agent, job=f'm42-adoption-s-sequence-w{workers}'),
    arms=arms,
    instances=[dict(name='goldilocks/pt-poseidon2-rf2-rp3-s1', params=dict(id=ROW),
                    inputs=dict(record=dict(path=str(record), sha256=sha(record))))],
    run=dict(workers=[int(workers)], cpus=cpus, placement='whole-ccd', repetitions=1, interleave='rotate',
             seeds=[0], retries=0, mode_wait_seconds=600, limits=limits)), indent=1))
