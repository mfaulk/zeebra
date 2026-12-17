#!/usr/bin/env python3
"""The bounded P620 read of #2136 as code: one bench-job manifest per job.

    plan.py JOB --commit C --main BIN --z0 BIN --work DIR --agent ID

JOB is one of `a-rp3`, `b-rp4`, `c-rp4-tier`, `d-rp4-z0` (README.md says what each is for and
what it costs). Every job is publication mode on CPUs 8-39 (32 physical cores, one worker each).
A job has one wall_seconds for all its attempts, so the short R_P = 3 attempts and the long
R_P = 4 attempts are separate jobs.
"""
import argparse
import hashlib
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402
import campaign_record  # noqa: E402

Z0_COMMIT = '9b61b17146f98443ad2b1c0fb4346b9183c4b0ba'
ROWS = {'rp3': 'poseidon2-rf2-rp3-s0@goldilocks', 'rp4': 'poseidon2-rf2-rp4-s0@goldilocks'}
WORKERS, CPUS, KILL_AFTER = 32, '8-39', 60
# R_P = 3 runs 112 s at 32 workers; 900 s is eight times that, and a stop there is a finding.
RP3_WALL_S = 900
RP4_BOUNDED_WALL_S = 7200   # two hours: batch 26 fitted is 386 s, the 25 batches before it ~25 min
SOLVER_MARGIN_S = 480       # the selected tier's own margin (14,400 s wall, 13,920 s solver)
FLAGS = {'shipped': [], 'fit': ['--fit-parallel-workers'],
         'fit-fl': ['--fit-parallel-workers', '--faugere-lachartre']}

# job: (row, tier for the admission flags and the memory ceiling, wall, arms (name, binary, flavor),
#       stage clocks, repetitions, aggregate wall)
JOBS = {
    'a-rp3': ('rp3', 'discovery', RP3_WALL_S,
              [('z0-shipped', 'z0', 'shipped'), ('main-shipped', 'main', 'shipped'),
               ('main-fit', 'main', 'fit'), ('main-fit-fl', 'main', 'fit-fl')],
              False, 3, 3 * 3600),
    'b-rp4': ('rp4', 'selected', RP4_BOUNDED_WALL_S,
              [('main-shipped', 'main', 'shipped'), ('main-fit', 'main', 'fit')],
              True, 1, 2 * (RP4_BOUNDED_WALL_S + KILL_AFTER) + 600),
    'c-rp4-tier': ('rp4', 'selected', 14400, [('main-fit', 'main', 'fit')], True, 1,
                   14400 + KILL_AFTER + 300),
    'd-rp4-z0': ('rp4', 'selected', RP4_BOUNDED_WALL_S, [('z0-shipped', 'z0', 'shipped')], True, 1,
                 RP4_BOUNDED_WALL_S + KILL_AFTER + 300),
}


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', choices=sorted(JOBS))
    for flag in ('--commit', '--main', '--z0', '--agent'):
        p.add_argument(flag, required=True)
    p.add_argument('--work', type=pathlib.Path, required=True)
    a = p.parse_args()
    row_key, tier, wall, arms_spec, stages, reps, aggregate = JOBS[a.job]
    m = json.loads(campaign.MANIFEST.read_text())
    row = next(r for r in m['rows'] if r['id'] == ROWS[row_key])
    campaign_record.head = lambda: a.commit  # the generator is the commit's, not this checkout's
    record = campaign.build(row)
    campaign.check_identity(row, record)
    item = campaign.instance(row, record, a.work / 'inputs' / a.job)
    solver = wall - SOLVER_MARGIN_S if wall > RP3_WALL_S else wall - 30
    flags = 'thin LTO, codegen-units 16 (Cargo.toml)'
    binaries = dict(
        main=(a.main, a.commit,
              f'git archive {a.commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release '
              '--locked -j24 --example m34_matrix'),
        z0=(a.z0, Z0_COMMIT,
            f'M43 package A: git archive {Z0_COMMIT} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build '
            '--release --locked -j24 (research/2145-z0, docs/research/m44-z0.md 1.2); not rebuilt'))
    arms = []
    for name, which, flavor in arms_spec:
        binary, commit, recipe = binaries[which]
        tier_flags = campaign.flags(m, tier, 'adaptive')
        tier_flags[tier_flags.index('--wall-s') + 1] = str(solver)
        argv = (['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb']
                + tier_flags + (['--stages', '--heartbeat', '{heartbeat}'] if stages else [])
                + ['--memory-ceiling', '{rss_bytes}'] + FLAGS[flavor])
        arms.append(dict(name=name, commit=commit, binary=binary, sha256=sha(binary), contract='T-GB',
                         instances=[item['name']], workers=[WORKERS], library='zeebra',
                         configuration=flavor, build=dict(profile='release', flags=flags, recipe=recipe),
                         argv=argv))
    limits = dict(campaign.job_limits(m, tier), wall_seconds=wall, kill_after_seconds=KILL_AFTER,
                  live_bytes=None, aggregate_wall_seconds=aggregate, output_bytes=1 << 30)
    run = dict(workers=[WORKERS], cpus=CPUS, placement='whole-ccd', repetitions=reps, interleave='rotate',
               seeds=[0], retries=0, mode_wait_seconds=3600, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode='publication',
                          context=dict(issue=2136, agent=a.agent, job=f'm44-b-{a.job}'),
                          arms=arms, instances=[item], run=run), indent=1, sort_keys=True))


if __name__ == '__main__':
    main()
