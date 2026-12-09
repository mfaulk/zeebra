#!/usr/bin/env python3
"""Write the inputs and a bench-job manifest for the conversion ladder and the point rows (#1452).

    manifest.py JOB --commit C --bin DIR --matrix BIN --inputs DIR --agent ID --budget-s N

`--matrix` is `m34_matrix` built with `--release --features research-sigf4`; `--bin` holds the
generator examples (`sig_f4_study`, `m33_qualify`). Every arm is the dispatcher
(`--engine adaptive --stages`) under the discovery tier's explicit limits, in publication mode
on CPUs 8-23, one attempt a cell.

- `ladder`: `T-GB-conv` on Katsura-13 and 14 at 16 workers (quotient dimension 4,096 and 8,192).
- `ladder-15`: Katsura-15 (16,384), entered only if 14 completed with the headroom #1452 asks.
- `workers`: Katsura-13 and 14 at 1 and 4 workers with the tier's ceiling also stated: what the
  conversion's memory and time do with the worker count, and a typed stop where it outgrows it.
- `selected-14`, `selected-14-8`: Katsura-14 under the selected tier (4 hours, 256 GiB), ceiling
  stated, at 16 and at 8 workers.
- `points`: `T-PT1` on the permutation rows at 1, 8 and 16 workers, and `T-GB-conv` on
  Feistel-MiMC at 8 and 9 rounds at 16 workers.
"""
import argparse
import importlib.util
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402

_spec = importlib.util.spec_from_file_location('z0_stage', HERE.parent / '1732-z0' / 'manifest.py')
stage = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(stage)

TIER = 'discovery'
# job: ((contract, workers, row ids), ...)
JOBS = {
    'ladder': (('T-GB-conv', [16], ('conv-katsura-13@wide64', 'conv-katsura-14@wide64')),),
    'ladder-15': (('T-GB-conv', [16], ('conv-katsura-15@wide64',)),),
    'workers': (('T-GB-conv', [1, 4], ('conv-katsura-13@wide64', 'conv-katsura-14@wide64')),),
    'selected-14': (('T-GB-conv', [16], ('conv-katsura-14@wide64',)),),
    'selected-14-8': (('T-GB-conv', [8], ('conv-katsura-14@wide64',)),),
    'points': (
        ('T-PT1', [1, 8, 16], ('pt-feistel-mimc-r3@w59', 'pt-poseidon2-rf2-rp2-s0@goldilocks',
                               'pt-poseidon2-rf2-rp2-s0@koalabear',
                               'pt-poseidon2-rf2-rp2-s1@koalabear')),
        ('T-PT1', [16], ('pt-poseidon2-rf2-rp3-s0@goldilocks',)),
        ('T-GB-conv', [16], ('feistel-mimc-r8@w59', 'feistel-mimc-r9@w59')),
    ),
}


def arm(index, a, m, tier, contract, workers, names, extra):
    return dict(name=f'zeebra-{stage.TASKS[contract]}-{index}', commit=a.commit, binary=a.matrix,
                sha256=stage.sha(a.matrix), contract=contract, instances=names, workers=workers,
                library='zeebra',
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=f'git archive {a.commit} | tar -x; RUSTC_WRAPPER="" '
                                  'CARGO_INCREMENTAL=0 cargo build --release --locked '
                                  '--features research-sigf4 --example m34_matrix'),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                      '--task', stage.TASKS[contract], '--stages']
                + campaign.flags(m, tier, 'adaptive') + extra)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', choices=sorted(JOBS))
    for flag in ('--commit', '--bin', '--matrix', '--agent'):
        p.add_argument(flag, required=True)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    p.add_argument('--budget-s', type=int, required=True)
    a = p.parse_args()
    m = json.loads(campaign.MANIFEST.read_text())
    rows = {r['id']: r for r in m['rows']}
    tier = 'selected' if a.job.startswith('selected') else TIER
    instances, arms, counts = [], [], set()
    for index, (contract, workers, ids) in enumerate(JOBS[a.job]):
        names = []
        for rid in ids:
            record = campaign.build(rows[rid], a.bin, None, None)
            campaign.check_identity(rows[rid], record)
            instances.append(stage.instance(rows[rid], record, a.inputs))
            names.append(stage.name(rows[rid]))
        # With the ceiling stated the conversion reads the resident size at its safe points, so
        # a row that outgrows the tier stops with the stage named and is not killed by the guard.
        stated = a.job == 'workers' or a.job.startswith('selected')
        extra = ['--memory-ceiling', '{rss_bytes}'] if stated else []
        arms.append(arm(index, a, m, tier, contract, workers, names, extra))
        counts.update(workers)
    limits = dict(campaign.job_limits(m, tier), kill_after_seconds=60, live_bytes=None,
                  aggregate_wall_seconds=a.budget_s, output_bytes=1073741824)
    run = dict(workers=sorted(counts), cpus='8-23', mode_wait_seconds=3600, repetitions=1,
               interleave='rotate', seeds=[0], retries=0, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode='publication',
                          context=dict(issue=1452, agent=a.agent, job=f'm41-f-{a.job}'),
                          arms=arms, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
