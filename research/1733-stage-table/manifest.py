#!/usr/bin/env python3
"""Write the inputs and a bench-job manifest for M41's stage table (#1733).

    manifest.py lanes     --bin DIR --sig BIN --wrapper COPY --inputs DIR --agent ID [--gamba DIR]
    manifest.py whole-box --bin DIR --sig BIN --wrapper COPY --inputs DIR --agent ID [--gamba DIR]

`--sig` is `m34_matrix` at Z0 (`8acc419b`) built with `--features research-sigf4`, whose
`--engine sig --stages` reply carries the stage clocks. Every arm runs it through a copy of `perfstat.sh` outside the checkout (`--wrapper`),
so each attempt also prints hardware counters. The rows are four workstation rows of package A,
one per scored family, and one `T-PT1` row (`--task point --stages`, the dispatcher's route).
The limits are the discovery tier's explicit ones: under the derived ones two of these rows
leave the signature route (#1759).

- `lanes`: 1 and 8 workers on CPUs 8-15, publication mode. Poseidon2 R_P = 3 is read from 8
  workers up, because it does not finish at one inside the tier.
- `whole-box`: 32 and 64 workers and one arm on 128 threads, in a whole-box session, dev mode
  (#1762: the session's own park thread flags and stalls a publication job). With them, 8 and
  32 workers spread over all eight CCDs against the same counts packed onto whole CCDs.
"""
import argparse
import importlib.util
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402

_spec = importlib.util.spec_from_file_location('z0_stage', HERE.parent / '1732-z0' / 'manifest.py')
stage = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(stage)

TIER = 'discovery'
GB_ROWS = ('mq-full-14-s0@babybear', 'bilinear-4x12-s1@babybear',
           'gamba-minrank_d_3_p_2_q_8_r_2-15', 'poseidon2-rf2-rp3-s0@goldilocks')
SLOW_AT_ONE = ('poseidon2-rf2-rp3-s0@goldilocks',)
POINT_ROWS = ('pt-poseidon2-rf2-rp2-s0@goldilocks',)


def arm(name, a, m, task, engine, placement, workers, names):
    flags = campaign.flags(m, TIER, engine)
    return dict(name=name, commit=stage.Z0, binary=a.wrapper,
                sha256=stage.sha(a.wrapper), contract=task, instances=names,
                workers=workers, library='zeebra',
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           profile_unverified='the arm binary is the shell wrapper; the m34_matrix '
                                              'it runs is the --release build named in the recipe',
                           recipe=f'perfstat.sh around m34_matrix (sha256 {stage.sha(a.sig)}): '
                                  f'git archive {stage.Z0} | tar -x; RUSTC_WRAPPER="" '
                                  'CARGO_INCREMENTAL=0 cargo build --release --locked '
                                  '--features research-sigf4 --example m34_matrix'),
                argv=[placement, '{workers}', a.sig, '--catalog', '{inputs[record]}', '--id', '{id}',
                      '--workers', '{workers}', '--task', stage.TASKS[task], '--stages'] + flags)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', choices=('lanes', 'whole-box'))
    for flag in ('--bin', '--sig', '--agent', '--wrapper'):
        p.add_argument(flag, required=True)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    p.add_argument('--gamba')
    p.add_argument('--repetitions', type=int, default=2)
    p.add_argument('--budget-s', type=int, required=True)
    a = p.parse_args()
    m = json.loads(campaign.MANIFEST.read_text())
    rows = {r['id']: r for r in m['rows'] if r['id'] in GB_ROWS + POINT_ROWS}
    instances = []
    for rid in GB_ROWS + POINT_ROWS:
        record = campaign.build(rows[rid], a.bin, a.gamba, None)
        campaign.check_identity(rows[rid], record)
        instances.append(stage.instance(rows[rid], record, a.inputs))
    name = {rid: stage.name(rows[rid]) for rid in rows}
    gb, point = [name[r] for r in GB_ROWS], [name[r] for r in POINT_ROWS]
    quick = [name[r] for r in GB_ROWS if r not in SLOW_AT_ONE]
    limits = dict(campaign.job_limits(m, TIER), kill_after_seconds=60, live_bytes=None,
                  aggregate_wall_seconds=a.budget_s, output_bytes=1073741824)
    if a.job == 'lanes':
        arms = [arm('zeebra-sig', a, m, 'T-GB', 'sig', 'packed', [1, 8], quick),
                arm('zeebra-sig-from8', a, m, 'T-GB', 'sig', 'packed', [8],
                    [name[r] for r in SLOW_AT_ONE]),
                arm('zeebra-point', a, m, 'T-PT1', 'adaptive', 'packed', [1, 8], point)]
        run = dict(workers=[1, 8], cpus='8-15', mode_wait_seconds=3600)
        mode = 'publication'
    else:
        arms = [arm('zeebra-sig', a, m, 'T-GB', 'sig', 'packed', [8, 32, 64, 128], gb),
                arm('zeebra-sig-spread', a, m, 'T-GB', 'sig', 'spread', [8, 32], gb),
                arm('zeebra-point', a, m, 'T-PT1', 'adaptive', 'packed', [32, 64], point)]
        plan = json.loads(subprocess.run(
            [sys.executable, str(ROOT / 'tools' / 'bench_placement.py'), 'plan',
             '--workers', '8,32,64', '--smt-workers', '128'],
            check=True, capture_output=True, text=True).stdout)
        run = {k: plan[k] for k in ('cpus', 'workers', 'smt_workers', 'placement', 'session')}
        mode = 'dev'
    run.update(repetitions=a.repetitions, interleave='rotate', seeds=[0], retries=0, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=mode,
                          context=dict(issue=1733, agent=a.agent, job=f'm41-c-stages-{a.job}'),
                          arms=arms, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
