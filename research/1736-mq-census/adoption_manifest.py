#!/usr/bin/env python3
"""Write the inputs and a bench-job manifest for the interreduction lane's adoption read (#1736).

    adoption_manifest.py pairs --commit C --bin DIR --matrix BIN --inputs DIR --agent ID --budget-s N
    adoption_manifest.py guard --commit C --bin DIR --matrix BIN --inputs DIR --agent ID --budget-s N

Two arms of one binary, `m34_matrix --engine sig` without and with `--interreduction-lane`
(#1571), arm order rotated each repetition, under the discovery tier's limits. `--matrix` is
built with `--features research-sigf4` so each reply carries the stage clocks; `--bin` holds the
`m33_qualify` generator.

- `pairs`: one worker on CPUs 8-15, publication mode, nine repetitions. The held-out row is
  dense MQ-14 seed 1 over BabyBear; MQ-13 seed 1 over 2^31 - 1 and BabyBear corroborate.
- `team`: eight workers on CPUs 8-15, publication mode, three repetitions of MQ-14 seed 1 over
  both fields: what the lane is worth once the sweep runs on a team.
- `guard`: 64 workers in a whole-box session, dev mode (#1762), three repetitions of MQ-14
  seed 1 over both fields: the fastest-count guard.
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
PAIRS = (('mq-full-14-s1', 'babybear'), ('mq-full-13-s1', 'm31'), ('mq-full-13-s1', 'babybear'))
GUARD = (('mq-full-14-s1', 'babybear'), ('mq-full-14-s1', 'm31'))


def row(name, field):
    return dict(id=f'{name}@{field}', task='T-GB', source=dict(kind='m33_qualify', field=field, name=name))


def arm(name, a, m, workers, names, extra):
    return dict(name=name, commit=a.commit, binary=a.matrix, sha256=stage.sha(a.matrix),
                contract='T-GB', instances=names, workers=workers, library='zeebra',
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=f'git archive {a.commit} | tar -x; RUSTC_WRAPPER="" '
                                  'CARGO_INCREMENTAL=0 cargo build --release --locked '
                                  '--features research-sigf4 --example m34_matrix'),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                      '--task', 'gb', '--stages'] + campaign.flags(m, TIER, 'sig') + extra)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', choices=('pairs', 'team', 'guard'))
    for flag in ('--commit', '--bin', '--matrix', '--agent'):
        p.add_argument(flag, required=True)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    p.add_argument('--budget-s', type=int, required=True)
    a = p.parse_args()
    m = json.loads(campaign.MANIFEST.read_text())
    rows = [row(*pair) for pair in (PAIRS if a.job == 'pairs' else GUARD)]
    instances = [stage.instance(r, campaign.build(r, a.bin, None, None), a.inputs) for r in rows]
    names = [stage.name(r) for r in rows]
    limits = dict(campaign.job_limits(m, TIER), kill_after_seconds=60, live_bytes=None,
                  aggregate_wall_seconds=a.budget_s, output_bytes=1073741824)
    if a.job in ('pairs', 'team'):
        workers, repetitions, mode = ([1], 9, 'publication') if a.job == 'pairs' else ([8], 3, 'publication')
        run = dict(workers=workers, cpus='8-15', mode_wait_seconds=3600)
    else:
        workers, repetitions, mode = [64], 3, 'dev'
        plan = json.loads(subprocess.run(
            [sys.executable, str(ROOT / 'tools' / 'bench_placement.py'), 'plan', '--workers', '64'],
            check=True, capture_output=True, text=True).stdout)
        run = {k: plan[k] for k in ('cpus', 'workers', 'placement', 'session')}
    arms = [arm('lane-off', a, m, workers, names, []),
            arm('lane-on', a, m, workers, names, ['--interreduction-lane'])]
    run.update(repetitions=repetitions, interleave='rotate', seeds=[0], retries=0, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=mode,
                          context=dict(issue=1736, agent=a.agent, job=f'm41-q-lane-{a.job}'),
                          arms=arms, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
