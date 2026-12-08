#!/usr/bin/env python3
"""Write the inputs and a bench-job manifest for one stage of M41's discovery ladders (#1732).

    manifest.py --bin DIR --zeebra BIN --inputs DIR --agent ID --roles smoke,control [--gamba DIR]

A stage is the campaign rows (`research/1442-campaign/manifest.json`) of the scored families with
the named roles, or the rows named by `--ids`. Each is one attempt at each of `--workers` (default 1 and 8) under the
discovery tier. `--admission policy` (the default) states only package L's ceiling, the tier's,
so every limit is the one the resource policy derives; `--admission tier` adds the tier's raised
admission flags, for a rung that stopped on a derived cap. `ladder.py` says which rows the next
stage may hold. `--bin` holds the generator examples; `--zeebra` is the Z0 `m34_matrix`.
"""
import argparse
import hashlib
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402

Z0 = '8acc419b'
SCORED = (1443, 1449, 1450, 1451, 1731, 1746)  # plan §5: R3 MQ, R6 bilinear, R5 MinRank, R7, R8
TASKS = {'T-GB': 'gb', 'T-GB-conv': 'lex', 'T-PT1': 'point'}
TIER = 'discovery'


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def name(row):
    base, _, field = row['id'].partition('@')
    return f"{field or row['source']['kind']}/{base}"


def instance(row, record, inputs):
    out = inputs / name(row)
    out.mkdir(parents=True, exist_ok=True)
    (out / 'record.json').write_text(json.dumps([record]))
    return dict(name=name(row), params=dict(id=row['id']),
                inputs=dict(record=dict(path=str(out / 'record.json'), sha256=sha(out / 'record.json'))))


def arm(m, binary, contract, names, admission, workers):
    tier = campaign.flags(m, TIER, 'adaptive')
    flags = tier if admission == 'tier' else tier[:4]  # --engine, --wall-s
    return dict(name=f'zeebra-{TASKS[contract]}-{admission}', commit=Z0, binary=binary, sha256=sha(binary),
                contract=contract, instances=names, workers=workers, library='zeebra',
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=f'git archive {Z0} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                                  'cargo build --release --locked --example m34_matrix'),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                      '--task', TASKS[contract], '--memory-ceiling', '{rss_bytes}'] + flags)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--bin', required=True)
    p.add_argument('--zeebra', required=True)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--gamba')
    p.add_argument('--air')
    p.add_argument('--roles', default='')
    p.add_argument('--ids', default='')
    p.add_argument('--cpus', default='8-15')
    p.add_argument('--workers', default='1,8')
    p.add_argument('--admission', choices=('policy', 'tier'), default='policy')
    p.add_argument('--budget-s', type=int, required=True, help="the job's aggregate wall")
    p.add_argument('--stage', required=True, help='a label for the job, e.g. controls')
    a = p.parse_args()
    m = json.loads(campaign.MANIFEST.read_text())
    roles, ids = set(filter(None, a.roles.split(','))), set(filter(None, a.ids.split(',')))
    rows = [r for r in m['rows'] if r['issue'] in SCORED and r.get('tier') in ('default', TIER)
            and (r['id'] in ids or r['role'] in roles)]
    instances, by_task, skipped = [], {}, []
    for row in rows:
        record = campaign.build(row, a.bin, a.gamba, a.air)
        if record is None:
            skipped.append(row['id'])
            continue
        campaign.check_identity(row, record)
        instances.append(instance(row, record, a.inputs))
        by_task.setdefault(row['task'], []).append(name(row))
    if skipped:
        print(f'skipped (inputs not given): {" ".join(skipped)}', file=sys.stderr)
    workers = [int(w) for w in a.workers.split(',')]
    limits = dict(campaign.job_limits(m, TIER), kill_after_seconds=60, live_bytes=None,
                  aggregate_wall_seconds=a.budget_s, output_bytes=1073741824)
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='dev',
        context=dict(issue=1732, agent=a.agent, job='z0-discovery-' + a.stage),
        arms=[arm(m, a.zeebra, task, names, a.admission, workers) for task, names in sorted(by_task.items())],
        instances=instances,
        run=dict(workers=workers, cpus=a.cpus, repetitions=1, interleave='rotate', seeds=[0],
                 retries=0, limits=limits)), indent=1))


if __name__ == '__main__':
    main()
