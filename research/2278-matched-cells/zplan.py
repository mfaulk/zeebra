#!/usr/bin/env python3
"""#2278's Zeebra arms and the returned-hours cells as code: one publication manifest a job.

    zplan.py cells
    zplan.py job JOB --work DIR --agent ID [--repetitions N]

A Zeebra arm is the final tree's pinned `m34_matrix` (`research/2277-combined/build-final.json`)
with the selected tier's limits and no switch: the command line M43 F and M44 F ran for a basis or
a lex row, and #2276's for a point row. Each matched cell reads the record its comparand arm read
(`jobs/{point,bilinear,feistel}.json`), from the pinned store. The MQ-16 records are M43 F's.
`c-*` jobs are `campaign_manifest.py comparand-arms` for the returned-hours rows, over the stored
record and not a regenerated one.
"""
import argparse
import hashlib
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402
import pinned_store  # noqa: E402

import plan  # noqa: E402  (the comparand half: the pins and the tier)

TIER, WORKERS = plan.TIER, plan.WORKERS
FINAL = json.loads((ROOT / 'research/2277-combined/build-final.json').read_text())
# row -> the SHA-256 of the record file every arm of the cell reads.
RECORDS = {
    'feistel-mimc-r10@w59': '94c7adaede21ddbb6bb349e2f5dce4beb4b84e2f02ce371473db861f3d3d11e5',
    'bilinear-8x8-s1@goldilocks': '9205878ed134e58f351aa121e03fdea36230bd2db046c92d46020f79254dca8e',
    'pt-poseidon2-rf2-rp3-s0@goldilocks': '442bdd3ac6cc759e04035bf26fe811bd79d40953e7e53f41c85f6ae313d8a115',
    'mq-full-16-s0@goldilocks': '89e315a3f73464119943a8ddbc4819c24fb3d69a343a445c339fd8aff3dc0fa1',
    'mq-full-16-s0@m31': '4347e7f1de0b2ee99327b9814cff24c44dae296dce594ec777c5e467ac415c7b',
}
STAGED = ['--stages', '--heartbeat', '{heartbeat}']
# task -> (m34_matrix --task, what follows the tier's flags).
TASKS = {
    'T-GB': ('gb', STAGED + ['--memory-ceiling', '{rss_bytes}']),
    'T-GB-conv': ('lex', STAGED),
    'T-PT1': ('point', ['--stages']),
}
# job: (row, repetitions, comparands). No comparands: a Zeebra job.
JOBS = {
    'z-feistel': ('feistel-mimc-r10@w59', 3, None),
    'z-point': ('pt-poseidon2-rf2-rp3-s0@goldilocks', 2, None),
    'z-bilinear': ('bilinear-8x8-s1@goldilocks', 1, None),
    'z-mq16-gl': ('mq-full-16-s0@goldilocks', 1, None),
    'c-mq16-gl': ('mq-full-16-s0@goldilocks', 1, ('grobx',)),
    'z-mq16-m31': ('mq-full-16-s0@m31', 1, None),
    'c-mq16-m31': ('mq-full-16-s0@m31', 1, ('grobx', 'msolve', 'msolve-f4')),
}
KILL_AFTER = 60


def stored_record(m, rid):
    row = next(r for r in m['rows'] if r['id'] == rid)
    path = plan.stored(RECORDS[rid])
    campaign.check_identity(row, json.loads(pathlib.Path(path).read_text())[0])
    return row, dict(name=campaign.name(row), params=dict(id=rid),
                     inputs=dict(record=dict(path=path, sha256=RECORDS[rid])))


def zeebra_job(m, label, a):
    rid, repetitions, _ = JOBS[label]
    row, item = stored_record(m, rid)
    task, tail = TASKS[row['task']]
    binary = plan.stored(FINAL['sha256'])
    arm = dict(
        name=f'zeebra-{task}-{TIER}', commit=FINAL['commit'], binary=binary, sha256=FINAL['sha256'],
        contract=row['task'], instances=[item['name']], workers=[WORKERS], library='zeebra',
        configuration='dispatcher',
        build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                   recipe=f'git archive {FINAL["commit"]} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo '
                          f'build --release --locked -j24 --example m34_matrix ({FINAL["recipe"]})'),
        argv=(['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', task]
              + campaign.flags(m, TIER, 'adaptive') + tail))
    repetitions = a.repetitions or repetitions
    limits = dict(campaign.job_limits(m, TIER), kill_after_seconds=KILL_AFTER, live_bytes=None,
                  aggregate_wall_seconds=a.expect_s * repetitions + m['tiers'][TIER]['wall_seconds'] + KILL_AFTER,
                  output_bytes=1 << 30)
    run = dict(workers=[WORKERS], cpus=campaign.FORCED_CPUS, placement='whole-ccd', repetitions=repetitions,
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=plan.MODE_WAIT_S, limits=limits)
    return dict(schema='bench-job-manifest-v1', mode='publication',
                context=dict(issue=2278, agent=a.agent, job=f'm45-l-{label}'),
                arms=[arm], instances=[item], run=run)


def comparand_job(m, label, a):
    rid, _, comparands = JOBS[label]
    row, item = stored_record(m, rid)
    record = json.loads(pathlib.Path(item['inputs']['record']['path']).read_text())[0]
    cap = campaign.comparand_grace(m, TIER)[1] + KILL_AFTER
    whole = campaign.build
    campaign.build = lambda *_: record
    try:
        job = campaign.comparand_job(
            m, [rid], plan.stored(plan.RUNNER), plan.RUNNER_COMMIT, a.work / 'inputs' / label, a.agent, 2278,
            cap * sum(c == 'grobx' or rid.endswith('@m31') for c in comparands) + 600,
            {c: WORKERS for c in comparands}, tier=TIER,
            binaries={'grobx': plan.stored(plan.GROBX), 'msolve': plan.MSOLVE, 'msolve-f4': plan.MSOLVE})
    finally:
        campaign.build = whole
    if plan.sha(plan.MSOLVE) != plan.MSOLVE_SHA:
        raise SystemExit(f'{plan.MSOLVE} is not the pinned msolve 0.12.0')
    job['instances'] = [item]
    for arm in job['arms']:
        arm['argv'] += ['--work-dir', f'{a.work}/kept/{label}/{arm["library"]}/{{instance}}-{{workers}}-{{rep}}']
    job['mode'] = 'publication'
    job['context']['job'] = f'm45-l-{label}'
    job['run']['mode_wait_seconds'] = plan.MODE_WAIT_S
    return job


def cells_table(m):
    cap = (m['tiers'][TIER]['wall_seconds'] + KILL_AFTER) / 3600
    lines = ['| Job | Row | Task | Arms | Attempts | Worst case a attempt (h) |', '|---|---|---|---|--:|--:|']
    for label, (rid, repetitions, comparands) in JOBS.items():
        row = next(r for r in m['rows'] if r['id'] == rid)
        arms = ', '.join(comparands) if comparands else 'Zeebra, no flag'
        lines.append(f'| {label} | `{rid}` | {row["task"]} | {arms} | {repetitions} | {cap:.2f} |')
    return '\n'.join(lines)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('kind', choices=('cells', 'job'))
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--work', type=pathlib.Path)
    p.add_argument('--agent')
    p.add_argument('--repetitions', type=int)
    p.add_argument('--expect-s', type=int, default=600, help='the wall one attempt is expected to take')
    a = p.parse_args()
    m = json.loads(campaign.MANIFEST.read_text())
    if a.kind == 'cells':
        print(cells_table(m))
        return
    if not (a.job and a.work and a.agent):
        raise SystemExit('job needs a job, --work and --agent')
    if hashlib.sha256(pathlib.Path(plan.stored(FINAL['sha256'])).read_bytes()).hexdigest() != FINAL['sha256']:
        raise SystemExit('the stored m34_matrix is not the final tree\'s')
    job = comparand_job(m, a.job, a) if JOBS[a.job][2] else zeebra_job(m, a.job, a)
    print(json.dumps(job, indent=1))


if __name__ == '__main__':
    main()
