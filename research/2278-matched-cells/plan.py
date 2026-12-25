#!/usr/bin/env python3
"""#2278's comparand arms as code: one publication `bench-job` manifest a cell.

    plan.py cells
    plan.py job CELL --work DIR --agent ID --commit SHA [--lex-arm PATH] [--bin DIR]

`bilinear` is a `T-GB` row and goes through `campaign_manifest.py comparand-arms` unchanged but
for the mode. `feistel` and `point` need grobx's lex basis, which `comparand_arm` does not read,
so they run `lex_arm.py` (this directory) on a request written here. `--lex-arm` is the pinned
copy of that script, and `--commit` the commit that holds it. msolve 0.12.0 refuses all three
fields (2^64 - 59 and Goldilocks are above 2^62), so its arms are typed refusals that spawn
nothing; on the lex cells the refusal is recorded by `refusals` from `point_pipeline.support`.
"""
import argparse
import hashlib
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'tools' / 'external'))
import campaign_manifest as campaign  # noqa: E402
import pinned_store  # noqa: E402

TIER = 'selected'
WORKERS = 32
RUNNER_COMMIT = '559a2b7f'
RUNNER = '7256d4c4906055824364d4cd5987488433485637f9b890172226d88706cc548e'
GROBX = 'eba286ec3b996d40e28fb56b6161af3541eee61775be2321a63306b8d36e456d'
GROBX_PIN = 'grobx 0.202.2 (4062aef6), the scored driver of #2304 (tools/external/grobx-driver/README.md)'
MSOLVE = str(pathlib.Path.home() / '.local/opt/zeebra-ext/msolve-0.12.0/bin/msolve')
MSOLVE_SHA = 'dd49faeb99588d4b03dfc0a8225560da10780a746e4f8eb275ce9bce1e33242f'
# cell: (row, task, digest_only). The point cell keeps the basis text: a point is read from it.
CELLS = dict(
    point=('pt-poseidon2-rf2-rp3-s0@goldilocks', 'T-PT1', False),
    bilinear=('bilinear-8x8-s1@goldilocks', 'T-GB', True),
    feistel=('feistel-mimc-r10@w59', 'T-GB-conv', True),
)
MODE_WAIT_S = 3600


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def stored(digest):
    path = pinned_store.lookup(digest)
    if path is None:
        raise SystemExit(f'the pinned store does not hold {digest}')
    return str(path)


def lex_request(record, digest_only, tier):
    """The driver's request: `tier_arm::grobx_request` with `order: lex`."""
    return dict(variables=record['variables'], modulus=int(record['field']['characteristic']), order='lex',
                workers=WORKERS, mode='raw', exact_reduction=True, digest_only=digest_only, announce_solve=True,
                generators=campaign.public.generator_texts(record),
                wall_ns=tier['solver_wall_seconds'] * 10**9, rss_bytes=tier['rss_bytes'])


def lex_job(m, cell, a):
    rid, task, digest_only = CELLS[cell]
    row = next(r for r in m['rows'] if r['id'] == rid)
    record = campaign.build(row, a.bin, None, None)
    campaign.check_identity(row, record)
    inputs = a.work / 'inputs' / cell
    item = campaign.instance(row, record, inputs)
    request = inputs / campaign.name(row) / f'grobx_lex_t{WORKERS}.json'
    request.write_text(json.dumps(lex_request(record, digest_only, m['tiers'][TIER])))
    item['inputs']['grobx_lex'] = dict(path=str(request), sha256=sha(request))
    grace, job_wall = campaign.comparand_grace(m, TIER)
    tier = m['tiers'][TIER]
    driver = stored(GROBX)
    arm = dict(
        name=f'grobx-lex-{TIER}', commit=a.commit, binary=a.lex_arm, sha256=sha(a.lex_arm), contract=task,
        instances=[item['name']], workers=[WORKERS], library='grobx', library_version='0.202.2',
        configuration=TIER,
        build=dict(profile='release', flags='thin LTO, codegen-units 16, -C target-cpu=x86-64-v3 (the driver)',
                   recipe=f'git archive {a.commit} research/2278-matched-cells/lex_arm.py | tar -x',
                   comparand=f'{GROBX_PIN} at {driver}, sha256 {GROBX}, supervised by lex_arm.py of {a.commit}'),
        pinned=dict(grobx=dict(path=driver, sha256=GROBX)),
        argv=['--request', '{inputs[grobx_lex]}', '--driver', '{pinned[grobx]}', '--id', '{id}',
              '--workers', '{workers}', '--wall-s', str(tier['solver_wall_seconds']),
              '--output-grace-s', str(grace), '--rss-bytes', str(tier['rss_bytes']), '--tier', TIER,
              '--work-dir', f'{a.work}/kept/{cell}/{{instance}}-{{workers}}-{{rep}}'])
    limits = dict(campaign.job_limits(m, TIER), wall_seconds=job_wall, kill_after_seconds=60, live_bytes=None,
                  aggregate_wall_seconds=job_wall + 60 + 600, output_bytes=1 << 30)
    run = dict(workers=[WORKERS], cpus=campaign.FORCED_CPUS, placement='whole-ccd', repetitions=1,
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=MODE_WAIT_S, limits=limits)
    return dict(schema='bench-job-manifest-v1', mode='publication',
                context=dict(issue=2278, agent=a.agent, job=f'm45-l-{cell}'),
                arms=[arm], instances=[item], run=run)


def gb_job(m, cell, a):
    rid = CELLS[cell][0]
    cap = campaign.comparand_grace(m, TIER)[1] + 60
    job = campaign.comparand_job(
        m, [rid], stored(RUNNER), RUNNER_COMMIT, a.work / 'inputs' / cell, a.agent, 2278, cap + 600,
        {'grobx': WORKERS, 'msolve': WORKERS, 'msolve-f4': WORKERS}, tier=TIER,
        binaries={'grobx': stored(GROBX), 'msolve': MSOLVE, 'msolve-f4': MSOLVE}, generators=a.bin)
    if sha(MSOLVE) != MSOLVE_SHA:
        raise SystemExit(f'{MSOLVE} is not the pinned msolve 0.12.0')
    for arm in job['arms']:
        if arm['library'] == 'grobx':
            arm['argv'] += ['--work-dir', f'{a.work}/kept/{cell}/{{instance}}-{{workers}}-{{rep}}']
    job['mode'] = 'publication'
    job['context']['job'] = f'm45-l-{cell}'
    job['run']['mode_wait_seconds'] = MODE_WAIT_S
    return job


def cells_table(m):
    cap = (campaign.comparand_grace(m, TIER)[1] + 60) / 3600
    lines = ['| Cell | Row | Task | Runner | Arms | Worst case (h) |', '|---|---|---|---|---|--:|']
    for cell, (rid, task, _) in CELLS.items():
        runner = 'comparand_arm' if task == 'T-GB' else 'lex_arm.py'
        arms = 'grobx; msolve and msolve-f4 refuse' if task == 'T-GB' else 'grobx'
        lines.append(f'| {cell} | `{rid}` | {task} | {runner} | {arms} | {cap:.2f} |')
    return '\n'.join(lines)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('kind', choices=('cells', 'job'))
    p.add_argument('cell', nargs='?', choices=sorted(CELLS))
    p.add_argument('--work', type=pathlib.Path)
    p.add_argument('--agent')
    p.add_argument('--commit')
    p.add_argument('--lex-arm')
    p.add_argument('--bin', help='the built examples directory holding sig_f4_study (bilinear)')
    a = p.parse_args()
    m = json.loads(campaign.MANIFEST.read_text())
    if a.kind == 'cells':
        print(cells_table(m))
        return
    if not (a.cell and a.work and a.agent):
        raise SystemExit('job needs a cell, --work and --agent')
    if CELLS[a.cell][1] == 'T-GB':
        job = gb_job(m, a.cell, a)
    else:
        if not (a.commit and a.lex_arm):
            raise SystemExit('a lex cell needs --commit and --lex-arm')
        job = lex_job(m, a.cell, a)
    print(json.dumps(job, indent=1))


if __name__ == '__main__':
    main()
