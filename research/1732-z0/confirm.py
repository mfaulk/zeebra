#!/usr/bin/env python3
"""Write the inputs and a bench-job manifest for one job of Z0's confirmation read (#1732).

    confirm.py --bin DIR --zeebra BIN --grobx BIN --msolve BIN --inputs DIR --agent ID \
        --panel short|long|deep --workers 1,8,16 [--repetitions 3] [--whole-box] [--gamba DIR]

The panel is the workstation rows chosen from the discovery ladders (`README.md` says how). Each
row is read by Zeebra's dispatcher under package L's ceiling (`--engine adaptive
--memory-ceiling`), by grobx 0.202.1 `exact_reduction`, and by msolve 0.11.0 `-g 2 -l 2` where
the characteristic is below 2^31. Task T-GB throughout: the reduced grevlex basis. `--whole-box`
asks for a whole-box session, which the 32- and 64-worker arms need.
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
sys.path.insert(0, str(HERE))
import campaign_manifest as campaign  # noqa: E402
import m34_public_corpus as public  # noqa: E402
import manifest as stage  # noqa: E402

spec = importlib.util.spec_from_file_location(
    'panel', HERE.parents[0] / '1351-small-prime-panel' / 'panel.py')
panel = importlib.util.module_from_spec(spec)
spec.loader.exec_module(panel)

TIER = 'discovery'
GROBX = '0ac297af76c594162e0de80578be9a84e0d3d795'
GROBX_SHA256_PREFIX = '9d23bd71'
GROBX_RECIPE = ("grobx 0.202.1: git archive ddee8418 tools/external/grobx-driver; "
                "RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build --release --locked (M40 package A)")
MSOLVE_SHA256_PREFIX = '557470de2e13aaa2'  # msolve 0.11.0, as M40 I ran it
MSOLVE_BELOW = 1 << 31
# One-worker time at discovery decides the job: under 250 s is `short`, read three times at every
# count; `long` rows get three repetitions from 8 workers up and one at one worker; `deep` rows
# did not complete at one worker inside the discovery tier and are read from 8 workers up.
PANELS = dict(
    short=('mq-full-13-s0@goldilocks', 'bilinear-4x12-s1@babybear', 'mq-dense-20-s20@m31'),
    long=('mq-full-14-s0@babybear', 'mq-dense-20-s20@gf31', 'gamba-minrank_d_3_p_2_q_8_r_2-15'),
    deep=('poseidon2-rf2-rp3-s0@goldilocks',))
PANELS['wide'] = PANELS['short'] + PANELS['long']  # the whole-box job's rows


def grobx_request(record, threads, limits):
    return dict(variables=record['variables'], modulus=int(record['field']['characteristic']),
                order='grevlex', workers=threads, generators=public.generator_texts(record),
                mode='raw', digest_only=True, exact_reduction=True,
                wall_ns=(limits['wall_seconds'] - 60) * 10**9, rss_bytes=limits['rss_bytes'])


def instance(row, record, inputs, threads, limits):
    out = inputs / stage.name(row)
    out.mkdir(parents=True, exist_ok=True)
    files = dict(record='record.json')
    (out / 'record.json').write_text(json.dumps([record]))
    for t in threads:
        files[f'grobx_t{t}'] = f'grobx_t{t}.json'
        (out / files[f'grobx_t{t}']).write_text(json.dumps(grobx_request(record, t, limits)))
    if int(record['field']['characteristic']) < MSOLVE_BELOW:
        files['ms'] = 'in.ms'
        (out / 'in.ms').write_text(panel.ms_text(record))
    return dict(name=stage.name(row), params=dict(id=row['id']),
                inputs={k: dict(path=str(out / f), sha256=stage.sha(out / f)) for k, f in files.items()})


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    for flag in ('--bin', '--zeebra', '--grobx', '--msolve', '--agent'):
        p.add_argument(flag, required=True)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    p.add_argument('--gamba')
    p.add_argument('--panel', choices=sorted(PANELS), required=True)
    p.add_argument('--ids', default='', help='a subset of the panel, for a pricing probe')
    p.add_argument('--workers', required=True)
    p.add_argument('--repetitions', type=int, default=3)
    p.add_argument('--mode', choices=('publication', 'dev'), default='publication')
    p.add_argument('--cpus', default='8-23')
    p.add_argument('--whole-box', action='store_true')
    p.add_argument('--budget-s', type=int, required=True, help="the job's aggregate wall")
    a = p.parse_args()
    if not stage.sha(a.grobx).startswith(GROBX_SHA256_PREFIX):
        p.error(f"{a.grobx} is not M40's grobx 0.202.1 driver")
    if not stage.sha(a.msolve).startswith(MSOLVE_SHA256_PREFIX):
        p.error(f'{a.msolve} is not msolve 0.11.0 as provisioned')
    m = json.loads(campaign.MANIFEST.read_text())
    workers = [int(w) for w in a.workers.split(',')]
    limits = dict(campaign.job_limits(m, TIER), kill_after_seconds=60, live_bytes=None,
                  aggregate_wall_seconds=a.budget_s, output_bytes=1073741824)
    wanted = set(filter(None, a.ids.split(','))) or set(PANELS[a.panel])
    rows = {r['id']: r for r in m['rows'] if r['id'] in wanted and r['id'] in PANELS[a.panel]}
    instances, small = [], []
    for rid in PANELS[a.panel]:
        if rid not in rows:
            continue
        record = campaign.build(rows[rid], a.bin, a.gamba, None)
        campaign.check_identity(rows[rid], record)
        instances.append(instance(rows[rid], record, a.inputs, workers, limits))
        if 'ms' in instances[-1]['inputs']:
            small.append(instances[-1]['name'])
    arms = [dict(name='zeebra-adaptive', commit=stage.Z0, binary=a.zeebra, sha256=stage.sha(a.zeebra),
                 contract='T-GB', workers=workers, library='zeebra',
                 build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                            recipe=f'git archive {stage.Z0} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                                   'cargo build --release --locked --example m34_matrix'),
                 argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                       '--task', 'gb', '--memory-ceiling', '{rss_bytes}', '--engine', 'adaptive',
                       '--wall-s', str(m['tiers'][TIER]['solver_wall_seconds'])])]
    for t in workers:
        arms.append(dict(name=f'grobx-exact-t{t}', commit=GROBX, binary=a.grobx,
                         sha256=stage.sha(a.grobx), contract='T-GB', workers=[t], library='grobx',
                         library_version='0.202.1',
                         build=dict(profile='release', recipe=GROBX_RECIPE, comparand=GROBX_RECIPE,
                                    flags='thin LTO, codegen-units 16, -C target-cpu=x86-64-v3'),
                         argv=['{inputs[grobx_t' + str(t) + ']}']))
    if small:
        declared = panel.ARMS['msolve-exact']
        arms.append(dict(name='msolve-exact', commit=declared['commit'], binary=a.msolve,
                         sha256=stage.sha(a.msolve), contract='T-GB', instances=small,
                         workers=workers, library='msolve', guarantee=declared['guarantee'],
                         build=dict(profile='release', flags='as provisioned',
                                    recipe=declared['provenance'], comparand=declared['provenance']),
                         argv=panel.arm_argv('msolve-exact', 'T1')))
    run = dict(workers=workers, cpus=a.cpus, repetitions=a.repetitions, interleave='rotate',
               seeds=[0], retries=0, mode_wait_seconds=3600, limits=limits)
    if a.whole_box:
        plan = json.loads(subprocess.run(
            [sys.executable, str(ROOT / 'tools' / 'bench_placement.py'), 'plan', '--workers', a.workers],
            check=True, capture_output=True, text=True).stdout)
        run.update(cpus=plan['cpus'], placement=plan['placement'], session=plan['session'])
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode=a.mode,
        context=dict(issue=1732, agent=a.agent,
                     job=f'z0-confirm-{a.panel}-w{a.workers.replace(",", "-")}'),
        arms=arms, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
