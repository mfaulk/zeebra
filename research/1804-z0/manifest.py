#!/usr/bin/env python3
"""Write the inputs and a bench-job manifest for one job of M42's Z0 read (#1804).

    manifest.py JOB --commit C --src DIR --bin DIR --zeebra BIN --grobx BIN --msolve BIN \
        --roots BIN --work DIR --agent ID --budget-s N [--mode dev|publication] [--gamba DIR] \
        [--air DIR] [--guard-job DIR] [--row ID --workers N --tier selected]

`--budget-s` is the journal's budget of child wall: a job stops before an attempt whose cap, the
tier's wall, would pass it, so it is the wall the job may spend plus one attempt's cap.
`--src` is the `git archive` of the commit, which holds the point driver the `T-PT1` arms run;
`--bin` its generator examples; `--zeebra` its `m34_matrix`. Every read states the tier's
explicit limits (plan §5) on CPUs 8-39, whole CCDs, an attempt taking the first w of them.

- `point-short` (cancelled), `point-perm`, `point-mq`, `point-w1`, `point-feistel`, `point-long`:
  the P rows through `tools/external/point_pipeline.py`, one clock
  for Zeebra, grobx and msolve. `point-probe`: named rows (`--row`), counts and arms, which
  finished the repetitions two stopped jobs left.
- `panel`, `panel-w1`, `panel-deep`: M41's seven `T-GB` rows, Zeebra alone.
- `conv`, `conv-sparse`, `conv-14`: `T-GB-conv`, Zeebra's default conversion and grobx's lex route.
- `guards`: M40's guard rows from one of M41 package A's guard jobs (`--guard-job`), Zeebra alone.
- `selected`: one row (`--row`) at one count under the selected tier, a single attempt.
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
import m34_public_corpus as public  # noqa: E402

CPUS = '8-39'
COUNTS = [1, 8, 16, 32]
GROBX = '0ac297af76c594162e0de80578be9a84e0d3d795'
GROBX_RECIPE = ("grobx 0.202.1: git archive ddee8418 tools/external/grobx-driver; "
                "RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build --release --locked (M40 package A)")
MSOLVE_COMMIT = '0000000'  # msolve 0.11.0 is a release tarball; its hash is the identity
MSOLVE_RECIPE = 'msolve 0.11.0 as tools/external/provision.sh installs it'
TASKS = {'T-GB': 'gb', 'T-GB-conv': 'lex'}

P_SHORT = ('pt-poseidon2-rf2-rp2-s0@goldilocks', 'pt-poseidon2-rf2-rp2-s2@goldilocks',
           'pt-poseidon2-rf2-rp3-s0@koalabear', 'pt-poseidon2-rf2-rp3-s2@koalabear',
           'pt-feistel-mimc-r8@w59',
           'mq-dense-18-s18@m31', 'mq-dense-18-s18@w59', 'mq-dense-18-s18@gf31')
P_PERM, P_MQ = P_SHORT[:4], P_SHORT[5:]
PANEL = ('bilinear-4x12-s1@babybear', 'mq-full-14-s0@babybear', 'mq-dense-20-s20@m31',
         'mq-full-13-s0@goldilocks', 'mq-dense-20-s20@gf31', 'gamba-minrank_d_3_p_2_q_8_r_2-15')
# job: (kind, repetitions, ((arm, workers, row ids), ...))
JOBS = {
    'point-short': ('point', 3, (('zeebra', [8, 16, 32], P_SHORT), ('grobx', [8, 16, 32], P_SHORT),
                                 ('msolve', [8, 16, 32], ('mq-dense-18-s18@gf31',)))),
    # `point-short` was cancelled in its first repetition, on grobx's Feistel-MiMC cell; the three
    # jobs below finish its rows and `point-feistel` reads that row once.
    'point-perm': ('point', 2, (('zeebra', [8, 16, 32], P_PERM), ('grobx', [8, 16, 32], P_PERM))),
    'point-mq': ('point', 3, (('zeebra', [8, 16, 32], P_MQ), ('grobx', [8, 16, 32], P_MQ),
                              ('msolve', [8, 16, 32], ('mq-dense-18-s18@gf31',)))),
    'point-w1': ('point', 1, (('zeebra', [1], P_PERM + P_MQ), ('grobx', [1], P_PERM + P_MQ),
                              ('msolve', [1], ('mq-dense-18-s18@gf31',)))),
    'point-feistel': ('point', 1, (('zeebra', [8], ('pt-feistel-mimc-r8@w59',)),
                                   ('grobx', [8], ('pt-feistel-mimc-r8@w59',)))),
    'point-long': ('point', 1, (('grobx', [16], ('poseidon2-air-chain-1@babybear',
                                                 'pt-poseidon2-rf2-rp3-s0@goldilocks')),
                                ('zeebra', [32], ('poseidon2-air-chain-1@babybear',)))),
    'panel': ('gb', 3, (('zeebra', [8, 16, 32], PANEL),)),
    'panel-w1': ('gb', 1, (('zeebra', [1], PANEL),)),
    'panel-deep': ('gb', 1, (('zeebra', [16, 32], ('poseidon2-rf2-rp3-s0@goldilocks',)),)),
    'conv': ('conv', 1, (('zeebra', COUNTS, ('conv-katsura-13@wide64',)),
                         ('grobx', [8], ('conv-katsura-13@wide64',)))),
    'conv-sparse': ('conv', 3, (('zeebra', COUNTS, ('feistel-mimc-r9@w59',)),)),
    'conv-sparse-grobx': ('conv', 1, (('grobx', [8], ('feistel-mimc-r9@w59',)),)),
    'conv-14': ('conv', 1, (('zeebra', [8], ('conv-katsura-14@wide64',)),
                            ('grobx', [16], ('conv-katsura-14@wide64',)))),
}


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def name(rid):
    base, _, field = rid.partition('@')
    return f"{field or 'gamba'}/{base}"


def record_of(rid, rows, a):
    """The row's record: from the campaign manifest, or a `T-PT1` permutation row from the frozen
    catalog (#2532). The generator that built a row from its name left with #2533, and 2c8467f2 is
    the last commit that carried it: a row the catalog does not hold cannot be rebuilt here."""
    if rid in rows:
        record = campaign.build(rows[rid], a.bin, a.gamba, a.air)
        if record is None:
            raise SystemExit(f'{rid}: its generator needs --bin, --gamba or --air')
        campaign.check_identity(rows[rid], record)
        return record
    try:
        record = campaign.frozen_record(rid)
    except ValueError as error:
        raise SystemExit(f'{error}, and its generator left the repository (#2533)') from None
    if record['task'] != 'T-PT1':
        raise SystemExit(f"{rid}: the frozen catalog holds it under {record['task']}, not T-PT1")
    return record


def grobx_request(record, order, threads, limits):
    return dict(variables=record['variables'], modulus=int(record['field']['characteristic']),
                order=order, workers=threads, generators=public.generator_texts(record),
                mode='raw', digest_only=True, exact_reduction=True,
                wall_ns=(limits['wall_seconds'] - 60) * 10**9, rss_bytes=limits['rss_bytes'])


def instance(rid, record, a, grobx=None, limits=None):
    out = a.work / 'inputs' / name(rid)
    out.mkdir(parents=True, exist_ok=True)
    files = dict(record='record.json')
    (out / 'record.json').write_text(json.dumps([record]))
    for order, threads in grobx or ():
        key = f'grobx_{order}_t{threads}'
        files[key] = key + '.json'
        (out / files[key]).write_text(json.dumps(grobx_request(record, order, threads, limits)))
    return dict(name=name(rid), params=dict(id=rid),
                inputs={k: dict(path=str(out / f), sha256=sha(out / f)) for k, f in files.items()})


def zeebra_build(a):
    return dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                recipe=f'git archive {a.commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                       'cargo build --release --locked --example m34_matrix')


def point_wrapper(a):
    """The executable every `T-PT1` arm runs: the commit's point driver, from its archive."""
    path = a.work / 'point-arm.sh'
    driver = pathlib.Path(a.src) / 'tools' / 'external' / 'point_pipeline.py'
    if not driver.is_file():
        raise SystemExit(f'{driver}: not the archive of {a.commit}')
    text = (f'#!/bin/sh\n# One arm of point_pipeline.py at {a.commit} (#1804).\n'
            f'exec python3 {driver} run "$@"\n')
    if not path.is_file() or path.read_text() != text:  # every job shares one wrapper and one hash
        path.write_text(text)
        path.chmod(0o555)
    return path


def point_arm(arm, workers, names, a, tier, wrapper):
    t = a.tiers[tier]
    engines = dict(zeebra=(a.commit, a.zeebra), grobx=(GROBX, a.grobx), msolve=(MSOLVE_COMMIT, a.msolve))
    commit, engine = engines[arm]
    return dict(
        name=f'{arm}-point', commit=commit, binary=str(wrapper), sha256=sha(wrapper), contract='T-PT1',
        instances=names, workers=workers, library=arm,
        build=dict(profile='release', flags='as the engine was built',
                   recipe=f'git archive {a.commit} | tar -x; tools/external/point_pipeline.py run '
                          f'--arm {arm}, engine {engine}',
                   comparand=f'point_pipeline.py of {a.commit} driving {engine} (sha256 {sha(engine)}), '
                             f'roots by {a.roots} (sha256 {sha(a.roots)})'),
        argv=['--arm', arm, '--row', '{id}', '--catalog', '{inputs[record]}', '--workers', '{workers}',
              '--wall-s', str(t['solver_wall_seconds']), '--rss-mib', str(t['rss_bytes'] >> 20),
              '--tier', tier, '--zeebra', a.zeebra, '--grobx', a.grobx, '--msolve', a.msolve,
              '--roots', a.roots, '--scratch', str(a.work / 'tmp')])


def zeebra_arm(contract, workers, names, a, tier, label='zeebra'):
    argv = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
            '--task', TASKS[contract]] + campaign.flags(a.m, tier, 'adaptive')
    if contract == 'T-GB':
        argv += ['--memory-ceiling', '{rss_bytes}']
    else:  # as M41 F read conversion: the reply then carries the FGLM stages and operator bytes
        argv += ['--stages']
    return dict(name=f'{label}-{TASKS[contract]}', commit=a.commit, binary=a.zeebra, sha256=sha(a.zeebra),
                contract=contract, instances=names, workers=workers, library='zeebra',
                build=zeebra_build(a), argv=argv)


def grobx_arm(order, threads, names, a):
    return dict(name=f'grobx-{order}-t{threads}', commit=GROBX, binary=a.grobx, sha256=sha(a.grobx),
                contract='T-GB-conv' if order == 'lex' else 'T-GB', instances=names, workers=[threads],
                library='grobx', library_version='0.202.1',
                build=dict(profile='release', recipe=GROBX_RECIPE, comparand=GROBX_RECIPE,
                           flags='thin LTO, codegen-units 16, -C target-cpu=x86-64-v3'),
                argv=['{inputs[grobx_' + order + '_t' + str(threads) + ']}'])


def guards(a, limits):
    """M40's guard rows as one of M41 package A's guard jobs holds them, Zeebra at this commit."""
    source = pathlib.Path(a.guard_job)
    job = json.loads((source / 'manifest.json').read_text())
    base = next(arm for arm in job['arms'] if arm['name'] == 'zeebra-exact')
    for item in job['instances']:
        record = item['inputs']['record']
        kept = source / 'inputs' / item['name'].replace('/', '__') / 'record' / pathlib.Path(record['path']).name
        if not kept.is_file() or sha(kept) != record['sha256']:
            raise SystemExit(f'{kept}: not the record of {item["name"]}')
        item['inputs'] = dict(record=dict(path=str(kept), sha256=record['sha256']))
    arm = dict(base, name='zeebra-guard', commit=a.commit, binary=a.zeebra, sha256=sha(a.zeebra),
               workers=[1, 8], build=zeebra_build(a))
    run = dict(job['run'], workers=[1, 8], cpus=CPUS, placement='whole-ccd', repetitions=a.repetitions or 3)
    run['limits'] = dict(job['run']['limits'], aggregate_wall_seconds=limits['aggregate_wall_seconds'])
    return [arm], job['instances'], run


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', choices=sorted(JOBS) + ['guards', 'selected', 'point-probe'])
    for flag in ('--commit', '--src', '--bin', '--zeebra', '--grobx', '--msolve', '--roots', '--agent'):
        p.add_argument(flag, required=True)
    p.add_argument('--work', type=pathlib.Path, required=True)
    p.add_argument('--budget-s', type=int, required=True)
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    p.add_argument('--gamba')
    p.add_argument('--air')
    p.add_argument('--guard-job')
    p.add_argument('--row', action='append', default=[])
    p.add_argument('--workers', default='16')
    p.add_argument('--tier', default='discovery')
    p.add_argument('--arms', default='zeebra,grobx', help='point-probe: the arms')
    p.add_argument('--label', default='')
    p.add_argument('--repetitions', type=int, help='point-probe (default 1) and guards (default 3)')
    a = p.parse_args()
    a.m = json.loads(campaign.MANIFEST.read_text())
    a.tiers = a.m['tiers']
    rows = {r['id']: r for r in a.m['rows']}
    tier = a.tier
    limits = dict(campaign.job_limits(a.m, tier), kill_after_seconds=60, live_bytes=None,
                  aggregate_wall_seconds=a.budget_s, output_bytes=1073741824)
    (a.work / 'tmp').mkdir(parents=True, exist_ok=True)
    counts = [int(w) for w in a.workers.split(',')]
    if a.job == 'guards':
        arms, instances, run = guards(a, limits)
        repetitions = run['repetitions']
    else:
        if a.job == 'selected':
            task = {rows[r]['task'] for r in a.row}
            kind, repetitions = ('gb' if task == {'T-GB'} else 'conv'), 1
            groups = (('zeebra', counts, tuple(a.row)),)
        elif a.job == 'point-probe':
            kind, repetitions = 'point', a.repetitions or 1
            groups = tuple((arm, counts, tuple(a.row)) for arm in a.arms.split(','))
        else:
            kind, repetitions, groups = JOBS[a.job]
        ids = list(dict.fromkeys(rid for _, _, rids in groups for rid in rids))
        wanted = {rid: sorted({('lex' if kind == 'conv' else 'grevlex', w)
                               for arm, workers, rids in groups if arm == 'grobx' and rid in rids
                               for w in workers}) for rid in ids}
        instances = [instance(rid, record_of(rid, rows, a), a, wanted[rid] if kind != 'point' else None,
                              limits) for rid in ids]
        arms = []
        wrapper = point_wrapper(a) if kind == 'point' else None
        for arm, workers, rids in groups:
            names = [name(rid) for rid in rids]
            if kind == 'point':
                arms.append(point_arm(arm, workers, names, a, tier, wrapper))
            elif arm == 'zeebra':
                arms.append(zeebra_arm('T-GB' if kind == 'gb' else 'T-GB-conv', workers, names, a, tier))
            else:
                arms += [grobx_arm('lex' if kind == 'conv' else 'grevlex', w, names, a) for w in workers]
        run = dict(workers=sorted({w for _, workers, _ in groups for w in workers}), cpus=CPUS,
                   placement='whole-ccd', repetitions=repetitions, interleave='rotate', seeds=[0],
                   retries=0, mode_wait_seconds=600, limits=limits)
    label = a.label or a.job
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=1804, agent=a.agent, job=f'm42-a-{label}'),
                          arms=arms, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
