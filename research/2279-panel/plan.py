#!/usr/bin/env python3
"""M45 L, the standing panel (#2279): every job, declared before any attempt.

    plan.py inputs --work DIR          # copy the rows' records into the pinned store, write inputs.json
    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] [--only ARM,...] > jobs/JOB.json
    plan.py --list

Nothing is built or generated here. The rows are M43's workstation rows, its held-out seed and
the AIR chain at heights 1-4, each from the bytes an earlier publication job read (`SOURCES`).
The binaries come from the pinned store by hash: the final tree's `m34_matrix` (`1d0cf1e0`, no
flag), `comparand_arm` (`comparand-arm-v3`) and the scored grobx 0.202.2 driver; msolve 0.12.0 is
the provisioned binary, copied and re-hashed by the job. A basis row is read by M43's command
lines under the `discovery` tier; the AIR point is #2276's `air` job with the new driver.
"""
import argparse
import hashlib
import importlib.util
import json
import pathlib
import shutil
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402
import pinned_store  # noqa: E402

JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
WORK = JOBS_ROOT / 'work-2279'
BUDGET = 25200  # 7.0 h of child wall
TIER = 'discovery'
GRACE = 300  # a comparand's output grace (#2163); the job wall is the solver wall + this + 30 s
GIB = 1 << 30

FINAL = ('1d0cf1e03a3961b9b8013c3313f8d113527fd61f',
         '3ae82ea448738f915695e319daed966a384858237e6b829058d36d68e6452101')
RUNNER = ('559a2b7f', '7256d4c4906055824364d4cd5987488433485637f9b890172226d88706cc548e')
GROBX = 'eba286ec3b996d40e28fb56b6161af3541eee61775be2321a63306b8d36e456d'
GROBX_COMMIT = '4062aef6b7e226675071e2732f1f9d59ed50969d'
GROBX_PIN = 'grobx 0.202.2 (4062aef6), the scored driver of #2304 (tools/external/grobx-driver/README.md)'
MSOLVE = str(pathlib.Path.home() / '.local/opt/zeebra-ext/msolve-0.12.0/bin/msolve')
MSOLVE_SHA = 'dd49faeb99588d4b03dfc0a8225560da10780a746e4f8eb275ce9bce1e33242f'

M31, GF31, HELD = 'm31/mq-dense-20-s20', 'gf31/mq-dense-20-s20', 'gf31/mq-dense-20-s1020'
MQ14, MQ13 = 'babybear/mq-full-14-s0', 'goldilocks/mq-full-13-s0'
MINRANK, BILINEAR = 'gamba/gamba-minrank_d_3_p_2_q_8_r_2-15', 'babybear/bilinear-4x12-s1'
P2 = 'goldilocks/poseidon2-rf2-rp3-s0'
AIR = [f'babybear/poseidon2-air-chain-{h}' for h in (1, 2, 3, 4)]
SHORT = [M31, GF31, MQ14, MQ13, MINRANK, BILINEAR]

# row: (campaign id, record SHA-256, where the bytes came from). A job id is the publication job
# whose `inputs/` copy is taken; `store` is an object another M45 read already pinned.
SOURCES = {
    M31: ('mq-dense-20-s20@m31', '058e144f15d17dec133718a11c51888c6cea7faa088371bc4e3be530425a04fb', 'b67448f651aa'),
    GF31: ('mq-dense-20-s20@gf31', 'b030e0572381adf53441b50922407dd10558374b60d63f71ba476796e9080e9c', 'b67448f651aa'),
    HELD: ('mq-dense-20-s1020@gf31', 'f03dd9a463d5feb6f4a28cccceaab6fe1f15924aa3f611e25a2111c00504e526', '6d77c1630052'),
    MQ14: ('mq-full-14-s0@babybear', 'd6d716668f7f0af5e3d3484fba7545977c89f1cb74b4af4501127ccc1a8900d6', '5e83b0095b61'),
    MQ13: ('mq-full-13-s0@goldilocks', '8b2c37d48b4ab312189d966d82434505540a012213aae204943341f87d7c59a0', '5e83b0095b61'),
    BILINEAR: ('bilinear-4x12-s1@babybear', 'b7122f72cc03994569b5ea3b8a9e1e61d7b4ad26aa2d21ec7482b43e2c303286', '0edb1713f692'),
    MINRANK: ('gamba-minrank_d_3_p_2_q_8_r_2-15', '6d86a9bba132cebf1211aee3bd0df1fc00fed399a4cbd3efdda2b39bc76a5383', 'store'),
    P2: ('poseidon2-rf2-rp3-s0@goldilocks', '210b6098c572a437e7887a64a43a1d14bc30edd35e79cc8fa59b10500eff6ea7', 'store'),
    AIR[0]: ('poseidon2-air-chain-1@babybear', 'eb421da82beeb02b4dad399b06780084c0331201345abb2c8c3bfdbbca48426c', 'store'),
    AIR[1]: ('poseidon2-air-chain-2@babybear', '33fcca7ff98087a8a369819591fc8ff3ba0c900242d1b5299cae6448e461972b', 'store'),
    AIR[2]: ('poseidon2-air-chain-3@babybear', 'a3a9e55538464dcd2464278b4d0d37d9b33a3e1b42adc095d48b9c9a593f62a4', 'store'),
    AIR[3]: ('poseidon2-air-chain-4@babybear', 'ff281b7a3bb714459ae3f04062df6462d8a26b6de00ef750bed889bc8f721011', 'store'),
}
# #2276's lex requests for heights 1 and 2 (8 and 32 threads), in the store since that read.
LEX = {
    AIR[0]: {8: '57e0cb7ca622923187c3fb12aad49b7401938fad4ffccb35ea879779adabdf8f',
             32: '38b81e8de053f31ea4aaa605005bf15656fe833112715bdcf62ca73d887401bc'},
    AIR[1]: {8: '8bc4be99513a', 32: '2b1e2ded1932740b19f71c6ce1f9e86be2c066763c2443eac25c6e4467e19d1d'},
}
POINT_CAP, POINT_WALL = 180, 120  # #2276's `air` job

Z, G, MS, MF = 'zeebra', 'grobx', 'msolve', 'msolve-f4'
ZP, GL = 'zeebra-point', 'grobx-lex'
ALL = [Z, G, MS, MF]


def basis(workers, reps, estimate, cells):
    return dict(kind='basis', workers=workers, reps=reps, estimate=estimate, cells=cells)


def panel(w):
    """M43's `panel-mq` and `panel-structured` at one worker count: three pairs, the cells that
    take minutes left to the `-long` job. msolve's arms on MQ-13 are typed refusals."""
    return {Z: SHORT, G: [M31, GF31, MQ14, MQ13, MINRANK], MS: [M31, GF31, MQ13, BILINEAR],
            MF: [M31, GF31, MQ13, BILINEAR]}


LONG = {Z: [MQ14, MINRANK, BILINEAR, P2], G: [BILINEAR, P2], MS: [MQ14, MINRANK, P2], MF: [MQ14, MINRANK, P2]}
EVERY = {a: [HELD] for a in ALL}

# job: workers, repetitions, estimate (child wall, s) and arm -> rows. Estimates are M43's cells
# (`research/1911-integration/tables.md` §1, `m43-a-z0.md` §3) plus the process wall outside a call.
JOBS = {
    # Package P's clause: the default point entry against grobx's lex pipeline, nine pairs.
    'air-point': dict(kind='point', workers=[8, 32], reps=9, estimate=400, cells={ZP: AIR[:2], GL: AIR[:2]}),
    'w32': basis([32], 3, 1700, panel(32)),
    'w32-held': basis([32], 9, 500, EVERY),
    # One read a cell where a comparand takes minutes, with Zeebra beside it so the pair is one job's.
    'w32-long': basis([32], 1, 2500, LONG),
    # One worker, one read a cell, as M43 A read it. Poseidon2 and msolve on MQ-14 are `w1-*` below.
    'w1': basis([1], 1, 4800, {Z: SHORT, G: SHORT, MS: [M31, GF31, MQ13, MINRANK, BILINEAR],
                               MF: [M31, GF31, MQ13, MINRANK, BILINEAR]}),
    'w8': basis([8], 3, 1700, panel(8)),
    'w8-long': basis([8], 1, 3300, LONG),
    'air': basis([1, 8, 32], 3, 800, {a: AIR[:2] for a in ALL}),
    'air-tall': basis([1, 8, 32], 1, 1100, {a: AIR[2:] for a in ALL}),
    'w8-held': basis([8], 9, 800, EVERY),
    'w1-held': basis([1], 3, 1200, EVERY),
    'air-point-tall': dict(kind='point', workers=[8, 32], reps=3, estimate=600, cells={ZP: AIR[2:], GL: AIR[2:]}),
    # Read only if hours remain and the 32- and 8-worker cells say a completion inside the wall is
    # likely: M43 read neither at one worker.
    'w1-mq14-msolve': basis([1], 1, 3600, {Z: [MQ14], MS: [MQ14], MF: [MQ14]}),
    'w1-poseidon': basis([1], 1, 3600, {Z: [P2], G: [P2], MS: [P2], MF: [P2]}),
}
ORDER = ['air-point', 'w32', 'w32-held', 'w32-long', 'w1', 'w8', 'w8-long', 'air', 'air-tall', 'w8-held',
         'w1-held', 'air-point-tall']
CONDITIONAL = ['w1-mq14-msolve', 'w1-poseidon']


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def stored(digest, what):
    path = pinned_store.lookup(digest)
    if path is None:
        raise SystemExit(f'{what}: the pinned store does not hold {digest}')
    return str(path)


def z0_1804():
    spec = importlib.util.spec_from_file_location('z0_1804', ROOT / 'research' / '1804-z0' / 'manifest.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def make_inputs(work):
    """Pin every record, and the lex requests of heights 3 and 4 written as #2276 wrote 1 and 2."""
    out = {}
    for row, (rid, digest, source) in SOURCES.items():
        flat = row.replace('/', '__')
        if source != 'store':
            kept = JOBS_ROOT / source / 'inputs' / flat / 'record' / 'record.json'
            copy = work / 'inputs' / f'{flat}.record.json'
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(kept, copy)
            pinned_store.main(['put', str(copy), '--sha256', digest,
                               '--note', f"M45 L #2279 panel row {row} (record), from job {source}'s copy"])
        path = stored(digest, row)
        out[row] = dict(id=rid, sha256=digest, path=path,
                        origin='the pinned store' if source == 'store' else f"job {source}'s copy")
        if row in AIR:
            lex = {}
            for workers in JOBS['air-point']['workers']:
                known = LEX.get(row, {}).get(workers)
                if known is None:
                    record = next(r for r in json.loads(pathlib.Path(path).read_text()) if r['id'] == rid)
                    request = work / 'inputs' / f'{flat}.grobx_lex_t{workers}.json'
                    limits = dict(wall_seconds=POINT_CAP, rss_bytes=64 * GIB)
                    request.write_text(json.dumps(z0_1804().grobx_request(record, 'lex', workers, limits)))
                    known = sha(request)
                    pinned_store.main(['put', str(request), '--note',
                                       f'M45 L #2279 input {rid} (grobx lex request, {workers} threads), '
                                       "research/1804-z0/manifest.py grobx_request, #2276's limits"])
                found = stored(known, row)
                lex[str(workers)] = dict(sha256=sha(found), path=found)
            out[row]['grobx_lex'] = lex
    (HERE / 'inputs.json').write_text(json.dumps(out, indent=1, sort_keys=True) + '\n')


def instance(row, inputs, lex):
    i = inputs[row]
    files = dict(record=dict(path=i['path'], sha256=i['sha256']))
    if lex:
        files.update({f'grobx_lex_t{w}': v for w, v in i['grobx_lex'].items()})
    return dict(name=row, params=dict(id=i['id']), inputs=files)


def zeebra_arm(m, name, task, wall):
    commit, digest = FINAL
    flags = campaign.flags(m, TIER, 'adaptive')
    flags[flags.index('--wall-s') + 1] = str(wall)
    argv = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', task] + flags
    if task == 'gb':
        argv += ['--memory-ceiling', '{rss_bytes}']  # M43's `zeebra-gb` line
    return dict(name=name, commit=commit, binary=stored(digest, name), sha256=digest, library='zeebra',
                configuration='dispatcher', contract='T-GB' if task == 'gb' else 'T-PT1', argv=argv,
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build '
                                  '--release --locked -j24 --example m34_matrix (research/2277-combined/build.sh)'))


def comparand_arm(m, name, job):
    """`campaign_manifest.comparand_job`'s arm, on the stored record instead of a regenerated one."""
    runner = stored(RUNNER[1], 'comparand_arm')
    binary = stored(GROBX, 'grobx-driver') if name == G else MSOLVE
    digest = sha(binary)
    if name != G and digest != MSOLVE_SHA:
        raise SystemExit(f'{MSOLVE} is not the pinned msolve 0.12.0')
    grace, _ = campaign.comparand_grace(m, TIER, GRACE)
    return dict(
        name=name, commit=RUNNER[0], binary=runner, sha256=RUNNER[1], contract='T-GB', library=name.split('-')[0],
        library_version='0.202.2' if name == G else '0.12.0',
        configuration={G: 'grevlex-exact-reduction', MS: 'default (signature F4)', MF: '--signature-f4 0'}[name],
        build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                   recipe=f'git archive {RUNNER[0]} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build '
                          '--release --locked --example comparand_arm',
                   comparand=f'{GROBX_PIN if name == G else "msolve 0.12.0 (ee8e27aa), provisioned (#2256)"} '
                             f'at {binary}, sha256 {digest}'),
        pinned={name: dict(path=binary, sha256=digest)},
        argv=(['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}']
              + campaign.comparand_flags(m, TIER, name, grace) + ['--binary', f'{{pinned[{name}]}}',
                                                                  '--work-dir', f'{WORK}/kept/{job}/{name}/'
                                                                  '{instance}-{workers}-{rep}']))


def lex_arm(workers):
    """grobx's lex pipeline as #2276 read it: the driver on a lex request with exact reduction, one
    arm a worker count because the request states its threads."""
    driver = stored(GROBX, 'grobx-driver')
    return dict(name=f'{GL}-w{workers}', commit=GROBX_COMMIT, binary=driver, sha256=GROBX, library='grobx',
                library_version='0.202.2', configuration='lex-exact-reduction', workers=[workers],
                build=dict(profile='release', flags='thin LTO, codegen-units 16, -C target-cpu=x86-64-v3',
                           recipe=GROBX_PIN, comparand=GROBX_PIN),
                argv=['{inputs[grobx_lex_t' + str(workers) + ']}'])


def manifest(name, agent, mode, reps=None, only=None):
    job = JOBS[name]
    m = json.loads(campaign.MANIFEST.read_text())
    inputs = json.loads((HERE / 'inputs.json').read_text())
    t = m['tiers'][TIER]
    arms, rows = [], []
    for arm, arm_rows in job['cells'].items():
        if only and arm not in only:
            continue
        rows += [r for r in arm_rows if r not in rows]
        if arm == GL:
            built = [lex_arm(w) for w in job['workers']]
        elif arm in (Z, ZP):
            built = [zeebra_arm(m, arm, 'gb' if arm == Z else 'point',
                                t['solver_wall_seconds'] if arm == Z else POINT_WALL)]
        else:
            built = [comparand_arm(m, arm, name)]
        for b in built:
            b['instances'] = arm_rows
        arms += built
    if job['kind'] == 'point':
        cap = POINT_CAP
        limits = dict(wall_seconds=cap, kill_after_seconds=60, live_bytes=None, rss_bytes=t['rss_bytes'],
                      memory_max_bytes=t['rss_bytes'] + 4 * GIB, output_bytes=1 << 30)
    else:
        cap = campaign.comparand_grace(m, TIER, GRACE)[1]
        limits = dict(campaign.job_limits(m, TIER), wall_seconds=cap, kill_after_seconds=60, live_bytes=None,
                      output_bytes=1 << 30)
    limits['aggregate_wall_seconds'] = job['estimate'] + cap + 60
    run = dict(workers=job['workers'], cpus='8-39', placement='whole-ccd', repetitions=reps or job['reps'],
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=3600, limits=limits)
    return dict(schema='bench-job-manifest-v1', mode=mode,
                context=dict(issue=2279, agent=agent, job=f'm45-l-panel-{name}'),
                arms=arms, instances=[instance(r, inputs, job['kind'] == 'point') for r in rows], run=run)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS) + ['inputs'])
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--work', type=pathlib.Path, default=WORK)
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    p.add_argument('--repetitions', type=int, help='in place of the declared count: a cut, recorded in the ledger')
    p.add_argument('--only', help='comma-separated arm names: a cut, recorded in the ledger')
    a = p.parse_args()
    if a.list or not a.job:
        for name in ORDER + CONDITIONAL:
            j = JOBS[name]
            print(f"{name}: {j['reps']} repetitions at {j['workers']}, estimate {j['estimate']} s; "
                  + '; '.join(f"{arm} on {', '.join(r.split('/')[1] + '@' + r.split('/')[0] for r in rows)}"
                              for arm, rows in j['cells'].items()))
        total = sum(JOBS[n]['estimate'] for n in ORDER)
        print(f'declared ({len(ORDER)} jobs): {total} s = {total / 3600:.2f} h of {BUDGET / 3600:.1f} h; '
              f"conditional: {', '.join(CONDITIONAL)}")
        return
    if a.job == 'inputs':
        make_inputs(a.work)
        return
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions, a.only.split(',') if a.only else None),
                     indent=1))


if __name__ == '__main__':
    main()
