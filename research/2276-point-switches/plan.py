#!/usr/bin/env python3
"""M45 S, conversion and point-task switches (#2276, with #1981 and #1895): the jobs as declared
before any attempt.

    plan.py inputs --bin DIR --work DIR     # regenerate or copy the rows, check them, store them
    plan.py JOB --agent ID [--mode publication|dev] > jobs/JOB.json
    plan.py --list

Two binaries, neither built here: Z0's `m34_matrix` (`7c194615`) and the S tree's (`dc6cdf88`),
both taken from the pinned store by hash. `off` and every switch arm are the S tree's binary, so
on / off is one binary; on / z0 is across the two. `inputs.json` is what `inputs` wrote: each row's
record in the pinned store, with where its bytes came from. Rows a publication job of M44 read are
that job's bytes; the rest are regenerated from the campaign manifest at the S tree's commit, and
all are checked against the manifest's frozen identity.
"""
import argparse
import hashlib
import importlib.util
import json
import pathlib
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402
import campaign_record  # noqa: E402

JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
STORE = JOBS_ROOT / 'pinned' / 'sha256'
Z0 = ('7c194615dbc4f5d875fb2a78a1a71ddc3fdb3922',
      '15273c653ba9271fd4b7ece9b631dfbfdee45973d9f70e471308a4885489aa5a')
S = ('dc6cdf8892a8ada8ceb8f403dddd7a98cdca1bd0',
     'e252f5efbadf732d6206c0e29b7c3227f347fec58f2b16eadb46883db9fe2b2c')
GROBX = '2258840b3910cc08f684cd8623183edee5c96f29ad29a76fc3d8b05f2e456caa'
GROBX_PIN = ("grobx 0.202.1 (0ac297af): git archive bffdecae tools/external/grobx-driver (#2168); "
             "RUSTFLAGS='-C target-cpu=x86-64-v3' CARGO_INCREMENTAL=0 cargo build --release --locked")
TIER = 'discovery'
GIB = 1 << 30

D16807 = 'pt-poseidon2-rf2-rp3-s8014@goldilocks'
D2401 = 'pt-poseidon2-rf2-rp2-s0@goldilocks'
K13 = 'conv-katsura-13@wide64'
AIR1, AIR2 = 'poseidon2-air-chain-1@babybear', 'poseidon2-air-chain-2@babybear'
KB_POINT, KB_NONE = 'pt-poseidon2-rf2-rp2-s1@koalabear', 'pt-poseidon2-rf2-rp2-s0@koalabear'
PLANTED, PLANTED_M31 = 'mq-dense-18-s18@gf31', 'mq-dense-14-s14@m31'
DENSE = 'mq-full-11-s0@babybear'
CONTROLS = [D2401, KB_POINT, KB_NONE, PLANTED, PLANTED_M31, DENSE]

# row: ('job', id, sha256) for the bytes a publication job read, or ('generate',).
SOURCES = {
    D16807: ('job', '24eec3326b00', '81865d9ccc49'),   # M44 I's held-out point task
    K13: ('job', '4d1502c809bf', '4d8bbdd6ab5f'),      # M44 G
    AIR1: ('job', 'c5e70279d407', 'eb421da82bee'),     # M44 A's Z0 read
    AIR2: ('job', 'c5e70279d407', '33fcca7ff980'),
    DENSE: ('job', '95a5a066c982', 'f83ce82a0da9'),    # M44 I's guard row
    D2401: ('generate',), KB_POINT: ('generate',), KB_NONE: ('generate',),
    PLANTED: ('generate',), PLANTED_M31: ('generate',),
}

MOMENTS = ['--moment-certificate']
PARKED = ['--parked-products', '25000']
WALK = ['--conversion', 'classical', '--border-ceiling', '64G']


def route(name):
    return ['--point-route', name]


# job: task, rows, workers, repetitions, estimate s (child wall), attempt cap s, solver wall s
# (None: the discovery tier's 1,740 s, the command line Z0 and M44 read these rows with; the
# orchestrator's probes get a fiftieth of it), stages, arms. arm: (name, binary 'z0' | 's' | 'grobx', extra argv, workers or None for the job's).
JOBS = {
    # P1 and P2 where they claim: nine pairs, the complete route capped at 120 s (#1895).
    'air': dict(task='point', rows=[AIR1, AIR2], workers=[8, 32], reps=9, estimate=1500, cap=180,
                wall=120, stages=False, arms=[
                    ('z0', 'z0', [], None),
                    ('complete', 's', route('complete'), None),
                    ('orchestrated', 's', route('orchestrated'), None),
                    ('orchestrated-unprojected', 's', route('orchestrated-unprojected'), None),
                    ('projected', 's', route('projected'), None),
                    ('grobx-lex', 'grobx', [], None)]),
    # P1 and P2 where they could hurt: both Poseidon2 fields, a no-point seed, planted MQ, dense MQ.
    'controls': dict(task='point', rows=CONTROLS, workers=[8, 32], reps=9, estimate=1100, cap=1800,
                     wall=None, stages=False, arms=[
                         ('z0', 'z0', [], None),
                         ('complete', 's', route('complete'), None),
                         ('orchestrated', 's', route('orchestrated'), None),
                         ('orchestrated-unprojected', 's', route('orchestrated-unprojected'), None),
                         ('projected', 's', route('projected'), None)]),
    # P3 and P4 at D = 16,807 on the held-out seed. `p3p4-ww32` reads #1969's own bar (32 members
    # at most 0.75 of 16) and is the first arm to cut.
    'd16807': dict(task='point', rows=[D16807], workers=[16, 32], reps=3, estimate=6700, cap=1800,
                   wall=None, stages=True, arms=[
                       ('z0', 'z0', [], [32]),
                       ('off', 's', [], None),
                       ('p3', 's', MOMENTS, [32]),
                       ('p3p4', 's', MOMENTS + PARKED, None),
                       ('p3p4-ww32', 's', MOMENTS + PARKED + ['--wiedemann-workers', '32'], [32])]),
    # P3 and P4 at D = 2,401, which no pinned read holds.
    'd2401': dict(task='point', rows=[D2401], workers=[16, 32], reps=9, estimate=450, cap=1800,
                  wall=None, stages=True, arms=[
                      ('z0', 'z0', [], None),
                      ('off', 's', [], None),
                      ('p3', 's', MOMENTS, None),
                      ('p4', 's', PARKED, None),
                      ('p3p4', 's', MOMENTS + PARKED, None)]),
    # P5 on Katsura-13: the default route, which is Wiedemann's and never reads the switch, and
    # the forced walk under the border ceiling, where the stage runs (M43 V's arms).
    'k13': dict(task='lex', rows=[K13], workers=[16, 32], reps=3, estimate=1600, cap=1800,
                wall=None, stages=True, arms=[
                    ('z0', 'z0', [], None),
                    ('off', 's', ['--dependence-workers', '1'], None),
                    ('p5', 's', ['--dependence-workers', '16'], None),
                    ('walk-off', 's', WALK + ['--dependence-workers', '1'], None),
                    ('walk-p5', 's', WALK + ['--dependence-workers', '16'], None)]),
}
ORDER = ['air', 'controls', 'd16807', 'd2401', 'k13']


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def stored(digest, what):
    """The one file of a store object, re-hashed."""
    found = [p for p in (STORE / digest).iterdir()] if (STORE / digest).is_dir() else []
    if len(found) != 1 or sha(found[0]) != digest:
        raise SystemExit(f'{what}: {digest} is not in the pinned store')
    return str(found[0])


def put(path, note):
    out = subprocess.run([str(ROOT / 'tools' / 'pinned_store.py'), 'put', str(path), '--note', note],
                         capture_output=True, text=True)
    if out.returncode:
        raise SystemExit(f'pinned_store put {path}: {out.stderr.strip()}')


def make_inputs(bin_dir, work):
    m = json.loads(campaign.MANIFEST.read_text())
    by_id = {r['id']: r for r in m['rows']}
    campaign_record.head = lambda: S[0]
    campaign.permutation_corpus.head = lambda: S[0]
    out = {}
    frozen = {i['id']: i for i in json.loads((ROOT / 'research/2145-z0/z0.json').read_text())['inputs']}
    for rid, source in SOURCES.items():
        # M40's guard rows are not campaign rows: their identity is the record hash Z0 froze.
        row = by_id.get(rid) or dict(id=rid, source=dict(kind=None), identity=None)
        name = campaign.name(row)
        path = work / 'inputs' / (name.replace('/', '__') + '.record.json')
        path.parent.mkdir(parents=True, exist_ok=True)
        if source[0] == 'job':
            kept = JOBS_ROOT / source[1] / 'inputs' / name.replace('/', '__') / 'record' / 'record.json'
            if not sha(kept).startswith(source[2]):
                raise SystemExit(f'{kept}: not the record job {source[1]} read')
            shutil.copyfile(kept, path)
            record = next(r for r in json.loads(path.read_text()) if r['id'] == rid)
            origin = f'job {source[1]}\'s copy'
        else:
            record = campaign.build(row, bin_dir)
            if record is None:
                raise SystemExit(f'{rid}: its generator is not under --bin')
            path.write_text(json.dumps([record]))
            origin = f'regenerated at {S[0][:8]} from research/1442-campaign/manifest.json'
        digest = sha(path)
        if row['identity'] is None:
            if frozen[rid]['record_sha256'] != digest:
                raise SystemExit(f'{rid}: not the record research/2145-z0/z0.json froze')
        else:
            campaign.check_identity(row, record)
        put(path, f'M45 S #2276 input {rid} (record), {origin}')
        out[rid] = dict(name=name, sha256=digest, path=stored(digest, rid), origin=origin,
                        normalized_input_digest=(row['identity'] or {}).get('normalized_input_digest'))
        if rid in (AIR1, AIR2):
            out[rid]['grobx_lex'] = {}
            for workers in JOBS['air']['workers']:
                request = path.with_name(name.replace('/', '__') + f'.grobx_lex_t{workers}.json')
                limits = dict(wall_seconds=JOBS['air']['cap'], rss_bytes=64 * GIB)
                request.write_text(json.dumps(z0_1804().grobx_request(record, 'lex', workers, limits)))
                put(request, f'M45 S #2276 input {rid} (grobx lex request, {workers} threads), from that record')
                out[rid]['grobx_lex'][str(workers)] = dict(sha256=sha(request), path=stored(sha(request), rid))
    (HERE / 'inputs.json').write_text(json.dumps(out, indent=1, sort_keys=True) + '\n')


def z0_1804():
    spec = importlib.util.spec_from_file_location('z0_1804', ROOT / 'research' / '1804-z0' / 'manifest.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def instance(rid, inputs, grobx):
    i = inputs[rid]
    files = dict(record=dict(path=i['path'], sha256=i['sha256']))
    if grobx:
        files.update({f'grobx_lex_t{w}': v for w, v in i['grobx_lex'].items()})
    for f in files.values():
        if sha(f['path']) != f['sha256']:
            raise SystemExit(f"{f['path']}: not the stored input of {rid}")
    return dict(name=i['name'], params=dict(id=rid), inputs=files)


def zeebra_arm(m, job, name, which, extra, workers):
    commit, digest = Z0 if which == 'z0' else S
    wall = job['wall'] or m['tiers'][TIER]['solver_wall_seconds']
    flags = campaign.flags(m, TIER, 'adaptive')
    flags[flags.index('--wall-s') + 1] = str(wall)
    argv = (['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', job['task']]
            + flags + (['--stages'] if job['stages'] else []) + extra)
    arm = dict(name=name, commit=commit, binary=stored(digest, name), sha256=digest, library='zeebra',
               configuration='dispatcher', argv=argv,
               build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                          recipe=f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                                 'cargo build --release --locked -j24 --example m34_matrix (empty target dir)'))
    if workers:
        arm['workers'] = workers
    return arm


def grobx_arm(job, workers):
    """grobx's lex pipeline as M42 A and M43 F read it: the pinned driver on a lex request with
    exact reduction, one arm a worker count because the request states its threads."""
    arm = dict(name=f'grobx-lex-w{workers}', commit='0ac297af76c594162e0de80578be9a84e0d3d795',
               binary=stored(GROBX, 'grobx'), sha256=GROBX, library='grobx', library_version='0.202.1',
               configuration='lex, exact reduction', workers=[workers],
               build=dict(profile='release', flags='thin LTO, codegen-units 16, -C target-cpu=x86-64-v3',
                          recipe=GROBX_PIN, comparand=GROBX_PIN),
               argv=['{inputs[grobx_lex_t' + str(workers) + ']}'])
    return arm


def manifest(name, agent, mode):
    job = JOBS[name]
    m = json.loads(campaign.MANIFEST.read_text())
    inputs = json.loads((HERE / 'inputs.json').read_text())
    arms = [zeebra_arm(m, job, n, b, extra, w) for n, b, extra, w in job['arms'] if b != 'grobx']
    arms += [grobx_arm(job, w) for n, b, _, _ in job['arms'] if b == 'grobx' for w in job['workers']]
    t = m['tiers'][TIER]
    limits = dict(wall_seconds=job['cap'], kill_after_seconds=60, live_bytes=None,
                  rss_bytes=t['rss_bytes'], memory_max_bytes=t['rss_bytes'] + 4 * GIB,
                  output_bytes=1 << 30, aggregate_wall_seconds=job['estimate'] + job['cap'] + 60)
    run = dict(workers=job['workers'], cpus='8-39', placement='whole-ccd', repetitions=job['reps'],
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=600, limits=limits)
    return dict(schema='bench-job-manifest-v1', mode=mode,
                context=dict(issue=2276, agent=agent, job=f'm45-s-point-{name}'),
                arms=arms, instances=[instance(r, inputs, name == 'air') for r in job['rows']], run=run)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS) + ['inputs'])
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--bin', type=pathlib.Path)
    p.add_argument('--work', type=pathlib.Path)
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    if a.list or not a.job:
        total = 0
        for name in ORDER:
            j = JOBS[name]
            total += j['estimate']
            print(f"{name}: {j['reps']} repetitions, estimate {j['estimate']} s, attempt cap {j['cap']} s, "
                  f"workers {j['workers']}; arms {', '.join(x[0] for x in j['arms'])}; "
                  f"rows {', '.join(j['rows'])}")
        print(f'total estimate {total} s = {total / 3600:.2f} h')
        return
    if a.job == 'inputs':
        if not (a.bin and a.work):
            p.error('inputs needs --bin and --work')
        make_inputs(a.bin, a.work)
        return
    print(json.dumps(manifest(a.job, a.agent, a.mode), indent=1))


if __name__ == '__main__':
    main()
