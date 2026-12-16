#!/usr/bin/env python3
"""The jobs of M44 package D's P620 validation (#2157), as declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] > job.json
    plan.py --list

Every `main-*` arm is one `m34_matrix` binary, built once from one tree, driven by flags. Z0 is
M43's `9b61b171`, read with the binaries package A pinned (#2145) and never rebuilt. The grobx arms
are package A's: `comparand_arm` (Z0's) driving the #2168 grobx driver; `grobx-plain` runs the same
driver through `grobx-plain.sh`, which adds `signatures: false`.
"""
import argparse
import hashlib
import json
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent
A_JOB = ROOT.parent / '2145-z0/jobs/air-c5e70279d407.json'
GUARD_JOB = ROOT.parent / '2018-pair-update-guards/jobs/59f4a9dd4a55.json'
WORK = pathlib.Path('/buildcache/cargo-target/zeebra-2157')
Z0_COMMIT = '9b61b17146f98443ad2b1c0fb4346b9183c4b0ba'
Z0 = ('/buildcache/cargo-target/zeebra-1908/target/release/examples/m34_matrix',
      '61f7bcd6325621e30eeca157622b8a718949c6ef24d688bff03cd03929e4da36')
Z0H = ('/buildcache/cargo-target/zeebra-2145/target-h3/release/examples/m34_matrix',
       'fca464a8e397000211bc38db1faf9e063beb14cfddb2587d4610899b6686750b')
Z0_ARM = ('/buildcache/cargo-target/zeebra-1908/target/release/examples/comparand_arm',
          '58ac8f0976b1b8ec7c5bc42dc420cf37e3310835d919640ea24bde37ff29790a')
GROBX = ('/buildcache/cargo-target/zeebra-2151/comparands/grobx-driver',
         '2258840b3910cc08f684cd8623183edee5c96f29ad29a76fc3d8b05f2e456caa')
PLAIN = WORK / 'comparands/grobx-plain.sh'
# The tree the main-* arms were built from, and the pinned copy of its binary (see README.md).
MAIN_COMMIT = ''  # read from the pin file at plan time
MAIN_PIN = WORK / 'pinned/m34_matrix-main'

H1, H2, H3 = (f'babybear/poseidon2-air-chain-{h}' for h in (1, 2, 3))
KATSURA, CYCLIC = 'm31/katsura-11', 'm31/cyclic-7'

# Option flags of `m34_matrix`, by arm suffix. #1936's one-lcm update has no flag: it is in every
# main-* arm, and `sparse_leads` replaces it above 32 variables.
FLAGS = {
    'default': [],
    'leads': ['--sparse-pair-leads'],
    'ordered': ['--ordered-row-insert'],
    'indexed': ['--indexed-term-sort'],
    'symbolic': ['--sparse-symbolic'],
    'ordered-indexed': ['--ordered-row-insert', '--indexed-term-sort'],
    'leads-ordered-indexed': ['--sparse-pair-leads', '--ordered-row-insert', '--indexed-term-sort'],
    'all-four': ['--sparse-pair-leads', '--ordered-row-insert', '--indexed-term-sort', '--sparse-symbolic'],
}
ALL3 = 'leads-ordered-indexed'

# job: rows, repetitions, estimate in s (see README.md), attempt cap s, arms.
# arm: (name, workers, rows or None for all the job's rows). `main-X[-stages]` takes FLAGS[X].
AIR = [H1, H2, H3]
JOBS = {
    # Required. Z0, the defaults, each pair/representation change and their combination, against
    # grobx's default and plain F4. Individual options are in `air-single`.
    'air-main': dict(rows=AIR, reps=7, cap=600, kind='air', arms=[
        ('z0', [1, 8, 32], [H1, H2]), ('z0h', [1, 8, 32], None),
        ('main-default', [1, 8, 32], None), ('main-leads', [1, 8, 32], None),
        ('main-ordered-indexed', [1, 8, 32], None), (f'main-{ALL3}', [1, 8, 32], None),
        ('grobx-gb', [1, 8, 32], None), ('grobx-plain', [1, 8, 32], None)]),
    # Required. Each option alone, and all four, beside Z0 and the defaults.
    'air-single': dict(rows=AIR, reps=7, cap=600, kind='air', arms=[
        ('z0h', [1, 8, 32], None), ('main-default', [1, 8, 32], None),
        ('main-ordered', [1, 8, 32], None), ('main-indexed', [1, 8, 32], None),
        ('main-symbolic', [1, 8, 32], None), ('main-all-four', [1, 8, 32], None)]),
    # Required. Stage clocks (`--stages`): where each combination moves the call.
    'air-stages': dict(rows=AIR, reps=3, cap=600, kind='air', arms=[
        ('z0h-stages', [1, 8, 32], None), ('main-default-stages', [1, 8, 32], None),
        ('main-leads-stages', [1, 8, 32], None), ('main-ordered-indexed-stages', [1, 8, 32], None),
        (f'main-{ALL3}-stages', [1, 8, 32], None), ('main-all-four-stages', [1, 8, 32], None)]),
    # Required. Narrow controls on conventional F4: Cyclic-7 (where #1936 failed its guard) and
    # Katsura-11. `leads`, `symbolic` install above 32 variables only, so on these rows they are
    # level by construction; `ordered-indexed` is the guard (at most 1.02x).
    'narrow': dict(rows=[CYCLIC, KATSURA], reps=15, cap=300, kind='narrow', arms=[
        ('z0', [1, 8, 32], None), ('main-default', [1, 8, 32], None), ('main-leads', [1, 8, 32], None),
        ('main-ordered-indexed', [1, 8, 32], None), (f'main-{ALL3}', [1, 8, 32], None),
        ('main-all-four', [1, 8, 32], None)]),
    # Optional: a second session of `air-main`, which makes the comparand cells scoreable (m44-z0.md
    # section 1.7 item 3). Run it after #2201's gate has merged to read that tree beside this one.
    'air-repeat': dict(rows=AIR, reps=7, cap=600, kind='air', arms=None),
}
JOBS['air-repeat']['arms'] = JOBS['air-main']['arms']


# Cost model of one repetition, from #2145's Z0 medians (call s at 1/8/32 workers, per height) and
# process overheads (input read, verifier); `main-*` arms are charged at the fraction of Z0's call
# that the smoke at one worker (dev, loaded host) showed, rounded up. Used only for the budget.
Z0_CALL = {1: (2.06, 1.90, 1.95), 2: (14.6, 11.4, 12.4), 3: (42.7, 31.7, 36.3)}
OVERHEAD = {1: 3, 2: 9, 3: 17}
GROBX_WALL = {1: 3.2, 2: 10.7, 3: 21.8}
SCALE = {'default': .85, 'leads': .65, 'ordered': .75, 'indexed': .95, 'symbolic': .95,
         'ordered-indexed': .65, ALL3: .45, 'all-four': .4}


def repetition_seconds(job):
    total = 0.0
    for name, workers, rows in job['arms']:
        base = name[:-len('-stages')] if name.endswith('-stages') else name
        for w in workers:
            for row in rows or job['rows']:
                if job['kind'] == 'narrow':
                    total += (7.5 if row == KATSURA and w == 1 else 1.6 if row == KATSURA else 0.3) + 1
                    continue
                h = AIR.index(row) + 1
                if base.startswith('grobx-'):
                    total += GROBX_WALL[h]
                    continue
                scale = 1.0 if base in ('z0', 'z0h') else SCALE[base[len('main-'):]]
                total += Z0_CALL[h][(1, 8, 32).index(w)] * scale + OVERHEAD[h] * (1 if scale == 1 else .6)
                total += 3 if name.endswith('-stages') else 0
    return total


for _job in JOBS.values():
    _job['est'] = int(1.15 * _job['reps'] * repetition_seconds(_job))


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def pinned(path, digest):
    if sha(path) != digest:
        raise SystemExit(f'{path}: SHA-256 is not {digest}')
    return str(path)


def instances_of(manifest, names):
    items = {i['name']: i for i in json.loads(manifest.read_text())['instances']}
    out = []
    for name in names:
        item = items[name]
        record = item['inputs']['record']
        if sha(record['path']) != record['sha256']:
            raise SystemExit(f'{record["path"]}: not the record of {name}')
        out.append(item)
    return out


def air_argv():
    arms = json.loads(A_JOB.read_text())['arms']
    return list(next(a for a in arms if a['name'] == 'zeebra-z0')['argv'])


def narrow_argv(wall):
    return ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--engine', 'f4',
            '--task', 'gb', '--live-budget-mb', '68720', '--matrix-side', '100000000', '--wall-s', str(wall)]


def with_wall(argv, wall):
    argv = list(argv)
    argv[argv.index('--wall-s') + 1] = str(wall)
    return argv


def arm_of(name, workers, rows, job):
    kind, cap = job['kind'], job['cap']
    staged = name.endswith('-stages')
    base = name[:-len('-stages')] if staged else name
    wall = cap - 60
    if kind == 'air':
        argv = with_wall(air_argv(), wall)
    else:
        argv = narrow_argv(wall)
    if staged:
        argv += ['--stages', '--heartbeat', '{heartbeat}']
    common = dict(name=name, library='zeebra', configuration='dispatcher', contract='T-GB', workers=workers)
    if base.startswith('grobx-'):
        arm = [a for a in json.loads(A_JOB.read_text())['arms'] if a['name'] == 'grobx-gb'][0]
        arm = dict(arm, name=name, workers=workers, binary=pinned(*Z0_ARM), sha256=Z0_ARM[1])
        argv = list(arm['argv'])
        argv[argv.index('--wall-s') + 1] = str(wall)
        driver = pinned(*GROBX)
        build = dict(arm['build'])
        if base == 'grobx-plain':
            driver = str(PLAIN)
            build['comparand'] += f'; run through {PLAIN} (sha256 {sha(PLAIN)}), which adds signatures:false'
        argv[argv.index('--binary') + 1] = driver
        argv[argv.index('--work-dir') + 1] = f'{WORK}/work/{job["label"]}/{name}/{{instance}}-{{workers}}-{{rep}}'
        arm.update(argv=argv, build=build)
    elif base in ('z0', 'z0h'):
        binary, digest = (Z0 if base == 'z0' else Z0H)
        recipe = (f'git archive {Z0_COMMIT} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release '
                  '--locked -j24 --example m34_matrix')
        if base == 'z0h':
            recipe = 'zeebra-z0h of #2145: ' + recipe + ' with research/2145-z0/h3.patch'
        arm = dict(common, binary=pinned(binary, digest), sha256=digest, commit=Z0_COMMIT, argv=argv,
                   build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)', recipe=recipe))
    else:
        option = base[len('main-'):]
        if option not in FLAGS:
            raise SystemExit(f'no option set {option}')
        arm = dict(common, binary=pinned(MAIN_PIN, sha(MAIN_PIN)), sha256=sha(MAIN_PIN), commit=MAIN_COMMIT,
                   argv=argv + FLAGS[option],
                   build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                              recipe=f'git archive {MAIN_COMMIT} | tar -x (this tree; CARGO_TARGET_DIR={WORK}/target); RUSTC_WRAPPER="" '
                                     'CARGO_INCREMENTAL=0 cargo build --release --locked -j24 --example m34_matrix'))
    if rows:
        arm['instances'] = rows
    return arm


def main():
    global MAIN_COMMIT
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    if a.list or not a.job:
        for name, j in JOBS.items():
            n = sum(len(w) * (len(r) if r else len(j['rows'])) for _, w, r in j['arms'])
            print(f"{name}: {j['reps']} repetitions, {n} cells a repetition, estimate {j['est']} s "
                  f"({j['est'] / 3600:.2f} h), arms {', '.join(x[0] for x in j['arms'])}")
        return
    job = dict(JOBS[a.job], label=a.job)
    MAIN_COMMIT = (WORK / 'pinned/COMMIT').read_text().strip()
    if job['kind'] == 'air':
        instances = instances_of(A_JOB, job['rows'])
    else:
        instances = instances_of(GUARD_JOB, job['rows'])
    wanted = {x['name'] for x in instances}
    if wanted != set(job['rows']):
        raise SystemExit(f'rows missing: {sorted(set(job["rows"]) - wanted)}')
    arms = [arm_of(n, w, r, job) for n, w, r in job['arms']]
    base = json.loads(A_JOB.read_text())['run']
    limits = dict(base['limits'], wall_seconds=job['cap'], aggregate_wall_seconds=job['est'] + job['cap'])
    run = dict(base, workers=sorted({w for _, ws, _ in job['arms'] for w in ws}), cpus='8-39',
               placement='whole-ccd', repetitions=job['reps'], interleave='rotate', seeds=[0], retries=0,
               mode_wait_seconds=600, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=2157, agent=a.agent, job=f'm44-d-{a.job}'),
                          arms=arms, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
