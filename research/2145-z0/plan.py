#!/usr/bin/env python3
"""The jobs of M44 package A's Z0 reads (#2145), as declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] > job.json
    plan.py --list

Z0 is M43's Z0, `9b61b171`, read with the binaries M43 package A built (`/buildcache/cargo-target/
zeebra-1908`, never rebuilt). Each job reads only a reference M44 needs and M43 did not record in
publication mode. Rows, kept records, limits and command lines are package A's, from its jobs under
/buildcache/bench-jobs and checked by hash. AIR chain height 3 is the record M43 F froze; the Z0
runner has no 910-variable BabyBear instantiation, so `zeebra-z0h` is Z0's library under a runner
whose only change is that shape (`Z0H_PATCH`), read beside `zeebra-z0` on heights 1 and 2 as its
control. `grobx-gb` is Z0's `comparand_arm` driving the grobx driver of #2168, the first pin that
reads heights 3 and 4.
"""
import argparse
import hashlib
import json
import pathlib
import sys

JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
Z0_DIR = pathlib.Path('/buildcache/cargo-target/zeebra-1908')
WORK = pathlib.Path('/buildcache/cargo-target/zeebra-2145')
Z0 = '9b61b17146f98443ad2b1c0fb4346b9183c4b0ba'
Z0_M34 = (Z0_DIR / 'target/release/examples/m34_matrix', '61f7bcd6325621e30eeca157622b8a718949c6ef24d688bff03cd03929e4da36')
Z0_ARM = (Z0_DIR / 'target/release/examples/comparand_arm', '58ac8f0976b1b8ec7c5bc42dc420cf37e3310835d919640ea24bde37ff29790a')
Z0H_M34 = WORK / 'target-h3/release/examples/m34_matrix'
Z0H_PATCH = (WORK / 'src/h3.patch', '1566d90065f4220fa29ac7083ffc80a737b6d201d678d06a3b8db197aa005053')
GROBX = (pathlib.Path('/buildcache/cargo-target/zeebra-2151/comparands/grobx-driver'),
         '2258840b3910cc08f684cd8623183edee5c96f29ad29a76fc3d8b05f2e456caa')
GROBX_PIN = ("grobx 0.202.1 (0ac297af): git archive bffdecae tools/external/grobx-driver (#2168); "
             "RUSTFLAGS='-C target-cpu=x86-64-v3' CARGO_INCREMENTAL=0 cargo build --release --locked")

# Package A's jobs: the AIR chain at heights 1 and 2, the point task, Poseidon2 R_P = 3, the planted
# MQ-20 rows (for the comparand arm's line). Height 3 is M43 F's zeebra job, which kept its record.
AIR, POINT, POSEIDON, PLANTED, FRONTIER = 'b7110f065937', '5bc0aab1256c', '1804c4a25f61', 'b67448f651aa', 'ce7e3fae89e3'
H1, H2, H3 = ('babybear/poseidon2-air-chain-1', 'babybear/poseidon2-air-chain-2', 'babybear/poseidon2-air-chain-3')
P2, PT = 'goldilocks/poseidon2-rf2-rp3-s0', 'goldilocks/pt-poseidon2-rf2-rp3-s0'

# job: (sources and rows, repetitions, budget s, arms). The budget is the estimate plus one attempt's
# cap, which the journal charges ahead. arm: (name, workers, rows or None for the job's).
JOBS = {
    # AIR heights 1-3 at 1, 8 and 32 workers: package D's reference (plan §3 D).
    'air': ([(AIR, [H1, H2]), (FRONTIER, [H3])], 3, 4800,
            [('zeebra-z0', [1, 8, 32], [H1, H2]), ('zeebra-z0h', [1, 8, 32], None),
             ('zeebra-z0h-stages', [1, 8, 32], None), ('grobx-gb', [1, 8, 32], None)]),
    # Goldilocks R_P = 3: the basis and the point task, stages separated, at 16 and 32 (plan §3 G).
    'point': ([(POINT, [PT]), (POSEIDON, [P2])], 3, 5400,
              [('zeebra-point', [16, 32], [PT]), ('zeebra-gb', [16, 32], [P2])]),
}


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def pinned(path, digest):
    if sha(path) != digest:
        raise SystemExit(f'{path}: SHA-256 is not {digest}')
    return str(path)


def instances_of(source, rows):
    base = JOBS_ROOT / source
    out = []
    for item in json.loads((base / 'manifest.json').read_text())['instances']:
        if item['name'] not in rows:
            continue
        record = item['inputs']['record']
        kept = base / 'inputs' / item['name'].replace('/', '__') / 'record' / pathlib.Path(record['path']).name
        if not kept.is_file() or sha(kept) != record['sha256']:
            raise SystemExit(f'{kept}: not the record of {item["name"]}')
        out.append(dict(item, inputs=dict(record=dict(path=str(kept), sha256=record['sha256']))))
    return out


def base_arm(job, name):
    for arm in json.loads((JOBS_ROOT / job / 'manifest.json').read_text())['arms']:
        if arm['name'] == name:
            return dict(arm)
    raise SystemExit(f'{job} has no arm {name}')


def arm_of(name, workers, rows, label):
    recipe = (f'git archive {Z0} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
              'cargo build --release --locked -j24 --example m34_matrix')
    if name == 'grobx-gb':
        arm = base_arm(PLANTED, name)
        pinned(*Z0_ARM)
        argv = list(arm['argv'])
        argv[argv.index('--binary') + 1] = pinned(*GROBX)
        argv[argv.index('--work-dir') + 1] = f'{WORK}/work/comparand/{label}/grobx/{{instance}}-{{workers}}-{{rep}}'
        arm.update(argv=argv, build=dict(arm['build'], comparand=f'{GROBX_PIN}; {GROBX[0]}, sha256 {GROBX[1]}'))
    elif name == 'zeebra-point':
        arm = base_arm(POINT, name)
        arm.update(binary=pinned(*Z0_M34))
    else:
        arm = base_arm(AIR if name != 'zeebra-gb' else POSEIDON, 'zeebra-gb')
        argv = list(arm['argv'])
        if name.endswith('-stages'):
            argv += ['--stages', '--heartbeat', '{heartbeat}']
        if name.startswith('zeebra-z0h'):
            pinned(*Z0H_PATCH)
            binary = str(Z0H_M34)
            recipe = (f'git archive {Z0} | tar -x; patch -p1 < {Z0H_PATCH[0]} (sha256 {Z0H_PATCH[1]}: '
                      'BabyBear gains 910 variables in full_shapes!); RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                      'cargo build --release --locked -j24 --example m34_matrix')
        else:
            binary = pinned(*Z0_M34)
        arm.update(name=name, binary=binary, sha256=sha(binary), argv=argv)
    arm.update(commit=Z0, library=arm.get('library', 'zeebra'))
    if arm['library'] == 'zeebra':
        arm['build'] = dict(arm['build'], recipe=recipe)
    arm['workers'] = workers
    arm.pop('instances', None)
    if rows:
        arm['instances'] = rows
    return arm


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    if a.list or not a.job:
        for name, (sources, repetitions, budget, arms) in JOBS.items():
            rows = [r for _, rs in sources for r in rs]
            print(f"{name}: {repetitions} repetitions, budget {budget} s; "
                  f"arms {', '.join(f'{n} at {w}' for n, w, _ in arms)}; rows {', '.join(rows)}")
        return
    sources, repetitions, budget, arms = JOBS[a.job]
    instances = [item for source, rows in sources for item in instances_of(source, rows)]
    wanted = {r for _, rows in sources for r in rows}
    if {item['name'] for item in instances} != wanted:
        raise SystemExit(f'rows not in the base jobs: {sorted(wanted - {i["name"] for i in instances})}')
    run = json.loads((JOBS_ROOT / sources[0][0] / 'manifest.json').read_text())['run']
    limits = dict(run['limits'], aggregate_wall_seconds=budget)
    built = [arm_of(name, workers, only, a.job) for name, workers, only in arms]
    run = dict(run, workers=sorted({w for _, workers, _ in arms for w in workers}), cpus='8-39',
               placement='whole-ccd', repetitions=repetitions, interleave='rotate', seeds=[0], retries=0,
               mode_wait_seconds=600, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=2145, agent=a.agent, job=f'm44-a-{a.job}'),
                          arms=built, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
