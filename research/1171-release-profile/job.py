#!/usr/bin/env python3
"""Writes the bench-job manifests of #1171's runtime arm: one tree, one binary per profile.

    job.py <f4|f4m35|field|matvec> <out.json> --agent <id> [--reps N] [--root DIR] [--arms P0 P1 ...]

Every arm is the same commit built with a different `CARGO_PROFILE_RELEASE_*` override
(`profiles.sh`, `build-arms.sh`). Arms rotate one place per repetition, so each profile is paired
with P0 inside every repetition of every cell.
"""
import argparse
import hashlib
import json
from pathlib import Path

COMMIT = '079cf302ecdf8c01db2b918c56a2bdb488fd710f'
PROFILES = {'P0': ('fat', 1), 'P1': ('thin', 16), 'P2': ('false', 16), 'P3a': ('false', 64),
            'P3b': ('false', 256), 'P4': ('thin', 1)}
BUILD = ('--features research-sigf4 --example sig_f4_study --example sparse_matvec_throughput '
         '--bench field_arithmetic --bench sparse_linear_algebra --bench linear_algebra')

# (field, name, engine): frozen M33 rows (research/m33-baseline/campaign.py ROWS) and M35's R3 fields.
# `f4` is the F4 engine under default options; `entry` is the dispatch entry point a caller gets.
F4_ROWS = [
    ('gf32003', 'mq-random-10', 'f4'), ('gf32003', 'mq-random-10', 'entry'),
    ('m31', 'mq-random-10', 'f4'), ('m31', 'katsura-11', 'entry'),
    ('gf32003', 'cyclic-7', 'f4'), ('gf32003', 'katsura-11', 'entry'),
    ('m31', 'eco-11', 'f4'), ('m31', 'eco-11', 'entry'),
    ('wide64', 'katsura-9', 'f4'), ('wide64', 'cyclic-7', 'f4'),
    ('wide64', 'katsura-11', 'entry'), ('wide64', 'eco-12', 'entry'),
]
# M35 panel rows (research/1162-m35-baseline/panel.json, regimes R2 and R3), read through `--catalog`.
M35_CATALOG_SHA = '7f8d5b7a35f346e11eac18b931845a03630e61ee543f29481e3acfa6c16b1444'  # catalog-digests.json
M35_ROWS = [('babybear', 'eco-12@babybear'), ('babybear', 'gen-chandrasekhar-h-11@babybear'),
            ('koalabear', 'katsura-12@koalabear'), ('w59', 'eco-12@w59')]
FIELDS = ['p31', 'p31_u32', 'p64', 'p31_koalabear', 'p64_goldilocks', 'p68', 'p68_mont', 'p254_bn254',
          'p255_bls12_381']


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def arm(root, pid, relative, argv):
    lto, cgu = PROFILES[pid]
    binary = sorted((root / f'{pid}-rt/release').glob(relative), key=lambda p: p.stat().st_mtime)[-1]
    return dict(
        name=pid, commit=COMMIT, binary=str(binary), sha256=sha(binary), argv=argv,
        build=dict(profile='release',
                   flags=f'CARGO_PROFILE_RELEASE_LTO={lto} CARGO_PROFILE_RELEASE_CODEGEN_UNITS={cgu}; opt-level 3; '
                         '-C target-cpu=x86-64-v3 (.cargo/config.toml); -C link-arg=-fuse-ld=mold; '
                         'RUSTC_WRAPPER="" CARGO_INCREMENTAL=0',
                   recipe=f'git archive {COMMIT} | tar -x; research/1171-release-profile/build-arms.sh: '
                          f'cargo build --release --locked {BUILD}'))


def manifest(kind, root, arms, reps, agent):
    run = dict(cpus='8-23', repetitions=reps, interleave='rotate', seeds=[0], retries=0)
    if kind == 'f4':
        argv = ['--field', '{field}', '--name', '{name}', '--engine', '{engine}', '--workers', '{workers}',
                '--digest-only', '--wall-s', '170']
        built = [arm(root, p, 'examples/sig_f4_study', argv) for p in arms]
        instances = [dict(name=f'{f}__{n}__{e}', params=dict(field=f, name=n, engine=e)) for f, n, e in F4_ROWS]
        run.update(workers=[1, 16], limits=dict(wall_seconds=200, kill_after_seconds=60, rss_bytes=17179869184,
                                                live_bytes=None))
    elif kind == 'f4m35':
        catalog = root / 'm35-catalog.json'
        assert sha(catalog) == M35_CATALOG_SHA, 'not the catalog research/1162-m35-baseline/catalog-digests.json names'
        argv = ['--catalog', '{input}', '--field', '{field}', '--name', '{name}', '--engine', 'entry', '--workers',
                '{workers}', '--digest-only', '--wall-s', '170']
        built = [arm(root, p, 'examples/sig_f4_study', argv) for p in arms]
        instances = [dict(name=n.replace('@', '__') + '__entry', params=dict(field=f, name=n), path=str(catalog),
                          sha256=M35_CATALOG_SHA) for f, n in M35_ROWS]
        run.update(workers=[1, 16], limits=dict(wall_seconds=200, kill_after_seconds=60, rss_bytes=17179869184,
                                                live_bytes=None))
    elif kind == 'field':
        # Criterion's own estimate is the figure; process wall is meaningless for this job.
        argv = ['--bench', '--noplot', '--warm-up-time', '0.2', '--measurement-time', '0.5', '--sample-size', '20',
                '/{name}$']
        built = [arm(root, p, 'deps/field_arithmetic-*[0-9a-f]', argv) for p in arms]
        instances = [dict(name=f, params=dict(name=f)) for f in FIELDS]
        run.update(workers=[1], limits=dict(wall_seconds=300, kill_after_seconds=30, rss_bytes=None, live_bytes=None))
    else:
        out = root / 'matvec'
        out.mkdir(exist_ok=True)
        built = [arm(root, p, 'examples/sparse_matvec_throughput',
                     ['--threads', '1,16', '--widths', '1,4', '--max-variables', '6', '--dram-mib', '64', '--l3-mib', '8',
                      '--bandwidth-mib', '64', '--reps', '3', '--min-ms', '20', '--csv',
                      f'{out}/{p}-{{rep}}.csv']) for p in arms]
        instances = [dict(name='sparse-matvec', params={})]
        run.update(workers=[16], limits=dict(wall_seconds=900, kill_after_seconds=30, rss_bytes=None,
                                                live_bytes=None))
    return dict(schema='bench-job-manifest-v1', mode='dev', context=dict(issue=1171, agent=agent), arms=built,
                instances=instances, run=run)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('kind', choices=['f4', 'f4m35', 'field', 'matvec'])
    p.add_argument('out')
    p.add_argument('--agent', required=True)
    p.add_argument('--reps', type=int, default=9)
    p.add_argument('--root', type=Path, default=Path('/buildcache/cargo-target/zeebra-1171'))
    p.add_argument('--arms', nargs='*', default=list(PROFILES))
    a = p.parse_args()
    Path(a.out).write_text(json.dumps(manifest(a.kind, a.root, a.arms, a.reps, a.agent), indent=1) + '\n')


if __name__ == '__main__':
    main()
