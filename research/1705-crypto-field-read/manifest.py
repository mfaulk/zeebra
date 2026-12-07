#!/usr/bin/env python3
"""Write the inputs and a bench-job manifest for the cryptographic-field read (#1705).

    manifest.py --catalog catalog.json --inputs DIR --zeebra BIN --grobx BIN --agent ID

`--catalog` is #1189's catalog (`../1189-ao-field-panel/catalog.py build`, SHA-256 checked below).
Every instance is one of its structured rows at BabyBear, KoalaBear, Mersenne31 or Goldilocks, and
gets a one-record catalog for `m34_matrix` and grobx requests for its default and
`exact_reduction` routes at 1 and 8 threads. The binaries are M40's: F (`420b39ee`) and the grobx
0.202.1 driver of M40's jobs, so these ratios sit beside the README chart's.
"""
import argparse
import hashlib
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import m34_public_corpus as public  # noqa: E402

CATALOG_SHA256 = 'fe3a480f13631060'  # prefix of #1189's catalog-digests.json catalog_sha256
F = '420b39ee'
F_SHA256 = '8450f54412a766490820249d27fadcb2561b5ead189c3fa0e8d3e428c06e2be7'
GROBX = '0ac297af76c594162e0de80578be9a84e0d3d795'
GROBX_SHA256_PREFIX = '9d23bd71'
FIELDS = ('babybear', 'koalabear', 'm31', 'goldilocks')
WORKERS = (1, 8, 16)
THREADS = (1, 8)
WALL_S = 300
GROBX_FLAGS = 'thin LTO, codegen-units 16, -C target-cpu=x86-64-v3'
GROBX_RECIPE = ("grobx 0.202.1: git archive ddee8418 tools/external/grobx-driver; "
                "RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build --release --locked (M40 package A)")


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def grobx_request(record, threads, exact):
    request = dict(variables=record['variables'], modulus=int(record['field']['characteristic']),
                   order='grevlex', workers=threads, generators=public.generator_texts(record),
                   mode='raw', digest_only=True, wall_ns=WALL_S * 10**9, rss_bytes=16 * 2**30)
    if exact:
        request['exact_reduction'] = True
    return request


def instance(record, inputs):
    field = record['id'].split('@')[1]
    out = inputs / field / record['id'].split('@')[0]
    out.mkdir(parents=True, exist_ok=True)
    files = {'record': 'record.json'}
    (out / 'record.json').write_text(json.dumps([record]))
    for t in THREADS:
        for exact in (False, True):
            key = f'grobx{"_exact" if exact else ""}_t{t}'
            files[key] = f'{key}.json'
            (out / files[key]).write_text(json.dumps(grobx_request(record, t, exact)))
    return dict(name=f'{field}/{record["id"].split("@")[0]}', params=dict(id=record['id']),
                inputs={k: dict(path=str(out / f), sha256=sha(out / f)) for k, f in files.items()})


def zeebra(binary):
    return dict(name='zeebra-exact', commit=F, binary=binary, sha256=sha(binary),
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=f'git archive {F} | tar -x; RUSTC_WRAPPER="" '
                                  'CARGO_INCREMENTAL=0 cargo build --release --locked '
                                  '--example m34_matrix (M40 F, tag measured/1657-f)'),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                      '--wall-s', str(WALL_S), '--engine', 'adaptive'],
                workers=list(WORKERS), library='zeebra')


def grobx(name, binary, key, threads):
    return dict(name=name, commit=GROBX, binary=binary, sha256=sha(binary),
                build=dict(profile='release', flags=GROBX_FLAGS, recipe=GROBX_RECIPE,
                           comparand=GROBX_RECIPE),
                argv=['{inputs[' + key + ']}'], workers=[threads], library='grobx',
                library_version='0.202.1')


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--catalog', type=pathlib.Path, required=True)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    p.add_argument('--zeebra', required=True)
    p.add_argument('--grobx', required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--repetitions', type=int, default=3)
    p.add_argument('--mode', choices=('publication', 'dev'), default='publication')
    p.add_argument('--ids', help='comma-separated record ids, for a pricing probe')
    a = p.parse_args()
    if not sha(a.catalog).startswith(CATALOG_SHA256):
        p.error(f'{a.catalog} is not #1189\'s catalog')
    if sha(a.zeebra) != F_SHA256:
        p.error(f'{a.zeebra} is not M40\'s F binary')
    if not sha(a.grobx).startswith(GROBX_SHA256_PREFIX):
        p.error(f'{a.grobx} is not M40\'s grobx driver')
    records = [r for r in json.loads(a.catalog.read_text()) if r['id'].split('@')[1] in FIELDS]
    if a.ids:
        wanted = set(a.ids.split(','))
        records = [r for r in records if r['id'] in wanted]
    arms = [zeebra(a.zeebra)]
    for t in THREADS:
        arms.append(grobx(f'grobx-exact-t{t}', a.grobx, f'grobx_exact_t{t}', t))
        arms.append(grobx(f'grobx-t{t}', a.grobx, f'grobx_t{t}', t))
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode=a.mode,
        context=dict(issue=1705, agent=a.agent, job='crypto-field-read'),
        arms=arms, instances=[instance(r, a.inputs) for r in records],
        run=dict(workers=sorted(set(WORKERS) | set(THREADS)), cpus='8-23',
                 repetitions=a.repetitions, interleave='rotate', seeds=[0], retries=0,
                 mode_wait_seconds=3600,
                 limits=dict(wall_seconds=WALL_S + 30, kill_after_seconds=30,
                             rss_bytes=17179869184, live_bytes=None,
                             output_bytes=1073741824))), indent=1))


if __name__ == '__main__':
    main()
