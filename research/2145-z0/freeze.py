#!/usr/bin/env python3
"""Verify M44's Z0 on the bench host and write its manifest (#2145).

    freeze.py > z0.json

Every binary is hashed where it lies and every input record where a bench job kept it; a mismatch
exits 2 and writes nothing. Routes are the ones M43's publication records report for Z0's arms
(`research/1911-integration/records.jsonl.gz`) and, for the AIR chain, this study's records.
"""
import gzip
import hashlib
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
JOBS = pathlib.Path('/buildcache/bench-jobs')
Z0_DIR = pathlib.Path('/buildcache/cargo-target/zeebra-1908')
WORK = pathlib.Path('/buildcache/cargo-target/zeebra-2145')
Z0 = '9b61b17146f98443ad2b1c0fb4346b9183c4b0ba'

BINARIES = {
    'm34_matrix': (Z0_DIR / 'target/release/examples/m34_matrix', '61f7bcd6325621e30eeca157622b8a718949c6ef24d688bff03cd03929e4da36'),
    'comparand_arm': (Z0_DIR / 'target/release/examples/comparand_arm', '58ac8f0976b1b8ec7c5bc42dc420cf37e3310835d919640ea24bde37ff29790a'),
    'm33_qualify': (Z0_DIR / 'target/release/examples/m33_qualify', '884e5c886beb93fdd51de07769b005f799d7c4caf4f39e0bf5c476e1ad6c6a38'),
    'air_chain': (Z0_DIR / 'target/release/examples/air_chain', 'a3b5a2e33dc5bcd1fb57a558ac81d49c22984823f7d43d9fdbe3d7299fd329e0'),
    'sig_f4_study (research-sigf4)': (Z0_DIR / 'target-sigf4/release/examples/sig_f4_study', 'bd4e96edef6a1d227b1945b65f3fc87f45d1f72393c4de9add571ed2fa45c867'),
    'm33_qualify (research-sigf4)': (Z0_DIR / 'target-sigf4/release/examples/m33_qualify', 'b343fca25ee65bde5370fd4486373a8a10329d189290f5914e3a7accb4869615'),
    'air_chain (research-sigf4)': (Z0_DIR / 'target-sigf4/release/examples/air_chain', '8570039bb7113435e2c804a361539062b1b144d8037c1f04b35f86e6d8d5d002'),
    'm34_matrix (research-sigf4)': (Z0_DIR / 'target-sigf4/release/examples/m34_matrix', 'b99634b161edb4abcfa10cdf0f2a34601484d81c58cfe1dfd962f6c322f85e95'),
}
HARNESS = {
    'm34_matrix, 910-variable BabyBear shape (zeebra-z0h)': WORK / 'target-h3/release/examples/m34_matrix',
    'h3.patch (the only change to the archive)': WORK / 'src/h3.patch',
}
COMPARANDS = {
    'grobx 0.202.1 0ac297af, M40 package A driver (M43 rows)': (
        Z0_DIR / 'comparands/grobx-driver', '9d23bd7193018b872bf928b75820413a5d93491a8d0f168f1a88e5135a5dc89f'),
    'grobx 0.202.1 0ac297af, driver of #2168 at bffdecae (AIR chain)': (
        pathlib.Path('/buildcache/cargo-target/zeebra-2151/comparands/grobx-driver'),
        '2258840b3910cc08f684cd8623183edee5c96f29ad29a76fc3d8b05f2e456caa'),
    'msolve 0.11.0': (pathlib.Path('/home/mfaulk/.local/opt/zeebra-ext/bin/msolve'),
                      '557470de2e13aaa214fd6380600b3fedadc05c2ed203f6afa29a8b172abb6c8d'),
}
# (bench job that kept the record, what M44 reads it for). Rows are every instance of the job.
INPUT_JOBS = {
    'b67448f651aa': 'planted MQ-20, the level tier (M43 A)',
    '5e83b0095b61': 'dense MQ panel rows (M43 A)',
    '0edb1713f692': 'MinRank d=3 q=8 and bilinear 4x12 (M43 A)',
    '1804c4a25f61': 'Poseidon2 R_P = 3 basis (M43 A)',
    '5bc0aab1256c': 'Poseidon2 R_P = 3 point task, D = 16,807 (M43 A)',
    'b7110f065937': 'AIR chain heights 1 and 2 (M43 A)',
    'ce7e3fae89e3': 'AIR chain height 3 and Poseidon2 R_P = 4 (M43 F)',
    'e6af6e268f73': 'bilinear 9x9 at BabyBear (M43 F)',
    '1a2e8a2d75b0': 'bilinear 8x8 at BabyBear (M43 F)',
    '8a34bb917fcf': "M40's guard rows at BabyBear (M43 A)",
    '9a9191db763f': "M40's guard rows at 2^64 - 59 (M43 A)",
    '59f4a9dd4a55': "#2018's conventional-F4 guards at 2^31 - 1",
    '6d77c1630052': 'held-out seed of M43, mq-dense-20-s1020@gf31 (M43 I)',
}
HELD_OUT = ('poseidon2-rf2-rp3-s8014@goldilocks', 'pt-poseidon2-rf2-rp3-s8014@goldilocks',
            'bilinear-4x12-s8014@babybear')


def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 24), b''):
            h.update(chunk)
    return h.hexdigest()


def fail(msg):
    print(f'freeze: {msg}', file=sys.stderr)
    sys.exit(2)


def binaries():
    out = {}
    for name, (path, digest) in {**BINARIES, **COMPARANDS}.items():
        if not path.is_file():
            fail(f'{path}: missing')
        got = sha(path)
        if got != digest:
            fail(f'{path}: SHA-256 {got}, not {digest}')
        out[name] = dict(path=str(path), sha256=got)
    for name, path in HARNESS.items():
        if not path.is_file():
            fail(f'{path}: missing')
        out[name] = dict(path=str(path), sha256=sha(path))
    return out


def identities():
    manifest = json.loads((ROOT / 'research/1442-campaign/manifest.json').read_text())
    return {r['id']: r for r in manifest['rows']}


def inputs(rows):
    out = []
    for job, why in INPUT_JOBS.items():
        manifest = json.loads((JOBS / job / 'manifest.json').read_text())
        for item in manifest['instances']:
            record = item['inputs']['record']
            kept = JOBS / job / 'inputs' / item['name'].replace('/', '__') / 'record' / pathlib.Path(record['path']).name
            if not kept.is_file() or sha(kept) != record['sha256']:
                fail(f'{kept}: not the record of {item["name"]}')
            row = rows.get(item['params']['id'], {})
            out.append(dict(name=item['name'], id=item['params']['id'], job=job, why=why,
                            record=str(kept), record_sha256=record['sha256'],
                            normalized_input_digest=(row.get('identity') or {}).get('normalized_input_digest'),
                            split=row.get('split'), task=row.get('task')))
    return out


def routes():
    seen = {}
    for path in (ROOT / 'research/1911-integration/records.jsonl.gz', HERE / 'records.jsonl.gz'):
        if not path.exists():
            continue
        for line in gzip.open(path, 'rt'):
            r = json.loads(line)
            if r.get('library') == 'zeebra' and r.get('route') and 'z0' in r['arm']:
                seen.setdefault(r['instance'], set()).add(r['route'])
    return {k: sorted(v) for k, v in sorted(seen.items())}


def main():
    rows = identities()
    held = {i: rows[i]['identity']['normalized_input_digest'] for i in HELD_OUT}
    print(json.dumps(dict(
        schema='m44-z0-v1', issue=2145, commit=Z0, tag='measured/1908-z0',
        build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)', rustc='1.99.1',
                   recipe='git archive 9b61b171 | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build '
                          '--release --locked -j24 (research-sigf4 in a second empty target directory)'),
        binaries=binaries(), inputs=inputs(rows), routes=routes(),
        held_out=dict(seed=8014, rule="1000 + int(sha256('M44 held-out seed; Z0 ' + commit)) % 9000",
                      rows=held),
        cpus=dict(cores='8-39 (CCDs 1-4)', reserve='tools/bench-reserve.sh reserve 1,2,3,4',
                  placement='whole-ccd, an attempt on the first w cores, SMT siblings 72-103 idle',
                  smt_siblings='CPU n and n+64 share a core')),
        indent=1, sort_keys=True))


if __name__ == '__main__':
    main()
