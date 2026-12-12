#!/usr/bin/env python3
"""Verify the Katsura ladder inputs and the 2^(N-1) invariant on small rungs (#1444).

    laptop.py run --bin DIR --gamba DIR --out RECORD.jsonl.gz [--msolve PATH]
    laptop.py table RECORD.jsonl.gz
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'tools/external'))
import campaign_manifest as campaign
import campaign_record
from basis_digest import basis_digest
from research_records import iter_jsonl, sha256_file

ISSUE = 1444
REVISION = 'f18c2db3a288f20f63f752b44e0171cf1cb86163'
# gamba's `katN` has N variables, as Zeebra's `katsura-N` does. It has no kat16.
FIXTURES = {
    'kat13-15.txt': ('gf32003', 'f8075b09b4f45a480fb5dfe826766a064dfe867f56ee2ea9b6daafc58d28625b'),
    'kat13-31.txt': ('m31', '4443415d27f0d3e5fb75f6600027c494296c831cbf08d2e09eeba779b0d199a5'),
    'kat14-15.txt': ('gf32003', 'f2cd7e217df38613d664d0ec9a0b5a86a42bc7220dda15df8fdcc5dad78d3ad1'),
    'kat14-31.txt': ('m31', 'a14cfa30207823385212e73973951492ab03c5ac0d2df3b54e221fc7b0690018'),
    'kat15-15.txt': ('gf32003', '6abd9728d953962a2b7f450286a52ba772209a0eb57d666c6d313d910a2f33ca'),
    'kat15-31.txt': ('m31', '48b37ea1215daf8e860e5de9827a5994846579dcf87fd57aa495a4dd31b68fb4'),
}
LADDER = (13, 14, 15, 16)
FIELDS = ('wide64', 'm31')
CONTROLS = (7, 8, 9, 10)
ENGINES = ('f4', 'sig', 'entry')
WORKERS = 8
WALL_S = 60


def generated(binaries, tool, field, n):
    """The catalog record of `katsura-n` over `field`, as `tool` generates it."""
    row = {'id': f'katsura-{n}@{field}', 'task': 'T-GB',
           'source': {'kind': tool, 'field': field, 'name': f'katsura-{n}'}}
    return campaign.build(row, binaries=binaries)


def msolve_digest(msolve, binaries, field, n, scratch):
    """The m33 digest of msolve's exact reduced grevlex basis of `katsura-n` over `field`."""
    row = json.loads(subprocess.check_output(
        [binaries / 'm33_qualify', '--field', field, '--name', f'katsura-{n}', '--input-only'],
        timeout=60))
    p = int(row['modulus'])
    source, basis = scratch / 'msolve.in', scratch / 'msolve.out'
    source.write_text(','.join(row['variables']) + f'\n{p}\n' + ',\n'.join(row['generators']) + '\n')
    subprocess.run([msolve, '-g', '2', '-l', '2', '-t', str(WORKERS), '-f', source, '-o', basis],
                   check=True, timeout=120, stdout=subprocess.DEVNULL)
    polynomials = [line.strip().removeprefix('[').removesuffix(']:').removesuffix(',')
                   for line in basis.read_text().splitlines()
                   if line.strip() and not line.startswith('#')]
    return basis_digest(polynomials, p, row['variables'])


def collect(binaries, gamba, output, msolve):
    binaries = binaries.resolve()
    manifest = json.loads(campaign.MANIFEST.read_text())
    campaign.validate(manifest)
    rows = [dict(
        kind='provenance', revision=campaign_record.head(), platform=platform.platform(),
        binaries={tool: sha256_file(binaries / tool) for tool in campaign.GENERATORS},
        msolve=sha256_file(msolve) if msolve else None, workers=WORKERS, wall_s=WALL_S)]

    frozen = [row for row in manifest['rows'] if row['issue'] == ISSUE]
    if not frozen:
        raise SystemExit(f'no #{ISSUE} rows in the manifest')
    for row in frozen:
        record = campaign.build(row, binaries=binaries)
        campaign.check_identity(row, record)
        rows.append(dict(kind='manifest', id=row['id'], role=row['role'],
                         input_digest=record['normalized_input_digest']))
        print('manifest', row['id'], record['normalized_input_digest'], flush=True)

    by_field = {}
    for n in LADDER:
        for field in FIELDS + ('gf32003',):
            a, b = (generated(binaries, tool, field, n) for tool in campaign.GENERATORS)
            if a['normalized_input_digest'] != b['normalized_input_digest']:
                raise SystemExit(f'katsura-{n}@{field}: the two generators disagree')
            by_field.setdefault(field, []).append(a)
            rows.append(dict(kind='generated', id=a['id'], input_digest=a['normalized_input_digest']))
            print('generated', a['id'], a['normalized_input_digest'], flush=True)

    for filename, (field, checksum) in FIXTURES.items():
        data = (gamba / filename).read_bytes()
        if hashlib.sha256(data).hexdigest() != checksum:
            raise SystemExit(f'{filename}: SHA-256 disagrees with the pinned fixture')
        fixture = campaign_record.gamba_record(data, filename, REVISION, same_as=by_field[field])
        same = [t for t in fixture['transformations'] if t['kind'] == 'identity']
        n = len(fixture['variables'])
        if not same or f'katsura-{n}@{field}' not in same[0]['description']:
            raise SystemExit(f'{filename}: not the equations of katsura-{n}@{field}')
        rows.append(dict(kind='fixture', file=filename, sha256=checksum, same_as=f'katsura-{n}@{field}'))
        print('fixture', filename, 'matches', f'katsura-{n}@{field}', flush=True)

    with tempfile.TemporaryDirectory() as scratch:
        for n in CONTROLS:
            for field in FIELDS:
                record = generated(binaries, 'm33_qualify', field, n)
                replies = [json.loads(subprocess.check_output(
                    [binaries / 'm33_qualify', '--field', field, '--name', f'katsura-{n}',
                     '--engine', engine, '--workers', str(WORKERS), '--wall-s', str(WALL_S),
                     '--quotient-cap', str(2 ** (n - 1))], timeout=WALL_S + 60)) for engine in ENGINES]
                if (any(r['status'] != 'complete' or r.get('quotient_dimension') != 2 ** (n - 1)
                        for r in replies) or len({r['basis_m33'] for r in replies}) != 1):
                    raise SystemExit(f'katsura-{n}@{field}: a control arm or the invariant failed')
                row = dict(kind='control', id=record['id'], replies=replies)
                if msolve and field == 'm31':
                    row['msolve_basis_m33'] = msolve_digest(msolve, binaries, field, n, Path(scratch))
                    if row['msolve_basis_m33'] != replies[0]['basis_m33']:
                        raise SystemExit(f'katsura-{n}@{field}: basis disagrees with exact msolve')
                rows.append(row)
                print('control', record['id'], replies[0]['quotient_dimension'],
                      replies[0]['basis_m33'], flush=True)

    payload = ''.join(json.dumps(row, separators=(',', ':')) + '\n' for row in rows)
    output.write_bytes(gzip.compress(payload.encode(), mtime=0))


def table(path):
    rows = list(iter_jsonl(path))
    print('| Row | Role | Normalized input digest |')
    print('|---|---|---|')
    for row in (r for r in rows if r['kind'] == 'manifest'):
        print(f"| {row['id']} | {row['role']} | `{row['input_digest']}` |")
    print('\n| Control | Basis elements | Quotient dimension | Dispatcher route | msolve |')
    print('|---|---:|---:|---|---|')
    for row in (r for r in rows if r['kind'] == 'control'):
        first, entry = row['replies'][0], row['replies'][-1]
        msolve = 'agrees' if 'msolve_basis_m33' in row else '—'
        print(f"| {row['id']} | {first['basis_elements']:,} | {first['quotient_dimension']:,} "
              f"| {entry['route']} | {msolve} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    run = commands.add_parser('run')
    run.add_argument('--bin', type=Path, required=True, help='directory of the two generator examples')
    run.add_argument('--gamba', type=Path, required=True, help='directory of the six fixtures')
    run.add_argument('--out', type=Path, required=True, help='the record to write')
    run.add_argument('--msolve', type=Path, help='check the 2^31 - 1 controls against exact msolve')
    commands.add_parser('table').add_argument('record', type=Path)
    args = parser.parse_args()
    if args.command == 'run':
        collect(args.bin, args.gamba, args.out, args.msolve)
    else:
        table(args.record)


if __name__ == '__main__':
    main()
