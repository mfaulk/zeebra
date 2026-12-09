#!/usr/bin/env python3
"""Collect the M41 dense-MQ one-worker census with identical inputs."""
import argparse
import json
from pathlib import Path
import platform
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_record
from research_records import sha256_file

WORK_KEYS = (
    'targets', 'reducer_rows', 'zero_rows', 'coefficient_products', 'interreduction_products',
)


def capture(argv, path, timeout=60):
    with path.open('w') as out, path.with_suffix('.stderr').open('w') as err:
        subprocess.run(argv, cwd=ROOT, stdout=out, stderr=err, check=True, timeout=timeout)
    return json.loads(path.read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('generator', 'matrix', 'grobx', 'output'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--field', action='append', choices=('m31', 'babybear'))
    parser.add_argument('--variables', action='append', type=int)
    parser.add_argument('--lane-check', action='store_true', help='exercise the existing #1571 switch')
    parser.add_argument('--revision', help='the commit the binaries were built from, when not HEAD')
    parser.add_argument('--wall-s', type=int, default=600)
    parser.add_argument('--rss-gib', type=int, default=24)
    args = parser.parse_args()
    if args.wall_s < 1 or args.rss_gib < 1:
        parser.error('wall time and memory ceiling must be positive')
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    revision = args.revision or subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    record_set = {
        'zeebra_revision': revision,
        'platform': platform.platform(),
        'binary_sha256': {
            key: sha256_file(getattr(args, key))
            for key in ('generator', 'matrix', 'grobx')
        },
        'rows': [],
    }
    for field in args.field or ('m31', 'babybear'):
        for n in args.variables or (12, 13):
            name = f'mq-full-{n}-s0'
            row = output / f'{name}@{field}'
            row.mkdir()
            generated = capture(
                [args.generator.resolve(), '--name', name, '--field', field, '--input-only'],
                row / 'generated.json')
            record = campaign_record.record(generated, 'm33_qualify', revision)
            catalog = row / 'catalog.json'
            catalog.write_text(json.dumps([record]) + '\n')
            request = {key: generated[key] for key in ('variables', 'generators')}
            request.update(
                modulus=int(generated['modulus']), order='grevlex', workers=1,
                mode='raw', exact_reduction=True, digest_only=True,
                wall_ns=args.wall_s * 10**9, rss_bytes=args.rss_gib * 1024**3,
            )
            request_path = row / 'request.json'
            request_path.write_text(json.dumps(request) + '\n')
            matrix = [
                args.matrix.resolve(), '--catalog', catalog, '--id', record['id'],
                '--engine', 'sig', '--workers', '1', '--wall-s', str(args.wall_s),
                '--memory-ceiling', f'{args.rss_gib}G', '--stages',
            ]
            timeout = args.wall_s + 60
            zeebra = capture(matrix, row / 'zeebra.json', timeout)
            grobx = capture([args.grobx.resolve(), request_path], row / 'grobx.json', timeout)
            if (zeebra['status'] != 'complete'
                    or zeebra['digest'] != record['normalized_input_digest']
                    or zeebra['workers'] != request['workers']
                    or grobx.get('stopped') is not None
                    or grobx.get('flaw') is not None or grobx.get('input') != request
                    or grobx.get('exact_reduction') is not True
                    or zeebra['basis_sha256'] != grobx.get('basis_reduced_v1')
                    or not zeebra['counters']['split_batches']):
                raise ValueError(f"{record['id']}: incomplete census or digest mismatch")
            entry = dict(
                id=record['id'], generated=generated,
                normalized_input_digest=record['normalized_input_digest'],
                request=request, zeebra=zeebra, grobx=grobx,
            )
            if args.lane_check:
                lane = capture([*matrix, '--interreduction-lane'], row / 'lane.json', timeout)
                if (lane['status'] != 'complete'
                        or lane['basis_sha256'] != zeebra['basis_sha256']
                        or any(lane['counters'][key] != zeebra['counters'][key]
                               for key in WORK_KEYS)):
                    raise ValueError(f"{record['id']}: interreduction lane changed the basis or work")
                entry['zeebra_interreduction_lane'] = lane
            record_set['rows'].append(entry)
            (output / 'census.json').write_text(json.dumps(record_set, indent=2) + '\n')
            print(record['id'], zeebra['basis_sha256'], flush=True)


if __name__ == '__main__':
    main()
