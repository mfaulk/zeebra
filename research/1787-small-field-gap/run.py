#!/usr/bin/env python3
"""Collect #1787's small-field census: Zeebra and grobx on identical inputs, one worker.

    run.py MATRIX GROBX STUDY OUTPUT [--gamba DIR] [--row ID ...] [--lane-check]

MATRIX is `m34_matrix` built with the census features (README), GROBX the grobx 0.202.1 driver,
STUDY `sig_f4_study` (the planted-MQ generator). Each row is run once by Zeebra's forced signature
route with `--stages` (the per-batch split log and the always-on counters) and once by grobx's
`exact_reduction` arm, and both must return the same reduced-basis digest. `--lane-check` adds a
Zeebra attempt with the small lane forced (`--lane16`), which must return the same basis and the
same work counters. The census build replays bookkeeping, so no time in these records is a timing.
"""
import argparse
import json
from pathlib import Path
import platform
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_record  # noqa: E402
import m34_public_corpus as public  # noqa: E402
from research_records import sha256_file  # noqa: E402

GAMBA_REVISION = 'f18c2db3a288f20f63f752b44e0171cf1cb86163'
# The issue's rows: planted MQ (m = 2n) at GF(31) with its 2^31 - 1 control, and the gamba
# MinRank fixtures at GF(32003). The gamba files are GPL-3.0 and are read from `--gamba`.
ROWS = {
    'mq-dense-18-s18@gf31': ('study', 'gf31', 'mq-dense-18-s18'),
    'mq-dense-20-s20@gf31': ('study', 'gf31', 'mq-dense-20-s20'),
    'mq-dense-20-s20@m31': ('study', 'm31', 'mq-dense-20-s20'),
    'gamba-minrank_d_3_p_2_q_7_r_2-15': ('gamba', None, 'minrank_d_3_p_2_q_7_r_2-15.txt'),
    'gamba-minrank_d_3_p_2_q_8_r_2-15': ('gamba', None, 'minrank_d_3_p_2_q_8_r_2-15.txt'),
}
GAMBA_SHA256 = {
    'minrank_d_3_p_2_q_7_r_2-15.txt':
        '1e55fd15f4828367ec0a3006958f01c369a27326a1ed481b14549e957dc40d2e',
    'minrank_d_3_p_2_q_8_r_2-15.txt':
        'f11f9261cb03e4ff8e3e6c8c8381679478aff1ec436047b0da428263feffe646',
}
WORK_KEYS = ('targets', 'reducer_rows', 'zero_rows', 'coefficient_products',
             'interreduction_products')


def capture(argv, path, timeout):
    with path.open('w') as out, path.with_suffix('.stderr').open('w') as err:
        subprocess.run([str(a) for a in argv], cwd=ROOT, stdout=out, stderr=err, check=True,
                       timeout=timeout)
    return json.loads(path.read_text())


def build_record(row_id, args, row_dir, revision):
    kind, field, name = ROWS[row_id]
    if kind == 'study':
        argv = [args.study.resolve(), '--generate', '--engine', 'f4', '--field', field,
                '--name', name, '--input-only']
        lines = subprocess.run([str(a) for a in argv], cwd=ROOT, check=True, capture_output=True,
                               text=True, timeout=600).stdout.splitlines()
        generated = json.loads(lines[-1])
        (row_dir / 'generated.json').write_text(json.dumps(generated) + '\n')
        return campaign_record.record(generated, 'sig_f4_study', revision)
    if args.gamba is None:
        raise SystemExit(f'{row_id}: needs --gamba DIR')
    path = args.gamba / name
    if sha256_file(path) != GAMBA_SHA256[name]:
        raise ValueError(f'{path}: not the admitted fixture')
    return campaign_record.gamba_record(path.read_bytes(), name, GAMBA_REVISION)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ('matrix', 'grobx', 'study', 'output'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--gamba', type=Path, help='directory holding the gamba fixtures')
    parser.add_argument('--row', action='append', choices=sorted(ROWS))
    parser.add_argument('--lane-check', action='store_true',
                        help='add a Zeebra attempt with the small lane forced (--lane16)')
    parser.add_argument('--no-grobx', action='store_true', help='Zeebra arms only')
    parser.add_argument('--revision', help='the commit the binaries were built from, when not HEAD')
    parser.add_argument('--wall-s', type=int, default=1200)
    parser.add_argument('--rss-gib', type=int, default=24)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    revision = args.revision or subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    census = output / 'census.json'
    record_set = json.loads(census.read_text()) if census.exists() else {
        'zeebra_revision': revision,
        'platform': platform.platform(),
        'binary_sha256': {key: sha256_file(getattr(args, key))
                          for key in ('matrix', 'grobx', 'study')},
        'rows': [],
    }
    done = {row['id'] for row in record_set['rows']}
    timeout = args.wall_s + 120
    for row_id in args.row or ROWS:
        if row_id in done:
            continue
        row_dir = output / row_id.replace('@', '_at_')
        row_dir.mkdir(exist_ok=True)
        record = build_record(row_id, args, row_dir, revision)
        catalog = row_dir / 'catalog.json'
        catalog.write_text(json.dumps([record]) + '\n')
        matrix = [args.matrix.resolve(), '--catalog', catalog, '--id', record['id'],
                  '--engine', 'sig', '--workers', '1', '--wall-s', str(args.wall_s),
                  '--memory-ceiling', f'{args.rss_gib}G', '--stages']
        zeebra = capture(matrix, row_dir / 'zeebra.json', timeout)
        if (zeebra['status'] != 'complete'
                or zeebra['digest'] != record['normalized_input_digest']
                or not zeebra['counters']['split_batches']):
            raise ValueError(f'{row_id}: incomplete Zeebra census')
        entry = dict(id=row_id, record_id=record['id'],
                     normalized_input_digest=record['normalized_input_digest'], zeebra=zeebra)
        if args.lane_check:
            lane = capture([*matrix, '--lane16'], row_dir / 'lane16.json', timeout)
            if (lane['status'] != 'complete' or lane['basis_sha256'] != zeebra['basis_sha256']
                    or any(lane['counters'][k] != zeebra['counters'][k] for k in WORK_KEYS)):
                raise ValueError(f'{row_id}: the small lane changed the basis or the work')
            entry['zeebra_lane16'] = lane
        if not args.no_grobx:
            request = dict(variables=record['variables'],
                           modulus=int(record['field']['characteristic']), order='grevlex',
                           workers=1, generators=public.generator_texts(record), mode='raw',
                           exact_reduction=True, digest_only=True,
                           wall_ns=args.wall_s * 10**9, rss_bytes=args.rss_gib * 1024**3)
            request_path = row_dir / 'request.json'
            request_path.write_text(json.dumps(request) + '\n')
            grobx = capture([args.grobx.resolve(), request_path], row_dir / 'grobx.json', timeout)
            if (grobx.get('stopped') is not None or grobx.get('flaw') is not None
                    or grobx.get('input') != request or grobx.get('exact_reduction') is not True
                    or grobx.get('basis_reduced_v1') != zeebra['basis_sha256']):
                raise ValueError(f'{row_id}: grobx incomplete or digest mismatch')
            entry.update(request=request, grobx=grobx)
        record_set['rows'].append(entry)
        census.write_text(json.dumps(record_set, indent=1) + '\n')
        print(row_id, zeebra['basis_sha256'], flush=True)


if __name__ == '__main__':
    main()
