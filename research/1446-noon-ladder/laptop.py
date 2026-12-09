#!/usr/bin/env python3
"""Verify the Noon ladder inputs and dry-run the #1416 counters on Noon-9/10."""
import argparse
import gzip
import json
from pathlib import Path
import platform
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_record
from research_records import iter_jsonl, sha256_file

FIELD = 'wide64'
REFERENCE = ROOT / 'research/1416-noon-9/split.jsonl.gz'


def read(argv, timeout):
    return json.loads(subprocess.check_output(argv, cwd=ROOT, timeout=timeout))


def collect(binary, scratch, output, grobx):
    binary, scratch = binary.resolve(), scratch.resolve()
    scratch.mkdir(parents=True)
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    manifest = json.loads((ROOT / 'research/1442-campaign/manifest.json').read_text())
    frozen = {row['id']: row['identity']['normalized_input_digest'] for row in manifest['rows']}
    previous = {row['name']: row for row in iter_jsonl(REFERENCE)}
    rows = [dict(revision=revision, platform=platform.platform(), binary_sha256=sha256_file(binary))]
    if grobx:
        grobx = grobx.resolve()
        rows[0]['grobx_binary_sha256'] = sha256_file(grobx)
    for n in (9, 10, 11, 12):
        name = f'noon-{n}'
        row_id = f'{name}@{FIELD}'
        generated = read(
            [binary, '--generate', '--field', FIELD, '--name', name, '--engine', 'f4',
             '--input-only'], 60)
        catalog = campaign_record.record(generated, 'sig_f4_study', revision)
        digest = catalog['normalized_input_digest']
        expected = frozen[row_id] if row_id in frozen else previous[row_id]['digest']
        if digest != expected:
            raise ValueError(f'{row_id}: input differs from the retained identity')
        catalog_path = scratch / f'{name}.json'
        catalog_path.write_text(json.dumps([catalog]) + '\n')
        rows.append(dict(id=row_id, input_digest=digest))
        if row_id in previous:
            reply = read(
                [binary, '--field', FIELD, '--name', row_id, '--catalog', catalog_path,
                 '--workers', '1', '--digest-only', '--engine', 'sigf4', '--wall-s', '300'], 360)
            if (reply['status'] != 'complete' or reply['digest'] != digest
                    or reply['basis_m33'] != previous[row_id]['basis_m33']):
                raise ValueError(f'{row_id}: dry run did not reproduce the retained basis')
            counters(reply)
            rows[-1]['reply'] = reply
            if grobx:
                request = {key: generated[key] for key in ('variables', 'generators')}
                request.update(modulus=int(generated['modulus']), order='grevlex', workers=1,
                               mode='raw', exact_reduction=True, digest_only=True,
                               wall_ns=300 * 10**9, rss_bytes=16 * 1024**3)
                request_path = scratch / f'{name}-grobx.json'
                request_path.write_text(json.dumps(request) + '\n')
                peer = read([grobx, request_path], 360)
                if (peer.get('stopped') is not None or peer.get('flaw') is not None
                        or peer['input'] != request or peer['exact_reduction'] is not True
                        or peer['basis_m33'] != reply['basis_m33']):
                    raise ValueError(f'{row_id}: grobx did not reproduce the basis')
                rows[-1]['grobx'] = peer
        print(row_id, digest, flush=True)
    payload = ''.join(json.dumps(row, separators=(',', ':')) + '\n' for row in rows)
    output.write_bytes(gzip.compress(payload.encode(), mtime=0))


def counters(reply):
    s = reply['statistics']
    u, split = s['usage'], s['split']
    lookups, examined = u['reducer_lookups'], u['reducer_scanned']
    if not lookups or not examined or not split['batches']:
        raise ValueError('study driver did not capture required serial counters')
    return {
        'Reducer lookups': lookups,
        'Reducer search entries examined': examined,
        'Search entries per lookup': examined / lookups,
        'Symbolic searches': split['symbolic']['searches'],
        'Terms multiplied and interned': split['symbolic']['terms'],
        'Rewriter calls': u['rewriter_calls'],
        'Pairs created': s['pairs_created'],
        'Pair-creation criterion mask tests': s['pair_work']['creation_queries']['masks'],
        'Target rows': s['targets'],
        'Reducer rows': s['reducer_rows'],
        'Zero reductions': s['reductions_to_zero'],
        'Highest batch degree': max(batch['degree'] for batch in u['batches']),
        'Peak batch rows': s['max_matrix_rows'],
        'Peak batch columns': s['max_matrix_columns'],
        'Peak batch entries': max(batch['entries'] for batch in split['batches']),
        'Batch elimination products': s['coefficient_products'],
        'Final interreduction entries': s['interreduction_nonzeros'],
        'Final interreduction products': s['interreduction_products'],
    }


def table(path):
    rows = [row for row in iter_jsonl(path) if 'id' in row]
    print('| Row | Normalized input digest | Basis digest (m33) |')
    print('|---|---|---|')
    for row in rows:
        basis = row.get('reply', {}).get('basis_m33')
        basis_cell = f'`{basis}`' if basis else '—'
        print(f"| {row['id']} | `{row['input_digest']}` | {basis_cell} |")
    lower, upper = [counters(row['reply']) for row in rows if 'reply' in row]
    print('\n| Counter | Noon-9 | Noon-10 | Growth |')
    print('|---|---:|---:|---:|')
    for key, a in lower.items():
        b = upper[key]
        values = [f'{v:,}' if isinstance(v, int) else f'{v:,.1f}' for v in (a, b)]
        growth = f'{b / a:.2f}×' if a else '—'
        print(f'| {key} | {values[0]} | {values[1]} | {growth} |')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    run = commands.add_parser('run')
    for arg in ('binary', 'scratch', 'output'):
        run.add_argument(arg, type=Path)
    run.add_argument('--grobx', type=Path, help='check both bases with the exact grobx driver')
    commands.add_parser('table').add_argument('record', type=Path)
    args = parser.parse_args()
    if args.command == 'run':
        collect(args.binary, args.scratch, args.output, args.grobx)
    else:
        table(args.record)


if __name__ == '__main__':
    main()
