#!/usr/bin/env python3
"""Tabulate the retained counts, with each engine's units kept explicit."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import runpy
from run import ROOT, WORK_KEYS, campaign_record
from research_records import iter_jsonl

parse_report = runpy.run_path(str(ROOT / 'tools/external/grobx-trajectory.py'))['parse_report']


def grouped(records, columns):
    degrees = defaultdict(lambda: [0] * len(columns))
    for row in records:
        counts = degrees[row['degree']]
        for index, column in enumerate(columns):
            counts[index] += row[column]
    return dict(degrees)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('record', type=Path, help='working census JSON or retained .jsonl.gz')
    args = parser.parse_args()
    if args.record.suffix == '.json':
        rows = json.loads(args.record.read_text())['rows']
    else:
        rows = (record for record in iter_jsonl(args.record) if 'id' in record)
    manifest = json.loads((ROOT / 'research/1442-campaign/manifest.json').read_text())
    frozen = {row['id']: row['identity']['normalized_input_digest'] for row in manifest['rows']}
    inter_times = []
    for row in rows:
        z, g = row['zeebra'], row['grobx']
        request = row['request']
        generated = row['generated']
        if (z['status'] != 'complete' or g['input'] != request
                or campaign_record.contract_digest(generated) != generated['digest']
                or request['generators'] != generated['generators']
                or request['variables'] != generated['variables']
                or request['modulus'] != int(generated['modulus'])
                or z['basis_sha256'] != g['basis_reduced_v1']):
            raise ValueError(f"{row['id']}: inconsistent input or output")
        report = parse_report(g['report'])
        counters = z['counters']
        zb = grouped(counters['split_batches'], ('targets', 'reducers', 'zero_rows', 'products'))
        if frozen.get(row['id'], row['normalized_input_digest']) != row['normalized_input_digest']:
            raise ValueError(f"{row['id']}: input differs from the campaign manifest")
        for index, key in enumerate(('targets', 'reducer_rows', 'zero_rows', 'coefficient_products')):
            if sum(group[index] for group in zb.values()) != counters[key]:
                raise ValueError(f"{row['id']}: Zeebra {key} disagrees with batch sum")
        gx = grouped(
            [batch for leg in report['runs'] for batch in leg['rounds']],
            ('rows', 'given', 'zero', 'subtracted'))
        print(f"### {row['id']}\n")
        print('| Degree | Zeebra targets | Zeebra reducers | Zeebra zeros | Zeebra products | '
              'grobx rows | grobx given | grobx zeros | grobx subtraction charges |')
        print('|---:|' + '---:|' * 8)
        for degree in sorted(zb.keys() | gx.keys()):
            counts = [*zb.get(degree, ['—'] * 4), *gx.get(degree, ['—'] * 4)]
            print(f"| {degree} | " + ' | '.join(f'{v:,}' if isinstance(v, int) else v
                                                for v in counts) + ' |')
        print()
        print(f"- Zeebra totals: {counters['coefficient_products']:,} batch products, "
              f"{counters['products_on_zero_rows']:,} on zero rows. Final interreduction: "
              f"{counters['interreduction_rows']:,} rows, {counters['interreduction_products']:,} products.")
        totals = report['totals']
        print(f"- grobx: {len(report['runs'])} run(s), "
              f"{totals['subtracted_entry_charges']:,} batch subtraction charges, "
              f"{totals['input_echelon_subtracted_entry_charges']:,} input-echelon charges and "
              f"{totals['interreduction_subtracted_entry_charges']:,} final-interreduction charges.")
        inter = report['runs'][-1]['inter']
        print(f"- grobx final interreduction: {inter['rows']:,} rows.")
        lane_time = '—'
        if lane := row.get('zeebra_interreduction_lane'):
            if (lane['basis_sha256'] != z['basis_sha256']
                    or any(lane['counters'][key] != counters[key] for key in WORK_KEYS)):
                raise ValueError(f"{row['id']}: interreduction lane changed the basis or work")
            lane_time = f"{lane['counters']['interreduction_ns'] / 1e9:.3f}"
        grobx_time = sum(inter[key] for key in ('symbolic', 'encode', 'reduce', 'decode'))
        zeebra_time = counters['interreduction_ns'] / 1e9
        call_gap = (z['call_ns'] - g['solve_ns']) / 1e9
        gap_share = f'{(zeebra_time - grobx_time) / call_gap:.0%}' if call_gap > 0 else '—'
        inter_times.append((row['id'], zeebra_time, grobx_time, lane_time, call_gap, gap_share))
        print()
    print('### Final interreduction, seconds from the development runs\n')
    print('| Row | Zeebra | grobx | Zeebra with lane switch | Full-call gap | Stage share of gap |')
    print('|---|---:|---:|---:|---:|---:|')
    for name, baseline, grobx, lane, gap, share in inter_times:
        print(f'| {name} | {baseline:.3f} | {grobx:.3f} | {lane} | {gap:.3f} | {share} |')


if __name__ == '__main__':
    main()
