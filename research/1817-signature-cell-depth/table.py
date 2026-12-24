#!/usr/bin/env python3
"""Render #1817's tables from its records.

    table.py records.jsonl.gz

One record is one run of `signature_cell_depth <system> <field> [--workers N]`. Counts only.
"""
import gzip
import json
import sys

SECTIONS = [('batch_elimination', 'batches'), ('interreduction', 'interreduction'),
            ('field_reducer', 'both')]
# The record's bands, by lower edge 0, 1, 2, 5, 17, 28, 65, 257, merged for the note.
MERGED = [('0 (loaded only)', [0]), ('1', [1]), ('2 to 4', [2]), ('5 to 16', [3]),
          ('17 to 64', [4, 5]), ('65 to 256', [6]), ('257 and over', [7])]


def one_in(products, kept):
    """`products / kept` to one place, rounded down, in integer arithmetic."""
    tenths = products * 10 // kept
    return f'{tenths // 10}.{tenths % 10}'


def share(part, whole):
    """A percentage to one place, rounded half up, in integer arithmetic."""
    if whole == 0:
        return '-'
    thousandths = (part * 2000 + whole) // (2 * whole)
    return f'{thousandths // 10}.{thousandths % 10}%'


def verdict(section):
    return 'go' if section['products'] >= 5 * section['lane_reductions'] else 'stop'


def count_table(records):
    lines = ['| Row | Field | Workers | Reducer | Products `P` | Reads `R` | Applications `A` '
             '| Lane reductions `R + A` | Keeps one in | Deepest cell | Rule (5) |',
             '|---|---|---:|---|---:|---:|---:|---:|---:|---:|---|']
    for r in records:
        for key, name in SECTIONS:
            s = r[key]
            lines.append(
                f"| `{r['system']}` | {r['field']} | {r['workers']} | {name} | {s['products']:,} "
                f"| {s['reads']:,} | {s['applications']:,} | {s['lane_reductions']:,} "
                f"| {one_in(s['products'], s['lane_reductions'])} "
                f"| {s['most_products_in_a_cell']:,} | {verdict(s)} |")
    return lines


def depth_table(records):
    head = ' | '.join(name for name, _ in MERGED)
    lines = [f'| Row | Field | Workers | Share of | {head} |',
             '|---|---|---:|---|' + '---:|' * len(MERGED)]
    for r in records:
        s = r['field_reducer']
        for what, key, whole in (('reads', 'reads_by_band', s['reads']),
                                 ('products', 'products_by_band', s['products'])):
            cells = ' | '.join(share(sum(s[key][i] for i in bands), whole) for _, bands in MERGED)
            lines.append(f"| `{r['system']}` | {r['field']} | {r['workers']} | {what} | {cells} |")
    return lines


def main():
    with gzip.open(sys.argv[1], 'rt') as source:
        records = [json.loads(line) for line in source if line.strip()]
    for r in records:
        assert r['band_lower_edges'] == [0, 1, 2, 5, 17, 28, 65, 257], r['band_lower_edges']
        for key, _ in SECTIONS:
            s = r[key]
            assert sum(s['products_by_band']) == s['products']
            assert sum(s['reads_by_band']) == s['reads']
            assert s['lane_reductions'] == s['reads'] + s['applications']
    print('## Counts\n')
    print('\n'.join(count_table(records)))
    print('\n## Products per cell, both reducers together\n')
    print('\n'.join(depth_table(records)))


if __name__ == '__main__':
    main()
