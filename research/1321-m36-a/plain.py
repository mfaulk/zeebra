#!/usr/bin/env python3
"""#1321: the plain-only read and Zeebra's stage attribution, as markdown, from `plain.jsonl.gz`.

    plain.py plain.jsonl.gz
"""
import gzip
import json
import statistics
import sys
from collections import Counter, defaultdict

STAGES = ('symbolic', 'construction', 'elimination', 'interreduction')


def main(path):
    rows = defaultdict(lambda: defaultdict(list))
    for line in gzip.open(path, 'rt'):
        r = json.loads(line)
        rows[r['id']][r['arm']].append(r)
    print('| Row | Monte Carlo F4 (s) | grobx plain-only (s) | Ratio | '
          + ' | '.join(s.capitalize() + ' %' for s in STAGES) + ' | Other % |')
    print('|---|---:|---:|---:|' + '---:|' * (len(STAGES) + 1))
    for rid in sorted(rows):
        ours, theirs = rows[rid]['zeebra-prob'], rows[rid]['grobx-plain']
        g = statistics.median(r['call_ns'] for r in theirs if r['status'] == 'complete') / 1e9
        done = [r for r in ours if r['status'] == 'complete']
        if not done:
            why = Counter((r.get('error') or r['status']).split(' ')[0] for r in ours).most_common(1)[0][0]
            print(f'| {rid} | stopped: {why} | {g:.2f} | | ' + '| ' * (len(STAGES) + 1))
            continue
        z = statistics.median(r['call_ns'] for r in done) / 1e9
        middle = sorted(done, key=lambda r: r['call_ns'])[len(done) // 2]['stages']
        share = [100 * middle[s + '_ns'] / middle['total_ns'] for s in STAGES]
        print(f'| {rid} | {z:.2f} | {g:.2f} | {z / g:.2f} | '
              + ' | '.join(f'{x:.0f}' for x in share) + f' | {100 - sum(share):.0f} |')


if __name__ == '__main__':
    main(sys.argv[1])
