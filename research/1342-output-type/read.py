#!/usr/bin/env python3
"""#1342: the library's peak with the basis returned as polynomials or as a column basis.

  read.py run --plain BIN --research BIN --inputs DIR --cpu N --out FILE [--reps 3]
  read.py tables FILE.jsonl.gz

`run` executes `m34_matrix` once per row, arm and repetition, pinned to one CPU, and appends one
JSON line per attempt. The `adaptive` arms come from the plain build and the `sig` arms from the
`research-sigf4` build, so each pair compared is two flags of one binary. The arm order rotates by
repetition. `tables` prints the note's tables from the records.
"""
import argparse
import gzip
import json
import statistics
import subprocess
import sys

ROWS = ['eco-13', 'gen-chandrasekhar-h-13', 'katsura-12']
FIELDS = ['w59', 'm31']
# (arm, binary, flags); each `+columns` arm is read against the arm before it.
ARMS = [
    ('adaptive', 'plain', ['--engine', 'adaptive']),
    ('adaptive+columns', 'plain', ['--engine', 'adaptive', '--column-basis']),
    ('sig', 'research', ['--engine', 'sig']),
    ('sig+columns', 'research', ['--engine', 'sig', '--column-basis']),
    ('sig+ids', 'research', ['--engine', 'sig', '--id-terms']),
    ('sig+ids+columns', 'research', ['--engine', 'sig', '--id-terms', '--column-basis']),
]
# docs/research/m37-z0-scores.md §4, the Zeebra library column, MiB.
Z0 = {
    ('eco-13', 'm31'): 393, ('eco-13', 'w59'): 411,
    ('gen-chandrasekhar-h-13', 'm31'): 1303, ('gen-chandrasekhar-h-13', 'w59'): 1303,
    ('katsura-12', 'm31'): 181, ('katsura-12', 'w59'): 185,
}
MIB = 1 << 20


def run(args):
    bins = {'plain': args.plain, 'research': args.research}
    with open(args.out, 'a') as out:
        for rep in range(args.reps):
            for field in FIELDS:
                for row in ROWS:
                    order = ARMS[rep % len(ARMS):] + ARMS[:rep % len(ARMS)]
                    for arm, which, flags in order:
                        argv = ['taskset', '-c', str(args.cpu), bins[which],
                                '--catalog', f'{args.inputs}/{field}/{row}/record.json',
                                '--id', f'{row}@{field}', '--workers', '1', '--wall-s', '900']
                        done = subprocess.run(argv + flags, capture_output=True, text=True)
                        if done.returncode != 0:
                            sys.exit(f'{arm} {row}@{field}: {done.stderr.strip()}')
                        reply = json.loads(done.stdout)
                        keep = ('status', 'route', 'basis_sha256', 'basis_elements', 'call_ns',
                                'call_peak_rss_bytes', 'peak_rss_bytes', 'build', 'commit')
                        record = {'row': row, 'field': field, 'arm': arm, 'rep': rep,
                                  'cpu': args.cpu, **{k: reply[k] for k in keep if k in reply}}
                        out.write(json.dumps(record, sort_keys=True) + '\n')
                        out.flush()
                        print(row, field, arm, rep, record['status'],
                              record['call_peak_rss_bytes'] // MIB, 'MiB',
                              f"{record['call_ns'] / 1e9:.2f} s", flush=True)


def tables(args):
    cells = {}
    opener = gzip.open if args.records.endswith('.gz') else open
    with opener(args.records, 'rt') as f:
        for line in f:
            r = json.loads(line)
            assert r['status'] == 'complete', r
            cells.setdefault((r['row'], r['field'], r['arm']), []).append(r)
    digests = {}
    for (row, field, _), runs in cells.items():
        digests.setdefault((row, field), set()).update(r['basis_sha256'] for r in runs)
    assert all(len(d) == 1 for d in digests.values()), 'digests differ within a row'

    def peak(key):
        return statistics.median(r['call_peak_rss_bytes'] for r in cells[key]) / MIB

    def spread(key):
        values = [r['call_peak_rss_bytes'] / MIB for r in cells[key]]
        return max(values) - min(values)

    def clock(key):
        return statistics.median(r['call_ns'] for r in cells[key]) / 1e9

    def paired(base, arm):
        by_rep = {r['rep']: r['call_ns'] for r in cells[base]}
        return statistics.median(r['call_ns'] / by_rep[r['rep']] for r in cells[arm])

    print('| Row | Z0 library | ' + ' | '.join(f'`{arm}`' for arm, _, _ in ARMS) + ' |')
    print('|---|--:|' + '--:|' * len(ARMS))
    for field in FIELDS:
        for row in ROWS:
            print(f'| `{row}@{field}` | {Z0[row, field]} MiB | '
                  + ' | '.join(f'{peak((row, field, arm)):.0f} MiB' for arm, _, _ in ARMS) + ' |')
    print()
    print('| Row | Arm | Polynomials | Column basis | Cut | Cut against Z0 | Call (s) | '
          'Column ÷ polynomials, paired |')
    print('|---|---|--:|--:|--:|--:|--:|--:|')
    for field in FIELDS:
        for row in ROWS:
            for base in ('adaptive', 'sig', 'sig+ids'):
                a, b = (row, field, base), (row, field, base + '+columns')
                cut = 1 - peak(b) / peak(a)
                against = 1 - peak(b) / Z0[row, field]
                print(f'| `{row}@{field}` | `{base}` | {peak(a):.0f} MiB | {peak(b):.0f} MiB | '
                      f'{cut:.1%} | {against:.1%} | {clock(a):.2f} s | {paired(a, b):.3f} |')
    print()
    worst = max(spread(key) for key in cells)
    print(f'Largest spread of the peak within a cell: {worst:.1f} MiB. '
          f'Attempts: {sum(len(v) for v in cells.values())}. One digest per row.')


def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest='command', required=True)
    r = sub.add_parser('run')
    for name in ('plain', 'research', 'inputs', 'out'):
        r.add_argument(f'--{name}', required=True)
    r.add_argument('--cpu', type=int, required=True)
    r.add_argument('--reps', type=int, default=3)
    r.set_defaults(go=run)
    t = sub.add_parser('tables')
    t.add_argument('records')
    t.set_defaults(go=tables)
    args = parser.parse_args()
    args.go(args)


if __name__ == '__main__':
    main()
