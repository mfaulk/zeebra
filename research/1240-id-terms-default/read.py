#!/usr/bin/env python3
"""#1240: id-backed signature-basis terms off against on, for the default decision.

  read.py run --bin BIN --inputs DIR --cpus LIST --workers N --rounds R --out FILE
              [--fields m31 w59] [--rows ROW ...]
  read.py counters --bin RESEARCH_BIN --inputs DIR --cpus LIST --out FILE
  read.py tables TIMED.jsonl.gz [...] [--counters COUNTERS.jsonl.gz]

`run` executes `m34_matrix --engine adaptive` once per row, arm and round under `taskset -c LIST`
and appends one JSON line per attempt. The four arms are two flags of one binary, each given
explicitly, so the argv does not depend on the library default. The arm order rotates by round and
is reversed on odd rounds. `counters` runs the forced signature engine with `--stages` once per row
and arm, for the work counters the dispatcher's reply does not carry. `tables` prints the note's
tables and the gate.
"""
import argparse
import gzip
import json
import statistics
import subprocess
import sys

ROWS = ['eco-12', 'eco-13', 'katsura-12', 'katsura-13', 'gen-chandrasekhar-h-12',
        'gen-chandrasekhar-h-13', 'mq-full-11-s0', 'mq-full-12-s0', 'noon-9', 'noon-10']
FIELDS = ['m31', 'w59']
MEMORY_ROWS = ['eco-13', 'gen-chandrasekhar-h-13', 'katsura-12']
ARMS = [
    ('off', ['--no-id-terms']),
    ('on', ['--id-terms']),
    ('off+columns', ['--no-id-terms', '--column-basis']),
    ('on+columns', ['--id-terms', '--column-basis']),
]
KEEP = ('status', 'route', 'team', 'basis_sha256', 'basis_elements', 'call_ns',
        'call_peak_rss_bytes', 'batches', 'max_matrix_rows', 'max_matrix_columns', 'counters')
MIB = 1 << 20
SLOWER = 1.02
CUT = 0.20


def attempt(binary, inputs, cpus, row, field, flags):
    argv = ['taskset', '-c', cpus, binary, '--catalog', f'{inputs}/{field}/{row}/record.json',
            '--id', f'{row}@{field}', '--wall-s', '900'] + flags
    done = subprocess.run(argv, capture_output=True, text=True)
    if done.returncode != 0:
        sys.exit(f'{row}@{field} {flags}: {done.stderr.strip()}')
    reply = json.loads(done.stdout)
    return {k: reply[k] for k in KEEP if k in reply}


def run(args):
    with open(args.out, 'a') as out:
        for rnd in range(args.rounds):
            order = ARMS[rnd % len(ARMS):] + ARMS[:rnd % len(ARMS)]
            if rnd % 2:
                order = order[::-1]
            for field in args.fields:
                for row in args.rows:
                    for arm, flags in order:
                        flags = ['--engine', 'adaptive', '--workers', str(args.workers)] + flags
                        record = {'row': row, 'field': field, 'arm': arm, 'round': rnd,
                                  'workers': args.workers, 'cpus': args.cpus,
                                  **attempt(args.bin, args.inputs, args.cpus, row, field, flags)}
                        out.write(json.dumps(record, sort_keys=True) + '\n')
                        out.flush()
                        print(row, field, arm, rnd, record['status'], record.get('route'),
                              record['call_peak_rss_bytes'] // MIB, 'MiB',
                              f"{record['call_ns'] / 1e9:.2f} s", flush=True)


def counters(args):
    with open(args.out, 'a') as out:
        for field in args.fields:
            for row in args.rows:
                for arm, flags in ARMS[:2]:
                    flags = ['--engine', 'sig', '--workers', '1', '--stages'] + flags
                    record = {'row': row, 'field': field, 'arm': arm,
                              **attempt(args.bin, args.inputs, args.cpus, row, field, flags)}
                    out.write(json.dumps(record, sort_keys=True) + '\n')
                    out.flush()
                    print(row, field, arm, record['status'], flush=True)


def load(paths):
    for path in paths:
        opener = gzip.open if path.endswith('.gz') else open
        with opener(path, 'rt') as f:
            for line in f:
                yield json.loads(line)


def tables(args):
    cells = {}
    for r in load(args.records):
        assert r['status'] == 'complete', r
        cells.setdefault((r['workers'], r['row'], r['field'], r['arm']), []).append(r)
    digests, shapes = {}, {}
    for (_, row, field, _), runs in cells.items():
        digests.setdefault((row, field), set()).update(r['basis_sha256'] for r in runs)
    for (workers, row, field, _), runs in cells.items():
        shapes.setdefault((workers, row, field), set()).update(
            (r.get('route'), r.get('batches'), r.get('max_matrix_rows'),
             r.get('max_matrix_columns'), r['basis_elements']) for r in runs)
    one_digest = all(len(d) == 1 for d in digests.values())
    one_shape = all(len(s) == 1 for s in shapes.values())

    def peak(key):
        return statistics.median(r['call_peak_rss_bytes'] for r in cells[key]) / MIB

    def clock(key):
        return statistics.median(r['call_ns'] for r in cells[key]) / 1e9

    def paired(base, arm):
        by_round = {r['round']: r['call_ns'] for r in cells[base]}
        return statistics.median(r['call_ns'] / by_round[r['round']] for r in cells[arm])

    slow, cuts = [], {}
    for workers in sorted({k[0] for k in cells}):
        rounds = max(len(v) for k, v in cells.items() if k[0] == workers)
        print(f'### {workers} worker{"s" if workers > 1 else ""}, {rounds} rounds\n')
        print('| Row | Route | Off (s) | On ÷ off | Off, columns (s) | On ÷ off, columns | '
              'Peak off | Peak on | Peak off, columns | Peak on, columns | Cut, columns |')
        print('|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
        for field in FIELDS:
            for row in ROWS:
                key = lambda arm: (workers, row, field, arm)
                if key('off') not in cells:
                    continue
                ratio = paired(key('off'), key('on'))
                ratio_columns = paired(key('off+columns'), key('on+columns'))
                cut = 1 - peak(key('on+columns')) / peak(key('off+columns'))
                for name, value in (('polynomials', ratio), ('columns', ratio_columns)):
                    if value > SLOWER:
                        slow.append((f'{row}@{field}', workers, name, value))
                if workers == 1 and row in MEMORY_ROWS:
                    cuts[row, field] = cut
                route = cells[key('off')][0].get('route')
                print(f'| `{row}@{field}` | {route} | {clock(key("off")):.2f} s | {ratio:.3f} | '
                      f'{clock(key("off+columns")):.2f} s | {ratio_columns:.3f} | '
                      f'{peak(key("off")):.0f} MiB | {peak(key("on")):.0f} MiB | '
                      f'{peak(key("off+columns")):.0f} MiB | {peak(key("on+columns")):.0f} MiB | '
                      f'{cut:.1%} |')
        print()

    same_counters = None
    if args.counters:
        by = {}
        for r in load([args.counters]):
            work = {k: v for k, v in r['counters'].items() if not k.endswith('_ns')}
            by.setdefault((r['row'], r['field']), {})[r['arm']] = (work, r['basis_sha256'])
        differing = [k for k, v in by.items() if v['off'] != v['on']]
        same_counters = not differing
        names = sorted(next(iter(by.values()))['off'][0])
        print(f'Work counters (forced signature engine, `--stages`): {len(by)} rows, '
              f'{len(names)} counters each ({", ".join(names)}). '
              f'Rows where off and on differ: {differing or "none"}.\n')

    print('### Gate\n')
    print(f'- Attempts: {sum(len(v) for v in cells.values())}, all complete. '
          f'One digest per row across every arm and worker count: {one_digest}.')
    print(f'- Route, batches, matrix extents and basis size equal across arms in every cell: '
          f'{one_shape}.')
    if same_counters is not None:
        print(f'- Work counters unchanged: {same_counters}.')
    print(f'- Pairs slower than {SLOWER}: '
          + (', '.join(f'`{r}` at {w} ({n}) {v:.3f}' for r, w, n, v in slow) or 'none') + '.')
    for field in FIELDS:
        met = [row for row in MEMORY_ROWS if cuts.get((row, field), 0) >= CUT]
        print(f'- Memory rows at {field} with a cut of at least {CUT:.0%} under `--column-basis`: '
              f'{len(met)} of {len(MEMORY_ROWS)} '
              f'({", ".join(f"{row} {cuts[row, field]:.1%}" for row in MEMORY_ROWS if (row, field) in cuts)}).')


def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest='command', required=True)
    for name, go in (('run', run), ('counters', counters)):
        p = sub.add_parser(name)
        for flag in ('bin', 'inputs', 'cpus', 'out'):
            p.add_argument(f'--{flag}', required=True)
        p.add_argument('--fields', nargs='+', default=FIELDS)
        p.add_argument('--rows', nargs='+', default=ROWS)
        if name == 'run':
            p.add_argument('--workers', type=int, required=True)
            p.add_argument('--rounds', type=int, required=True)
        p.set_defaults(go=go)
    t = sub.add_parser('tables')
    t.add_argument('records', nargs='+')
    t.add_argument('--counters')
    t.set_defaults(go=tables)
    args = parser.parse_args()
    args.go(args)


if __name__ == '__main__':
    main()
