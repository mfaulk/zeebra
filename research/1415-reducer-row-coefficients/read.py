#!/usr/bin/env python3
"""#1415: shared reducer coefficients off against on, for the default decision.

  read.py run --bin BIN [--control MAIN_BIN] --inputs DIR --cpus LIST --workers N --rounds R
              --out FILE [--fields m31 w59] [--rows ROW ...]
  read.py counters --bin RESEARCH_BIN --inputs DIR --cpus LIST --out FILE
  read.py tables TIMED.jsonl.gz [...] [--counters COUNTERS.jsonl.gz]

`run` executes `m34_matrix --engine adaptive --column-basis` once per row, arm and round under
`taskset -c LIST` and appends one JSON line per attempt. The two arms are one flag of one binary,
given explicitly either way, so the argv does not depend on the library default. With
`--control`, a third arm runs a binary built before the change with neither flag: the off arm is
new code too, so it is read against what it replaces. The arm order rotates by round and is
reversed on odd rounds. `counters` runs the forced signature engine with `--stages` once per row and
arm, for the work counters the dispatcher's reply does not carry. `tables` prints the note's tables
and the gate.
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
    ('off', ['--no-shared-coefficients', '--column-basis']),
    ('on', ['--shared-coefficients', '--column-basis']),
]
CONTROL = ('main', ['--column-basis'])
KEEP = ('status', 'route', 'team', 'basis_sha256', 'basis_elements', 'call_ns',
        'call_peak_rss_bytes', 'batches', 'max_matrix_rows', 'max_matrix_columns',
        'lane_batches', 'scan_batches', 'peak_live_bytes', 'counters')
MIB = 1 << 20
SLOWER = 1.02
CUT = 0.20
# grobx at return, MiB: docs/research/m37-z0-scores.md §4. Gate M is 1.5 times it.
GROBX = {('eco-13', 'm31'): 60, ('eco-13', 'w59'): 80,
         ('gen-chandrasekhar-h-12', 'm31'): 107, ('gen-chandrasekhar-h-12', 'w59'): 147,
         ('gen-chandrasekhar-h-13', 'm31'): 366, ('gen-chandrasekhar-h-13', 'w59'): 507,
         ('katsura-12', 'm31'): 55, ('katsura-12', 'w59'): 72}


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
            arms = ARMS + ([CONTROL] if args.control else [])
            order = arms[rnd % len(arms):] + arms[:rnd % len(arms)]
            if rnd % 2:
                order = order[::-1]
            for field in args.fields:
                for row in args.rows:
                    for arm, flags in order:
                        flags = ['--engine', 'adaptive', '--workers', str(args.workers)] + flags
                        record = {'row': row, 'field': field, 'arm': arm, 'round': rnd,
                                  'workers': args.workers, 'cpus': args.cpus,
                                  **attempt(args.control if arm == 'main' else args.bin, args.inputs,
                                            args.cpus, row, field, flags)}
                        out.write(json.dumps(record, sort_keys=True) + '\n')
                        out.flush()
                        print(row, field, arm, rnd, record['status'], record.get('route'),
                              record['call_peak_rss_bytes'] // MIB, 'MiB',
                              f"{record['call_ns'] / 1e9:.2f} s", flush=True)


def counters(args):
    with open(args.out, 'a') as out:
        for field in args.fields:
            for row in args.rows:
                for arm, flags in ARMS:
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
        ratios = [r['call_ns'] / by_round[r['round']] for r in cells[arm]]
        return statistics.median(ratios), min(ratios), max(ratios)

    slow, cuts = [], {}
    for workers in sorted({k[0] for k in cells}):
        rounds = max(len(v) for k, v in cells.items() if k[0] == workers)
        print(f'### {workers} worker{"s" if workers > 1 else ""}, {rounds} rounds\n')
        print('| Row | Route | Main (s) | Off (s) | On (s) | Off ÷ main | On ÷ off | (range) | On ÷ main | '
              'Peak main | Peak off | Peak on | Cut | 1.5 × grobx at return | Peak on ÷ grobx |')
        print('|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
        for field in FIELDS:
            for row in ROWS:
                key = lambda arm: (workers, row, field, arm)  # noqa: E731
                if key('off') not in cells:
                    continue
                ratio, lo, hi = paired(key('off'), key('on'))
                cut = 1 - peak(key('on')) / peak(key('off'))
                if ratio > SLOWER:
                    slow.append((f'{row}@{field}', workers, 'on ÷ off', ratio))
                main = key('main') in cells
                off_main = paired(key('main'), key('off'))[0] if main else None
                on_main = paired(key('main'), key('on'))[0] if main else None
                for label, value in (('off ÷ main', off_main), ('on ÷ main', on_main)):
                    if value and value > SLOWER:
                        slow.append((f'{row}@{field}', workers, label, value))
                if workers == 1 and row in MEMORY_ROWS:
                    cuts[row, field] = cut
                route = cells[key('off')][0].get('route')
                grobx = GROBX.get((row, field))
                against = (f'{1.5 * grobx:.0f} | {peak(key("on")) / grobx:.2f}' if grobx and workers == 1
                           else '| ')
                cell = lambda v, f: format(v, f) if v is not None else ''  # noqa: E731
                print(f'| `{row}@{field}` | {route} | {cell(clock(key("main")) if main else None, ".2f")} | '
                      f'{clock(key("off")):.2f} | {clock(key("on")):.2f} | {cell(off_main, ".3f")} | '
                      f'{ratio:.3f} | {lo:.3f}–{hi:.3f} | {cell(on_main, ".3f")} | '
                      f'{cell(peak(key("main")) if main else None, ".0f")} | {peak(key("off")):.0f} | '
                      f'{peak(key("on")):.0f} | {cut:.1%} | {against} |')
        print()

    same_counters = None
    if args.counters:
        by = {}
        for r in load([args.counters]):
            work = {k: v for k, v in r['counters'].items() if not k.endswith('_ns')}
            work.update({k: r[k] for k in ('lane_batches', 'scan_batches', 'peak_live_bytes')})
            by.setdefault((r['row'], r['field']), {})[r['arm']] = (work, r['basis_sha256'])
        differing = [k for k, v in by.items() if v['off'] != v['on']]
        same_counters = not differing
        names = sorted(next(iter(by.values()))['off'][0])
        print(f'Work counters (forced signature engine, `--stages`): {len(by)} rows, '
              f'{len(names)} counters each ({", ".join(names)}). '
              f'Rows where off and on differ: {differing or "none"}.\n')

    print('### Gate\n')
    print(f'- Attempts: {sum(len(v) for v in cells.values())}, all complete. '
          f'One digest per row across both arms and worker counts: {one_digest}.')
    print(f'- Route, batches, matrix extents and basis size equal across arms in every cell: '
          f'{one_shape}.')
    if same_counters is not None:
        print(f'- Work counters unchanged: {same_counters}.')
    print(f'- Pairs slower than {SLOWER} (paired median): '
          + (', '.join(f'`{r}` at {w} ({n}) {v:.3f}' for r, w, n, v in slow) or 'none') + '.')
    for field in FIELDS:
        met = [row for row in MEMORY_ROWS if cuts.get((row, field), 0) >= CUT]
        print(f'- Memory rows at {field} with the library peak down at least {CUT:.0%}: '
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
            p.add_argument('--control')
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
