#!/usr/bin/env python3
"""#1542: the count. Exact heap peaks and per-batch held bytes from `sigf4_held_bytes`.

    count.py run --bin SIGF4_HELD_BYTES --out records.jsonl
    count.py tables records.jsonl[.gz]

`run` runs every arm once a row and field (the heap peak is a tracking allocator's, so one run is
the figure). `tables` prints the note's tables. Every byte figure is lengths times a `size_of`.
"""
import argparse
import gzip
import json
import subprocess
import sys

MIB = 2 ** 20
FIELDS = ['m31', 'w59']
ROWS = ['eco-13', 'katsura-12']
ARMS = [
    ('off', []),
    ('narrow', ['--narrow-columns']),
    ('no-lane31', ['--no-lane31']),
    ('no-lane31+narrow', ['--no-lane31', '--narrow-columns']),
]
# The accept (#1542): Eco-13 inside 1.5x grobx at w59, a cut of at least 20% at m31. grobx at
# return, MiB: docs/MILESTONE-PRIME-FIELD-THROUGHPUT.md section 13.4.
GROBX = {('eco-13', 'm31'): 60, ('eco-13', 'w59'): 80, ('katsura-12', 'm31'): 55, ('katsura-12', 'w59'): 72}


def load(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f]


def run(a):
    with open(a.out, 'a') as out:
        for field in FIELDS:
            for row in ROWS:
                for arm, flags in ARMS:
                    if arm.startswith('no-lane31') and field != 'm31':
                        continue
                    argv = [a.bin, '--field', field, '--row', row] + flags
                    r = json.loads(subprocess.run(argv, check=True, capture_output=True, text=True).stdout)
                    r['arm'] = arm
                    out.write(json.dumps(r) + '\n')
                    out.flush()
                    print(row, field, arm, round(r['heap_peak_bytes'] / MIB, 1), file=sys.stderr)


def moment(h):
    """A batch's bytes at its largest counted moment: its last target reduced, or its elements
    settled as field rows (16 bytes an entry) beside the block."""
    held = h['fixed'] + h['reducers'] + h['targets'] + h['basis']
    return held + max(h['finals'], 16 * h['element_entries'])


def tables(a):
    rs = {(r['row'], r['field'], r['arm']): r for r in load(a.records)}
    keys = [(row, field) for field in FIELDS for row in ROWS]
    print('## Heap peak by arm (MiB, exact)\n')
    print('| Row | off | narrow | cut | no lane | no lane, narrow | cut from off | digest equal |')
    print('|---|--:|--:|--:|--:|--:|--:|---|')
    for k in keys:
        m, n = rs[k + ('off',)], rs[k + ('narrow',)]
        cells = [f"{m['heap_peak_bytes'] / MIB:.1f}", f"{n['heap_peak_bytes'] / MIB:.1f}",
                 f"{100 * (1 - n['heap_peak_bytes'] / m['heap_peak_bytes']):.1f}%"]
        same = {r['basis_sha256'] for r in rs.values() if (r['row'], r['field']) == k}
        if k + ('no-lane31',) in rs:
            o, b = rs[k + ('no-lane31',)], rs[k + ('no-lane31+narrow',)]
            cells += [f"{o['heap_peak_bytes'] / MIB:.1f}", f"{b['heap_peak_bytes'] / MIB:.1f}",
                      f"{100 * (1 - b['heap_peak_bytes'] / m['heap_peak_bytes']):.1f}%"]
        else:
            cells += ['', '', '']
        print(f"| {k[0]}@{k[1]} | " + ' | '.join(cells) + f" | {len(same) == 1} |")

    print('\n## The batch at the largest counted moment, off (MiB)\n')
    print('| Row | batch | lane | columns | reducer entries | reducer block | of it, column indices '
          '| target entries | targets | finals | element entries | elements as field rows | fixed '
          '| basis before | counted moment | heap peak | rest |')
    print('|---|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
    for k in keys:
        r = rs[k + ('off',)]
        i, h = max(enumerate(r['held']), key=lambda x: moment(x[1]))
        mib = lambda b: f'{b / MIB:.1f}'  # noqa: E731
        print(f"| {k[0]}@{k[1]} | {i + 1} of {r['batches']} | {h['lane']} | {h['columns']:,} | "
              f"{h['reducer_entries']:,} | {mib(h['reducers'])} | {mib(h['reducer_indices'])} | "
              f"{h['target_entries']:,} | {mib(h['targets'])} | {mib(h['finals'])} | {h['element_entries']:,} | "
              f"{mib(16 * h['element_entries'])} | {mib(h['fixed'])} | {mib(h['basis'])} | {mib(moment(h))} | "
              f"{mib(r['heap_peak_bytes'])} | {mib(r['heap_peak_bytes'] - moment(h))} |")

    print('\n## Against the accept (heap peak, MiB; grobx at return from section 13.4)\n')
    print('| Row | grobx | 1.5 x grobx | off | narrow | narrow / grobx | cut |')
    print('|---|--:|--:|--:|--:|--:|--:|')
    for k in keys:
        m, n = rs[k + ('off',)]['heap_peak_bytes'] / MIB, rs[k + ('narrow',)]['heap_peak_bytes'] / MIB
        g = GROBX[k]
        print(f"| {k[0]}@{k[1]} | {g} | {1.5 * g:.0f} | {m:.1f} | {n:.1f} | {n / g:.2f} | {100 * (1 - n / m):.1f}% |")


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='cmd', required=True)
    r = sub.add_parser('run')
    r.add_argument('--bin', required=True)
    r.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    {'run': run, 'tables': tables}[a.cmd](a)


if __name__ == '__main__':
    main()
