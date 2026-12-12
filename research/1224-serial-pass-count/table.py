#!/usr/bin/env python3
"""#1224: tables from `pass-count` lines, one line per batch the serial pass reduced.

    table.py table FILE...     one section per file, Markdown
    table.py summary FILE...   one line per file

A file holds the `pass-count {json}` lines `m34_matrix` wrote to standard error when built with
`research-pass-count` and run with `ZEEBRA_PASS_COUNT_X=k`; `.gz` is read as gzip. Above one
worker only the batches the parallel cascade abandoned are read. A share is of the pass's own
multiply-accumulates, each batch weighted by its own clock when batches are summed.
"""
import gzip
import json
import sys

CLASS = ('dx', 'dy', 'rows', 'promoted', 'elements', 'zeros', 'singular', 'earlier', 'later',
         'reducer', 'same', 'cross', 'reached_rows', 'reached')
WORKERS = (8, 32)
PREFIX = 'pass-count '


def batches(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line[len(PREFIX):]) for line in f if line.startswith(PREFIX)]


def makespan(jobs, workers):
    """A bound no schedule of indivisible jobs beats: the largest job, or an even split."""
    return max(max(jobs, default=0), sum(jobs) / workers)


def split(batch):
    """What a split leaves of one batch: by connected rows, and by joined bidegree classes."""
    classes = [dict(zip(CLASS, c)) for c in batch['classes']]
    groups = batch['class_groups']
    return dict(
        later=sum(c['later'] for c in classes),
        rows=sum(c['rows'] for c in classes),
        promoted=sum(c['promoted'] for c in classes),
        classes=len(classes),
        reducer=sum(c['reducer'] for c in classes),
        same=sum(c['same'] for c in classes),
        cross=sum(c['cross'] for c in classes),
        reached=sum(c['reached'] for c in classes),
        reached_rows=sum(c['reached_rows'] for c in classes),
        clean=batch['clean_later'],
        clean_components=batch['clean_components'],
        dirty=[g[0] for g in batch['promoted_components']],
        groups=len(groups),
        group_clean=sum(g[0] for g in groups if g[2] == 0),
        group_dirty=[g[0] for g in groups if g[2] > 0],
    )


def share(part, whole):
    return f'{100 * part / whole:.1f}%' if whole else '–'


def read(path):
    every = [(b, split(b)) for b in batches(path)]
    return [(b, s) for b, s in every if b['fallback']] or every


def totals(rows):
    """Seconds of the pass by what a split does with them."""
    t = dict(seconds=0.0, clean=0.0, dirty=0.0, group_clean=0.0, group_dirty=0.0, cross=0.0,
             later=0, promoted=0, rows=0, reached=0.0, reached_rows=0)
    left = {(level, w): 0.0 for level in ('rows', 'classes') for w in WORKERS}
    for b, s in rows:
        seconds = b['loop_ns'] / 1e9
        per = seconds / s['later'] if s['later'] else 0.0
        t['seconds'] += seconds
        t['clean'] += per * s['clean']
        t['dirty'] += per * sum(s['dirty'])
        t['group_clean'] += per * s['group_clean']
        t['group_dirty'] += per * sum(s['group_dirty'])
        t['cross'] += per * s['cross']
        t['reached'] += per * s['reached']
        t['reached_rows'] += s['reached_rows']
        t['later'] += s['later']
        t['promoted'] += s['promoted']
        t['rows'] += s['rows']
        for w in WORKERS:
            left['rows', w] += per * makespan(s['dirty'], w)
            left['classes', w] += per * makespan(s['group_dirty'], w)
    return t, left


def table(path):
    rows = read(path)
    print(f'### `{path}`\n')
    print('| Batch | Degree | Rows | Promoted | Classes | Products | Loop s '
          '| Reducer / same / cross | Unpromoted groups, share | Promoted groups, largest '
          '| Class groups, unpromoted share, largest | Reached rows, share |')
    print('|--:|--:|--:|--:|--:|--:|--:|---|---|---|---|---|')
    for b, s in rows:
        later = s['later']
        print(f"| {b['batch']} | {b['degree']} | {s['rows']} | {s['promoted']} | {s['classes']} "
              f"| {later} | {b['loop_ns'] / 1e9:.3f} "
              f"| {share(s['reducer'], later)} / {share(s['same'], later)} / "
              f"{share(s['cross'], later)} "
              f"| {s['clean_components']}, {share(s['clean'], later)} "
              f"| {len(s['dirty'])}, {share(max(s['dirty'], default=0), later)} "
              f"| {s['groups']}, {share(s['group_clean'], later)}, "
              f"{share(max(s['group_dirty'], default=0), later)} "
              f"| {s['reached_rows']}, {share(s['reached'], later)} |")
    t, left = totals(rows)
    print()
    print(f"Pass: {t['seconds']:.3f} s over {len(rows)} batches, {t['rows']} rows "
          f"({t['promoted']} promoted), {t['later']} products.\n")
    for name, level, clean, dirty in (('connected rows', 'rows', 'clean', 'dirty'),
                                      ('bidegree classes', 'classes', 'group_clean',
                                       'group_dirty')):
        divided = ', '.join(
            f"{share(t[dirty] - left[level, w], t['seconds'])} at {w} workers" for w in WORKERS)
        print(f"- Split by {name}: removes {share(t[clean], t['seconds'])} (groups with no "
              f"promoted row); of the {share(t[dirty], t['seconds'])} in promoted groups, a team "
              f"takes {divided} off the longest job.")
    print(f"- On a pivot of another class: {share(t['cross'], t['seconds'])}.")
    print(f"- A promotion reaches {t['reached_rows']} rows, {share(t['reached'], t['seconds'])} "
          "of the pass.")
    print()
    by_class = {}
    for b, s in rows:
        for c in b['classes']:
            c = dict(zip(CLASS, c))
            key = (b['degree'], c['dx'], c['dy'])
            agg = by_class.setdefault(key, dict(rows=0, promoted=0, later=0, cross=0, elements=0))
            for k in agg:
                agg[k] += c[k]
    print("| Degree | (d_x, d_y) | Rows | Promoted | Elements | Products | Of the pass "
          "| On another class's pivot |")
    print('|--:|---|--:|--:|--:|--:|--:|--:|')
    for (degree, dx, dy), c in sorted(by_class.items()):
        print(f"| {degree} | ({dx}, {dy}) | {c['rows']} | {c['promoted']} | {c['elements']} "
              f"| {c['later']} | {share(c['later'], t['later'])} "
              f"| {share(c['cross'], c['later'])} |")
    print()


def summary(path):
    rows = read(path)
    t, left = totals(rows)
    touched = t['group_clean'] + t['group_dirty'] - left['classes', 32]
    print(f"{path}: batches {len(rows)} rows {t['rows']} promoted {t['promoted']} "
          f"pass {t['seconds']:.3f} s | split by classes: removes "
          f"{share(t['group_clean'], t['seconds'])}, divides at 32 "
          f"{share(t['group_dirty'] - left['classes', 32], t['seconds'])}, together "
          f"{share(touched, t['seconds'])} | by rows: removes {share(t['clean'], t['seconds'])}, "
          f"divides at 32 {share(t['dirty'] - left['rows', 32], t['seconds'])} | cross "
          f"{share(t['cross'], t['seconds'])} | reached {t['reached_rows']} rows "
          f"{share(t['reached'], t['seconds'])}")


if __name__ == '__main__':
    if len(sys.argv) < 3 or sys.argv[1] not in ('table', 'summary'):
        sys.exit(__doc__)
    for path in sys.argv[2:]:
        (table if sys.argv[1] == 'table' else summary)(path)
