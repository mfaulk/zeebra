#!/usr/bin/env python3
"""Records and tables for #1652 step 2's reads.

    tables.py extract JOB_DIR... records.jsonl.gz
    tables.py tables records.jsonl.gz

`extract` is `../1573-m38-integration/tables.py`'s, which keeps the field. A ratio is the median
of the per-repetition ratios of two arms of one job at one worker count, with a paired-bootstrap
95% interval; a speedup is its reciprocal. Flagged attempts are left out.
"""
import collections
import gzip
import json
import math
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve()
sys.path.insert(0, str(HERE.parents[2] / 'tools'))
sys.path.insert(0, str(HERE.parents[1] / '1573-m38-integration'))
import bench_stats  # noqa: E402
import tables as m38i  # noqa: E402

FAMILY = {'gen-chandrasekhar-h': 'R1 Chandrasekhar-H', 'katsura': 'R2 Katsura/Eco',
          'eco': 'R2 Katsura/Eco', 'mq-full': 'R3 dense MQ', 'noon': 'R4 Noon'}
BAR, FLOOR, SLOWER, RSS = 1.15, 1.00, 1.02, 1.10


def family(row):
    return next(v for k, v in FAMILY.items() if row.startswith(k))


def load(path):
    ok = collections.defaultdict(dict)
    rss = collections.defaultdict(list)
    digests = collections.defaultdict(set)
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    for r in records:
        if r['complete']:
            digests[(r['read'], r['field'], r['row'])].add(r['digest'])
        if r['complete'] and not r['flagged'] and r['ns'] is not None:
            key = (r['read'], r['field'], r['row'], r['arm'], r['workers'])
            ok[key][r['rep']] = r['ns'] / 1e9
            if r.get('call_peak_rss_bytes'):
                rss[key].append(r['call_peak_rss_bytes'])
    return records, ok, rss, digests


def ratio(ok, read, field, row, num, den, workers):
    a, b = ok.get((read, field, row, num, workers)), ok.get((read, field, row, den, workers))
    if not a or not b or not set(a) & set(b):
        return None
    return bench_stats.paired_ratio(bench_stats.paired_ratios(a, b),
                                    seed=f'1652/{read}/{field}/{row}/{num}/{den}/{workers}')


def show(ci):
    return '–' if ci is None else f'{ci.median:.3f} ({ci.lo:.3f}–{ci.hi:.3f})'


def geo(values):
    return math.exp(statistics.mean(math.log(v) for v in values))


def tables(path):
    records, ok, rss, digests = load(path)
    for read in dict.fromkeys(r['read'] for r in records):
        mine = [r for r in records if r['read'] == read]
        arms = list(dict.fromkeys(r['arm'] for r in mine))
        cells = list(dict.fromkeys((r['field'], r['row']) for r in mine))
        counts = sorted({r['workers'] for r in mine})
        flagged = sum(r['flagged'] for r in mine)
        void = {r['session_void'] for r in mine}
        print(f'## `{read}`\n')
        print(f'{len(mine)} attempts, {flagged} flagged, session void: {sorted(map(str, void))}; '
              f'job `{mine[0]["job"]}`.\n')
        print('Each arm ÷ `z0` (below 1 is faster), median and 95% interval.\n')
        print('| Field | Row | Workers | `z0` (s) | ' + ' | '.join(f'`{a}`' for a in arms[1:]) + ' |')
        print('|---|---|--:|--:|' + '--:|' * (len(arms) - 1))
        for field, row in cells:
            for w in counts:
                base = ok.get((read, field, row, 'z0', w))
                if not base:
                    continue
                print(f'| {field} | {row} | {w} | {statistics.median(base.values()):.3f} | '
                      + ' | '.join(show(ratio(ok, read, field, row, a, 'z0', w)) for a in arms[1:])
                      + ' |')
        if 's-on' in arms:
            print('\n### Adoption (`s-on`)\n')
            print('Speedup at 8 workers (`z0` ÷ `s-on`, and `s-off` ÷ `s-on`), by family:\n')
            print('| Field | Family | Rows: speedup vs `z0` | Geomean vs `z0` | Geomean vs `s-off` | Passes |')
            print('|---|---|---|--:|--:|---|')
            for field in dict.fromkeys(f for f, _ in cells):
                by = collections.defaultdict(list)
                for f, row in cells:
                    if f == field:
                        by[family(row)].append(row)
                for fam, rows in by.items():
                    vz = [ratio(ok, read, field, r, 'z0', 's-on', 8) for r in rows]
                    vo = [ratio(ok, read, field, r, 's-off', 's-on', 8) for r in rows]
                    if any(v is None for v in vz + vo):
                        continue
                    g, go = geo([v.median for v in vz]), geo([v.median for v in vo])
                    passes = g >= BAR and min(v.median for v in vz) >= FLOOR
                    print(f'| {field} | {fam} | '
                          + ', '.join(f'{r} {v.median:.3f}' for r, v in zip(rows, vz))
                          + f' | {g:.3f} | {go:.3f} | {"yes" if passes else "no"} |')
            worst = max(((ratio(ok, read, f, r, 's-on', 'z0', w), f, r, w) for f, r in cells
                         for w in counts if ratio(ok, read, f, r, 's-on', 'z0', w)),
                        key=lambda t: t[0].median)
            print(f'\nSlowest `s-on` ÷ `z0`: {worst[0].median:.3f} ({worst[1]}/{worst[2]}, '
                  f'{worst[3]} workers); the bar is {SLOWER}.\n')
            print('Peak RSS, median `s-on` ÷ median `z0`:\n')
            peaks = []
            for f, r in cells:
                for w in counts:
                    on, z = rss.get((read, f, r, 's-on', w)), rss.get((read, f, r, 'z0', w))
                    if on and z:
                        peaks.append((statistics.median(on) / statistics.median(z), f, r, w))
            if peaks:
                top = max(peaks)
                print(f'largest {top[0]:.3f} ({top[1]}/{top[2]}, {top[3]} workers) of {len(peaks)} '
                      f'cells; the bar is {RSS}.\n')
            else:
                print('no peak RSS recorded.\n')
        same = all(len(digests[(read, f, r)]) == 1 for f, r in cells)
        print(f'Basis digests: {"equal across arms and worker counts on every row" if same else "DIFFER"}.\n')


def main():
    if len(sys.argv) < 3 or sys.argv[1] not in ('extract', 'tables'):
        sys.exit(__doc__)
    if sys.argv[1] == 'extract':
        m38i.extract(sys.argv[2:-1], sys.argv[-1])
    else:
        tables(sys.argv[2])


if __name__ == '__main__':
    main()
