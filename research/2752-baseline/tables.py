#!/usr/bin/env python3
"""M49 A (#2752): records, ledger and tables of the jobs this directory declares.

    tables.py extract JOB_DIR... --out FILE.jsonl.gz      # #2277's extract: floor, baseline and main jobs
    tables.py extract-panel JOB_ID... --out short-records.jsonl.gz   # #2279's extract: the short-* jobs
    tables.py tables > tables.md

A baseline cell is the median of the engine's `call_ns` over the attempts that completed unflagged;
`main ÷ z0` is #2277's paired ratio with its bootstrap interval (development mode, descriptive).
The floor is `tools/guard_protocol.py`'s. A short cell is Zeebra ÷ grobx paired within one job,
#2279's interval; *behind* is an interval wholly above 1 (plan section 4).
"""
import collections
import gzip
import importlib.util
import json
import math
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


T = _load('tables_2277', ROOT / 'research/2277-combined/tables.py')
PT = _load('tables_2279', ROOT / 'research/2279-panel/tables.py')
sys.path.insert(0, str(ROOT / 'tools'))
import guard_protocol as gp  # noqa: E402

FILES = dict(floor='floor-records.jsonl.gz', cells='records.jsonl.gz', main='main-records.jsonl.gz',
             short='short-records.jsonl.gz')
TITLES = [('air', 'AIR chain heights 1–4, basis'), ('wide', 'Held-out bilinear 4×12 s8014 at BabyBear'),
          ('mq14', 'Dense MQ-14 at BabyBear'), ('b8', 'Bilinear 8×8 at BabyBear')]
GIB = 1 << 30
# M48 I's panel on the final tree (`research/2631-integration/panel-tables.md` §2.1), the cells re-read here.
M48 = json.loads((HERE / 'm48-short-cells.json').read_text()) if (HERE / 'm48-short-cells.json').exists() else {}


def read(name):
    path = HERE / FILES[name]
    return [json.loads(line) for line in gzip.open(path, 'rt')] if path.exists() else []


def ledger(sets):
    print('## 0. Ledger\n\n| Job | Id | Mode | Attempts | Complete and unflagged | Flagged | Child wall (s) |\n'
          '|---|---|---|--:|--:|--:|--:|')
    total = 0.0
    for records in sets:
        by_job = collections.defaultdict(list)
        for r in records:
            by_job[(r['label'], r['job'], r.get('mode', ''))].append(r)
        for (label, job, mode), rs in sorted(by_job.items()):
            wall = sum(r.get('process_wall_ns') or 0 for r in rs) / 1e9
            total += wall
            ok = sum(bool((r.get('complete') or r.get('outcome') == 'completed') and not r['flagged']) for r in rs)
            print(f"| `{label.removeprefix('m49-a-')}` | `{job}` | {mode} | {len(rs)} | {ok} | "
                  f"{sum(bool(r['flagged']) for r in rs)} | {wall:.0f} |")
    print(f'| | | | | | | **{total:.0f} ({total / 3600:.2f} h)** |')


def floor_table(records):
    found = gp.floors(records, 'z0')
    cells = gp.cells_of(records)
    print('\n## 1. The layout floor, Z0 (`v0.13.0`)\n')
    for w, fl in sorted(found.items()):
        worst = max(fl.per_row, key=fl.per_row.get)
        print(f'- **{w} workers:** floor {fl.s:.4f} over {fl.rows} rows; widest row `{worst}` at '
              f'{fl.per_row[worst]:.4f}.')
    for w, fl in sorted(found.items()):
        print(f'\n### {w} workers\n\n| Row | l0 median (s) | l1 ÷ l0 | l2 ÷ l0 | Widest ÷ narrowest | '
              'Spread (log sd) |\n|---|--:|--:|--:|--:|--:|')
        for row in sorted(fl.per_row):
            _, logs = gp._medians(cells[(row, w)], 'z0', gp.LAYOUTS)
            m = [math.exp(x) for x in logs]
            print(f'| `{row}` | {m[0] / 1e9:.3f} | {m[1] / m[0]:.4f} | {m[2] / m[0]:.4f} | '
                  f'{max(m) / min(m):.4f} | {fl.per_row[row]:.4f} |')


def cells_table(records):
    clean = [r for r in records if r['complete'] and not r['flagged']]
    print('\n## 2. The baseline cells, Z0\n')
    for group, title in TITLES:
        cells = collections.defaultdict(list)
        for r in clean:
            if r['arm'].partition('-')[0] == group:
                cells[(r['instance'], r['workers'])].append(r)
        if not cells:
            continue
        print(f'\n### {title} (`{group}`)\n\n| Row | Workers | Attempts | Median (s) | Range (s) | '
              'Largest peak (GiB) | Route | Basis digest |\n|---|--:|--:|--:|---|--:|---|---|')
        for (inst, w), rs in sorted(cells.items(), key=lambda kv: (kv[0][0], kv[0][1])):
            t = sorted(r['clock_ns'] / 1e9 for r in rs)
            digests = {r['digest'] for r in rs}
            digest = f'`{next(iter(digests))[:12]}`' if len(digests) == 1 else f'**DIVERGENT** {len(digests)}'
            peak = max(r.get('solver_peak_rss_bytes') or r.get('peak_rss_bytes') or 0 for r in rs) / GIB
            routes = ', '.join(sorted({str(r['route']) for r in rs}))
            print(f'| `{inst}` | {w} | {len(rs)} | {statistics.median(t):.3f} | {t[0]:.3f}–{t[-1]:.3f} | '
                  f'{peak:.2f} | {routes} | {digest} |')


def main_table(path):
    print("\n## 3. `main` (`c44997c0`) beside Z0, development mode\n")
    if not path.exists():
        print('Not read yet.')
        return
    records = T.load(path)
    T.TITLES = dict(TITLES)
    for group, _ in TITLES:
        T.block(records, group)


def short_table(records):
    print('\n## 4. The panel\'s short grobx cells, Zeebra (Z0) ÷ grobx 0.202.2, paired in one job\n')
    if not records:
        print('Not read yet.')
        return
    cells = PT.cells_of(records)
    print('| Row | Workers | Zeebra (s) | grobx (s) | Zeebra ÷ grobx [95%] (pairs) | Standing | M48 I, final tree |')
    print('|---|--:|--:|--:|--:|---|--:|')
    for (inst, w), arms in sorted(cells.items(), key=lambda kv: (kv[0][1], kv[0][0])):
        ci = PT.interval(PT.pairs(arms.get(PT.Z, []), arms.get(PT.G, [])), f'{inst}/{w}/grobx')
        standing = ('behind' if ci[1] > 1 else 'ahead' if ci[2] < 1 else 'level') if ci and ci[3] > 1 else '–'
        before = M48.get(f'{inst}@{w}', '–')
        print(f"| `{inst}` | {w} | {PT.seconds(arms.get(PT.Z, [])) or '–'} | {PT.seconds(arms.get(PT.G, [])) or '–'} | "
              f'{PT.show(ci)} | {standing} | {before} |')
    digests = collections.defaultdict(set)
    for r in records:
        if PT.sample(r) and r.get('basis_sha256'):
            digests[r['instance']].add(r['basis_sha256'])
    split = {k: v for k, v in digests.items() if len(v) > 1}
    print('\nBasis digests: ' + ('one a row across Zeebra and grobx.' if not split else
                                 'rows with more than one digest: ' + ', '.join(f'`{k}`' for k in split) + '.'))


def not_timed(sets):
    print('\n## 5. Attempts that are not samples\n')
    bad = [r for records in sets for r in records
           if not ((r.get('complete') or r.get('outcome') == 'completed') and not r['flagged'])]
    if not bad:
        print('Every attempt completed unflagged.')
    for r in bad:
        print(f"- `{r.get('attempt', r.get('job'))}` {r['instance']} `{r.get('arm', r.get('engine'))}` "
              f"w{r['workers']} rep {r['rep']}: {r.get('status', r.get('outcome'))}"
              f"{', flagged ' + str(r.get('reasons')) if r['flagged'] else ''}")


def tables():
    floor, cells, main, short = (read(n) for n in FILES)
    print('# M49 A, the baseline: tables (#2752)\n')
    print('Generated by `tables.py tables` from the record files beside it; the note is '
          '[`docs/research/m49-a-baseline.md`](../../docs/research/m49-a-baseline.md). Z0 is `v0.13.0` '
          "(`8e34a8d0`), `main` is `c44997c0`, each with no flag. Seconds are the engine's `call_ns`.\n")
    ledger([floor, cells, main, short])
    if floor:
        floor_table(floor)
    cells_table(cells)
    main_table(HERE / FILES['main'])
    short_table(short)
    not_timed([floor, cells, main, short])


def main_():
    if sys.argv[1:] == ['tables']:
        tables()
    elif sys.argv[1:2] == ['extract-panel']:
        sys.argv.pop(1)
        sys.argv.insert(1, 'extract')
        PT.main()
    else:
        T.main()


if __name__ == '__main__':
    main_()
