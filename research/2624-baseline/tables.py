#!/usr/bin/env python3
"""M48 A, the baseline (#2624): records, ledger and tables of the jobs this directory declares.

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py ledger JOB_DIR...            # child wall spent, in seconds
    tables.py tables > tables.md           # reads the record files named in FILES

`extract` and `ledger` are #2277's (`research/2277-combined/tables.py`). The baseline cells have one
arm, so a cell is the median of the engine's `call_ns` over the attempts that completed unflagged.
The floor and the guard cells are decided by `tools/guard_protocol.py`, whose functions this calls;
the gate's table is the one `guard_protocol.py gate` prints.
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
spec = importlib.util.spec_from_file_location('tables_2277', ROOT / 'research/2277-combined/tables.py')
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
sys.path.insert(0, str(ROOT / 'tools'))
import guard_protocol as gp  # noqa: E402

FILES = dict(floor='floor-records.jsonl.gz', guards='guard-records.jsonl.gz', k13='k13-records.jsonl.gz',
             cells='records.jsonl.gz')
TITLES = [('wide', 'Planted MQ-20 at 2^31 - 1 and held-out bilinear 4×12'),
          ('air', 'AIR chain heights 1–4, basis'), ('b8', 'Bilinear 8×8 at BabyBear')]
GIB = 1 << 30


def read(name):
    path = HERE / FILES[name]
    return [json.loads(line) for line in gzip.open(path, 'rt')] if path.exists() else []


def ledger(sets):
    print('## 0. Ledger\n\n| Job | Id | Attempts | Complete and unflagged | Flagged | Child wall (s) |\n'
          '|---|---|--:|--:|--:|--:|')
    total = 0.0
    for records in sets:
        by_job = collections.defaultdict(list)
        for r in records:
            by_job[(r['label'], r['job'])].append(r)
        for (label, job), rs in by_job.items():
            wall = sum(r['process_wall_ns'] or 0 for r in rs) / 1e9
            total += wall
            ok = sum(bool(r['complete'] and not r['flagged']) for r in rs)
            print(f"| `{label}` | `{job}` | {len(rs)} | {ok} | {sum(bool(r['flagged']) for r in rs)} | {wall:.0f} |")
    print(f'| | | | | | **{total:.0f} ({total / 3600:.2f} h)** |')


def floor_table(records):
    found = gp.floors(records, 'z0')
    cells = gp.cells_of(records)
    print('\n## 1. The layout floor, Z0 (`v0.12.0`)\n')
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


def gate_table(title, records, num, den, note=''):
    print(f'\n## {title}\n')
    if not records:
        print('Not read yet.')
        return
    found = gp.read_floors(HERE / 'floor.json')
    result = gp.gate(records, num, den, found)
    print(gp.table(result, num, den))
    print(f'\n`guard_protocol.py gate` status: {result.status}.{note}')


def cells_table(records):
    clean = [r for r in records if r['complete'] and not r['flagged']]
    print('\n## 4. The baseline cells')
    for group, title in TITLES:
        cells = collections.defaultdict(list)
        for r in clean:
            if r['arm'].partition('-')[0] == group:
                cells[(r['instance'], r['workers'])].append(r)
        if not cells:
            continue
        print(f'\n### {title} (`{group}`)\n\n| Row | Workers | Attempts | Median (s) | Range (s) | '
              'Largest peak (GiB) | Route | Basis digest |\n|---|--:|--:|--:|---|--:|---|---|')
        for (inst, w), rs in sorted(cells.items()):
            t = sorted(r['clock_ns'] / 1e9 for r in rs)
            digests = {r['digest'] for r in rs}
            digest = f'`{next(iter(digests))[:12]}`' if len(digests) == 1 else f'**DIVERGENT** {len(digests)}'
            peak = max(r.get('solver_peak_rss_bytes') or r.get('peak_rss_bytes') or 0 for r in rs) / GIB
            routes = ', '.join(sorted({str(r['route']) for r in rs}))
            print(f'| `{inst}` | {w} | {len(rs)} | {statistics.median(t):.3f} | {t[0]:.3f}–{t[-1]:.3f} | '
                  f'{peak:.2f} | {routes} | {digest} |')


def not_timed(sets):
    print('\n## 5. Not timed\n')
    bad = [r for records in sets for r in records if not (r['complete'] and not r['flagged'])]
    if not bad:
        print('Every attempt completed unflagged.')
    for r in bad:
        print(f"- `{r['attempt']}` {r['instance']} `{r['arm']}` w{r['workers']} rep {r['rep']}: "
              f"{r['status']}{', flagged ' + str(r['reasons']) if r['flagged'] else ''}")


def tables():
    sets = [read(name) for name in FILES]
    floor, guards, k13, cells = sets
    print('# M48 A, the baseline: tables (#2624)\n')
    print('Generated by `tables.py tables` from the record files beside it; the note is '
          '[`docs/research/m48-a-baseline.md`](../../docs/research/m48-a-baseline.md). Z0 is `v0.12.0` '
          '(`8c8b6836`), `m46` is `v0.11.0` (`4d6333ae`), each with no flag. Seconds are the engine\'s '
          '`call_ns`.\n')
    ledger(sets)
    if floor:
        floor_table(floor)
    # The katsura-13 cell's layout read decides that cell of the guards; a pair is always inside one job.
    gate_table('2. The guards under the protocol, Z0 ÷ `v0.11.0`', guards + k13, 'z0', 'm46')
    gate_table('3. `katsura-13@babybear` at 8 workers, declared into a layout read, Z0 ÷ `v0.11.0`', k13,
               'z0', 'm46', ' The set line and the status are of this one cell alone, which is not a set; the '
               "guards' set at 8 workers, with this cell's layout-averaged ratio in it, is §2's.")
    cells_table(cells)
    not_timed(sets)


def main():
    if sys.argv[1:] == ['tables']:
        tables()
    else:
        T.main()


if __name__ == '__main__':
    main()
