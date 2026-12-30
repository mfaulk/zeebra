#!/usr/bin/env python3
"""M48 A, the standing panel on Z0 (`v0.12.0`) in two sessions (#2625).

    tables.py extract JOB_ID... --out records-s1.jsonl.gz     # #2279's extract, one line an attempt
    tables.py ledger JOB_ID...                                # child wall so far, seconds
    tables.py tables > tables.md                              # reads records-s1 and records-s2 beside it

Clocks, samples, pairs and intervals are #2279's (`research/2279-panel/tables.py`), which this
imports. M45's column is that panel's first session (`research/2279-panel/records.jsonl.gz`), the
same cell computed the same way. A 32-worker cell is ranked when every reading falls on one side
of 1: each session's median paired ratio, and each session's Zeebra median over the comparand's
fastest and slowest session medians (protocol 7.5 rule 3, as `research/2439-panel-second-session`
reads it); otherwise it is unstable.
"""
import collections
import importlib.util
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('tables_2279', HERE.parent / '2279-panel' / 'tables.py')
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
WORKSTATION = [r for r in T.ROWS if r not in T.AIR]


def load(name):
    path = HERE / name
    return [r for r in T.load(path) if r['engine'] not in (T.ZP, T.GL)] if path.exists() else []


def median(rs):
    got = [r['clock_ns'] / 1e9 for r in rs if T.sample(r)]
    return statistics.median(got) if got else None


def at32(records):
    """(instance, comparand) -> (paired ratio interval, Zeebra median s, comparand median s)."""
    out = {}
    for (instance, w), arms in T.cells_of(records).items():
        if w != 32:
            continue
        for comparand in T.COMPARANDS:
            ci = T.interval(T.pairs(arms.get(T.Z, []), arms.get(comparand, [])), f'{instance}/{w}/{comparand}')
            if ci:
                jobs = {r['job'] for r in arms[comparand] if T.sample(r)}
                out[instance, comparand] = (ci, median([r for r in arms[T.Z] if r['job'] in jobs]),
                                            median(arms[comparand]))
    return out


def standings(first, second):
    """(instance, comparand) -> (session 1, session 2, fastest, slowest readings, standing)."""
    a, b = at32(first), at32(second)
    out = {}
    for key in sorted(set(a) | set(b)):
        x, y = a.get(key), b.get(key)
        if not (x and y):
            out[key] = (x, y, None, 'one session')
            continue
        fast, slow = sorted((x[2], y[2]))
        against = [z / c for z in (x[1], y[1]) for c in (fast, slow)]
        readings = [x[0][0], y[0][0]] + against
        side = 'ahead' if max(readings) < 1 else 'behind' if min(readings) > 1 else 'unstable'
        out[key] = (x, y, (min(against), max(against)), side)
    return out


def row_table(cells, ratios, m45):
    print('## 2. Zeebra ÷ comparand, session 1, beside M45\n')
    print("Median paired ratio; below 1 Zeebra is faster. `¹` one pair, *r* refused, *t* the comparand stopped at "
          "the wall, *z* Zeebra stopped, – not run. The figure in brackets is M45's cell "
          '(`research/2279-panel`, final tree `1d0cf1e0`). Intervals are in §2.1.\n')
    print('| Row | ' + ' | '.join(f'{c} {w}' for c in T.COMPARANDS for w in T.COUNTS) + ' |')
    print('|---|' + '--:|' * (len(T.COMPARANDS) * len(T.COUNTS)))
    for instance, (title, _) in T.ROWS.items():
        line = []
        for comparand in T.COMPARANDS:
            for w in T.COUNTS:
                arms = cells.get((instance, w), {})
                ci, old = ratios.get((instance, w, comparand)), m45.get((instance, w, comparand))
                if ci:
                    text = f'{ci[0]:.2f}' + ('¹' if ci[3] == 1 else '')
                elif comparand in arms:
                    status = T.cell_status(arms, comparand)
                    text = ('*r*' if status == 'refused' else '*t*' if status.startswith('comparand: timeout')
                            else '*z*' if status.startswith('Zeebra:') else status)
                else:
                    text = '–'
                line.append(text + (f' ({old[0]:.2f})' if old else ''))
        print(f'| {title} | ' + ' | '.join(line) + ' |')
    print('\n### 2.1 Intervals\n\n| Row | Comparand | Workers | Zeebra ÷ comparand [95%] (pairs) | Standing | M45 | '
          'Change |\n|---|---|--:|--:|---|--:|--:|')
    for instance, (title, _) in T.ROWS.items():
        for comparand in T.COMPARANDS:
            for w in T.COUNTS:
                ci, old = ratios.get((instance, w, comparand)), m45.get((instance, w, comparand))
                if ci:
                    print(f"| {title} | {comparand} | {w} | {T.show(ci)} | {T.standing(ci)} | "
                          f"{f'{old[0]:.3f}' if old else '–'} | {f'{ci[0] / old[0]:.2f}' if old else '–'} |")
    print()


def means_table(ratios, m45, second):
    print('## 3. Geometric means, beside M45\n')
    print('Over the cells that hold a ratio in both panels: Zeebra ÷ comparand, M48 on Z0 and M45 on its final '
          "tree, the same comparand binaries. *Change* is M48's over M45's; below 1 Zeebra stands better. "
          "The 32-worker line is session 1's; session 2's mean over the same cells is beside it. *Workstation* "
          "is M43's eight rows, M45's §2.1 set; *all* adds the AIR chain.\n")
    print('| Rows | Comparand | Workers | Cells | M48 | M45 | Change | M48 session 2 | Wins | Level | Losses |')
    print('|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
    for label, rows in (('workstation', WORKSTATION), ('all', list(T.ROWS))):
        for comparand in T.COMPARANDS:
            for w in T.COUNTS:
                keys = [(r, w, comparand) for r in rows if (r, w, comparand) in ratios and (r, w, comparand) in m45]
                if not keys:
                    continue
                new, old = T.geomean([ratios[k][0] for k in keys]), T.geomean([m45[k][0] for k in keys])
                kinds = collections.Counter(T.standing(ratios[k]).rstrip('¹') for k in keys)
                s2 = [second[k[0], comparand][0][0] for k in keys if (k[0], comparand) in second] if w == 32 else []
                s2_text = f'{T.geomean(s2):.3f} ({len(s2)})' if s2 else '–'
                print(f"| {label} | {comparand} | {w} | {len(keys)} | {new:.3f} | {old:.3f} | {new / old:.2f} | "
                      f"{s2_text} | {kinds['win']} | {kinds['level']} | {kinds['loss']} |")
    print('\n### 3.1 Over every cell each panel holds\n')
    print("M45 §2.1's form: each panel's mean over all of its own cells with a ratio on the workstation rows, "
          'so the two columns can be over different cells (M45 also ran the conditional one-worker jobs on MQ-14 '
          "and Poseidon2, which this panel's plan does not repeat).\n")
    print('| Comparand | Workers | Cells, M48 | Geometric mean, M48 | Cells, M45 | Geometric mean, M45 |')
    print('|---|--:|--:|--:|--:|--:|')
    for comparand in T.COMPARANDS:
        for w in T.COUNTS:
            new = [ratios[r, w, comparand][0] for r in WORKSTATION if (r, w, comparand) in ratios]
            old = [m45[r, w, comparand][0] for r in WORKSTATION if (r, w, comparand) in m45]
            if new or old:
                print(f"| {comparand} | {w} | {len(new)} | {f'{T.geomean(new):.3f}' if new else '–'} | {len(old)} | "
                      f"{f'{T.geomean(old):.3f}' if old else '–'} |")
    print()


def sessions_table(found):
    print('## 4. Every 32-worker cell in two sessions\n')
    print('*Against fastest / slowest* divides each session\'s Zeebra median by the comparand\'s fastest and '
          'slowest session medians (rule 3). Seconds are medians of the samples, session 1 / session 2.\n')
    print('| Row | Comparand | Session 1 | Session 2 | Zeebra (s), 1 / 2 | Comparand (s), 1 / 2 | '
          'Against fastest / slowest | Standing |\n|---|---|--:|--:|--:|--:|--:|---|')
    tally = collections.defaultdict(collections.Counter)
    for instance, (title, _) in T.ROWS.items():
        for comparand in T.COMPARANDS:
            if (instance, comparand) not in found:
                continue
            x, y, span, side = found[instance, comparand]
            tally[comparand][side] += 1
            if span is None:
                print(f'| {title} | {comparand} | {T.show(x[0]) if x else "–"} | {T.show(y[0]) if y else "–"} '
                      f'| | | | **{side}** |')
                continue
            mark = f'**{side}**' if side == 'unstable' else side
            print(f'| {title} | {comparand} | {T.show(x[0])} | {T.show(y[0])} | {x[1]:.3f} / {y[1]:.3f} | '
                  f'{x[2]:.3f} / {y[2]:.3f} | {span[0]:.3f} / {span[1]:.3f} | {mark} |')
    print('\n| Comparand | Ahead | Behind | Unstable | One session |\n|---|--:|--:|--:|--:|')
    for comparand in T.COMPARANDS:
        t = tally[comparand]
        print(f"| {comparand} | {t['ahead']} | {t['behind']} | {t['unstable']} | {t['one session']} |")
    print()


def not_samples(records):
    print('## 6. Attempts that are not samples\n')
    odd = [r for r in records if not T.sample(r)]
    if not odd:
        print('None.')
    for r in odd:
        print(f"- `{r['attempt']}` {r['arm']} on `{r['instance']}` at {r['workers']}: {r['outcome']}"
              + (f" ({r.get('limit')})" if r.get('limit') else '')
              + (f"; flagged: {', '.join(r['reasons'])}" if r['flagged'] else ''))
    print()


def tables():
    first, second = load('records-s1.jsonl.gz'), load('records-s2.jsonl.gz')
    m45_records = [r for r in T.load(HERE.parent / '2279-panel' / 'records.jsonl.gz')
                   if r['engine'] not in (T.ZP, T.GL)]
    cells = T.cells_of(first)
    ratios, m45 = T.ratios_of(cells), T.ratios_of(T.cells_of(m45_records))
    m45 = {k: (v[0], 'paired') for k, v in m45.items()}
    print('# M48 A, the standing panel on Z0: tables (#2625)\n')
    print('Generated by `tables.py tables` from `records-s1.jsonl.gz` and `records-s2.jsonl.gz`; the note is '
          '[`docs/research/m48-a-panel.md`](../../docs/research/m48-a-panel.md). Zeebra is Z0, `v0.12.0` '
          '(`8c8b6836`), with no flag.\n')
    for r in first + second:
        r['label'] = r['label'].replace('m48-a-panel-', 'm45-l-panel-')  # #2279's ledger strips that prefix
    T.jobs_table(first + second)
    T.cells_table(cells)
    row_table(cells, ratios, m45)
    means_table(ratios, m45, at32(second))
    sessions_table(standings(first, second))
    T.digests_table(cells)
    not_samples(first + second)


def main():
    if sys.argv[1:] == ['tables']:
        tables()
        return 0
    return T.main()


if __name__ == '__main__':
    sys.exit(main())
