#!/usr/bin/env python3
"""#1184 item 2: the row-sketch tables from `runs.jsonl.gz`, as `tables.md` holds them.

    summarize.py [runs.jsonl.gz] > tables.md

Every share is of the row's elimination products (`statistics.coefficient_products`). The cost of
`s` sketches is their update products plus `s` times the entries of the rows tested; the net is the
products of the rows ruled zero less the cost of the cheaper schedule.
"""
import gzip
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FAMILIES = [('eco', 'Eco'), ('katsura', 'Katsura'), ('gen-chandrasekhar-h', 'Chandrasekhar-H'),
            ('mq-full', 'Dense MQ'), ('noon', 'Noon')]
# Sketches a 2^-31 test needs at each field: the least s with (p - 1)^s >= 2^31.
S = {'m31': 2, 'w59': 1}
RULE = 0.15
# §5's gate: products an entry the batch before must have spent.
GATE = 2
REFERENCE = HERE.parent / '1296-run-test-census' / 'runs.jsonl.gz'


def load(path):
    with gzip.open(path, 'rt') as f:
        return [json.loads(line) for line in f]


def family(rid):
    for prefix, name in FAMILIES:
        if rid.startswith(prefix):
            return name
    raise ValueError(rid)


def pct(a, b):
    return f'{100 * a / b:.1f}%' if b else '–'


def mega(v):
    return f'{v / 1e6:,.1f}'


def eager(t, s):
    return sum(t['refresh_products'][k] + t['propagate_products'][k] for k in range(s)) + s * t['row_entries']


def lazy(t, s):
    return s * (t['lazy_products'] + t['row_entries'])


def net(t, s):
    return t['saved_products'][s - 1] - min(eager(t, s), lazy(t, s))


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else HERE / 'runs.jsonl.gz'
    runs = load(path)
    reference = {}
    for r in load(REFERENCE):
        rid = r['id'].replace('@p31', '@m31').replace('@p64', '@w59')
        reference[rid] = (r['statistics']['coefficient_products'],
                          r['statistics']['run_test']['total']['zero_products'])
    commits = sorted({r['commit'] for r in runs})
    out = [f'# #1184 item 2, row-sketch count: {len(runs)} rows', '',
           f'Commit: {", ".join(c[:8] for c in commits)}. Counts only; one worker, serial cascade, no lanes.',
           'Products are coefficient products in Mega (10^6); shares are of the row\'s elimination products.',
           '']

    out += ['## 1. The split, against the engine and #1296', '',
            '| Row | Rows reduced | Zero rows | Elimination products | On zero rows | On singular rows '
            '| On elements | #1296 (elimination / zero) |',
            '|---|---:|---:|---:|---:|---:|---:|---|']
    for r in runs:
        st, t = r['statistics'], r['statistics']['row_sketch']['total']
        c = st['coefficient_products']
        assert t['zero_products'] + t['singular_products'] + t['element_products'] == c, r['id']
        assert t['zero_products'] == st['products_on_zero_rows'], r['id']
        assert t['zero_rows'] == st['zero_rows'], r['id']
        ref = reference.get(r['id'])
        agrees = '–' if ref is None else (
            'same' if ref == (c, t['zero_products']) else f'{mega(ref[0])} / {mega(ref[1])}')
        out.append(
            f"| {r['id']} | {t['rows']:,} | {t['zero_rows']:,} | {mega(c)} "
            f"| {mega(t['zero_products'])} ({pct(t['zero_products'], c)}) "
            f"| {pct(t['singular_products'], c)} | {pct(t['element_products'], c)} | {agrees} |")

    out += ['', '## 2. What the test rules', '',
            '| Row | Ruled, s = 1 / s = 2 | Products saved | False zeros | Missed zeros '
            '| Zero products no element reduced |',
            '|---|---:|---:|---:|---:|---:|']
    for r in runs:
        st, t = r['statistics'], r['statistics']['row_sketch']['total']
        c = st['coefficient_products']
        out.append(
            f"| {r['id']} | {t['ruled'][0]:,} / {t['ruled'][1]:,} "
            f"| {pct(t['saved_products'][0], c)} / {pct(t['saved_products'][1], c)} "
            f"| {t['false_zeros'][0]} / {t['false_zeros'][1]} | {t['missed_zeros'][0]} / {t['missed_zeros'][1]} "
            f"| {pct(t['zero_reducer_only_products'], t['zero_products'])} of zero |")

    out += ['', '## 3. What the sketch costs, one vector (share of elimination products)', '',
            '| Row | Pivots: admitted + elements (replaced) | Pivot entries | Tests | Eager: recompute '
            '| Eager: push | Eager total | Lazy: recompute | Lazy total | Lazy marks |',
            '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for r in runs:
        st, t = r['statistics'], r['statistics']['row_sketch']['total']
        c = st['coefficient_products']
        out.append(
            f"| {r['id']} | {t['admitted']:,} + {t['element_pivots']:,} ({t['replaced']:,}) "
            f"| {pct(t['admitted_entries'] + t['element_entries'], c)} | {pct(t['row_entries'], c)} "
            f"| {pct(t['refresh_products'][0], c)} | {pct(t['propagate_products'][0], c)} "
            f"| {pct(eager(t, 1), c)} | {pct(t['lazy_products'], c)} | {pct(lazy(t, 1), c)} "
            f"| {pct(t['lazy_marks'], c)} |")

    out += ['', '## 4. Net, and the rule', '',
            f'The rule reads the column at the field\'s own `s` (2 at `m31`, 1 at `w59`): at least '
            f'{RULE:.0%} on every row of two families.', '',
            '| Row | Family | s | Saved | Eager cost | Lazy cost | Net (cheaper) | Wall bound 1/(1 − net) '
            '| Net at the other s | Meets 15% |',
            '|---|---|---:|---:|---:|---:|---:|---:|---:|---|']
    met = {}
    for r in runs:
        st, t = r['statistics'], r['statistics']['row_sketch']['total']
        c, s = st['coefficient_products'], S[r['field']]
        share = net(t, s) / c
        other = net(t, 3 - s) / c
        ok = share >= RULE and t['false_zeros'] == [0, 0] and t['missed_zeros'] == [0, 0]
        met.setdefault((family(r['id']), r['field']), []).append(ok)
        bound = f'{1 / (1 - share):.2f}×' if 0 < share < 1 else '–'
        out.append(
            f"| {r['id']} | {family(r['id'])} | {s} | {pct(t['saved_products'][s - 1], c)} "
            f"| {pct(eager(t, s), c)} | {pct(lazy(t, s), c)} | {100 * share:+.1f}% | {bound} "
            f"| {100 * other:+.1f}% (s = {3 - s}) | {'yes' if ok else 'no'} |")
    out += ['']
    for field in S:
        families = [name for (name, f), oks in met.items() if f == field and all(oks)]
        out.append(f'- `{field}`: {len(families)} of {len({n for n, f in met if f == field})} families '
                   f'meet the rule on every row ({", ".join(families) or "none"}).')
    go = any(sum(1 for (n, f), oks in met.items() if f == field and all(oks)) >= 2 for field in S)
    out += ['', f'**Rule: {"met" if go else "not met"}.**']

    out += ['', '## 5. A gate by batch', '',
            f'Eager schedule at the field\'s `s`. "Gated" sketches a batch when the batch before it spent '
            f'at least {GATE} products an entry (its pivots\' and rows\' entries), and never the first; '
            '"oracle" sketches exactly the batches where the sketch nets a saving.', '',
            '| Row | Batches | Net, every batch | Batches sketched, gated | Net, gated | Batches, oracle '
            '| Net, oracle |',
            '|---|---:|---:|---:|---:|---:|---:|']
    for r in runs:
        st, batches = r['statistics'], r['statistics']['row_sketch']['batches']
        c, s = st['coefficient_products'], S[r['field']]
        nets = [b['saved_products'][s - 1] - eager(b, s) for b in batches]
        spent = [b['zero_products'] + b['singular_products'] + b['element_products'] for b in batches]
        entries = [b['admitted_entries'] + b['element_entries'] + b['row_entries'] for b in batches]
        on = [i > 0 and spent[i - 1] >= GATE * entries[i - 1] for i in range(len(batches))]
        out.append(
            f"| {r['id']} | {len(batches)} | {100 * sum(nets) / c:+.1f}% | {sum(on)} "
            f"| {100 * sum(n for n, g in zip(nets, on) if g) / c:+.1f}% | {sum(n > 0 for n in nets)} "
            f"| {100 * sum(n for n in nets if n > 0) / c:+.1f}% |")
    print('\n'.join(out))


if __name__ == '__main__':
    main()
