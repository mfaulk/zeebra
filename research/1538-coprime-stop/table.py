#!/usr/bin/env python3
"""#1538: the note's table from `measure.py`'s records (`.jsonl` or `.jsonl.gz`)."""
import gzip, json, statistics, sys
from collections import defaultdict

runs = defaultdict(lambda: {False: [], True: []})
order = []
opener = gzip.open if sys.argv[1].endswith(".gz") else open
for line in opener(sys.argv[1], "rt"):
    r = json.loads(line)
    key = (r["row"], r["field_label"])
    if key not in runs:
        order.append(key)
    runs[key][r["on"]].append(r)

print("| Row | Field | Batches off/on | Products off | Products on | Check | Saved | Digest equal | Fired | Call off ms | Call on ms | Ratio |")
print("|---|---|--:|--:|--:|--:|--:|---|---|--:|--:|--:|")
for key in order:
    off, on = runs[key][False], runs[key][True]
    so, sn = off[0]["statistics"], on[0]["statistics"]
    for group in (off, on):
        assert len({json.dumps(g["statistics"]["coefficient_products"]) for g in group}) == 1
    equal = all(r["basis_m33"] == off[0]["basis_m33"] for r in off + on) and off[0]["basis_m33"]
    po, pn, check = so["coefficient_products"], sn["coefficient_products"], sn["coprime_stop_products"]
    saved = 1 - (pn + check) / po
    mo = statistics.median(r["call_ns"] for r in off) / 1e6
    mn = statistics.median(r["call_ns"] for r in on) / 1e6
    print(f"| {key[0]} | {key[1]} | {so['batches']}/{sn['batches']} | {po:,} | {pn:,} | {check:,} "
          f"| {100 * saved:.1f}% | {'yes' if equal else 'NO'} | {'yes' if sn['coprime_stop'] else 'no'} "
          f"({sn['coprime_stop_checks']}) | {mo:.1f} | {mn:.1f} | {mo / mn:.2f}x |")
