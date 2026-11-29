#!/usr/bin/env python3
"""#1264: summarize ab.jsonl(.gz) into a Markdown table of products, attempts and medians."""
import gzip
import json
import statistics
import sys
from collections import defaultdict


def load(path):
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt") as f:
        return [json.loads(line) for line in f]


def main():
    records = load(sys.argv[1])
    cells = defaultdict(list)
    order = []
    for r in records:
        key = (r["row"], r["arm"])
        if key not in order:
            order.append(key)
        cells[key + (r["build"],)].append(r)
    print("| row | arm | D | attempts base → new | products base → new | ratio | "
          "conversion ms base | new | median ratio | digests equal |")
    print("|---|---|---:|---|---:|---:|---:|---:|---:|---|")
    for row, arm in order:
        base = [r["report"] for r in cells[(row, arm, "base")] if r.get("report")]
        new = [r["report"] for r in cells[(row, arm, "new")] if r.get("report")]
        if not base or not new:
            print(f"| {row} | {arm} | missing |")
            continue
        d = base[0]["dimension"]
        ab, an = base[0]["attempts"], new[0]["attempts"]
        # Before #1264 there was no counter: each attempt applied 2D - 1 transpose products.
        pb = ab * (2 * d - 1)
        pn = new[0]["wiedemann_products"]
        tb = statistics.median(r["conversion_ns"] for r in base) / 1e6
        tn = statistics.median(r["conversion_ns"] for r in new) / 1e6
        digests = {r["digest"] for r in base} | {r["digest"] for r in new}
        print(f"| `{row}` | {arm} | {d:,} | {ab} → {an} | {pb:,} → {pn:,} | "
              f"{pn / pb if pb else float('nan'):.2f} | {tb:.1f} | {tn:.1f} | "
              f"{tn / tb:.2f} | {'yes' if len(digests) == 1 else 'NO'} |")


if __name__ == "__main__":
    main()
