#!/usr/bin/env python3
"""#1274: summarize ab.jsonl(.gz) into a Markdown table of products, prefix runs and medians.

Products are against both the #1264 build (`base`) and the pre-#1264 count, attempts x (2D - 1).
`scalar` is the Wiedemann stages (sequence + reconstruction + certificate), which carry the
prefix recurrences' cost on the shape rows.
"""
import gzip
import json
import statistics
import sys
from collections import defaultdict


def load(path):
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt") as f:
        return [json.loads(line) for line in f]


def median_ms(reports, *keys):
    return statistics.median(sum(r.get(k) or 0 for k in keys) for r in reports) / 1e6


def main():
    records = load(sys.argv[1])
    cells = defaultdict(list)
    order = []
    for r in records:
        key = (r["row"], r["arm"])
        if key not in order:
            order.append(key)
        cells[key + (r["build"],)].append(r)
    print("| row | arm | D | products base → new | vs pre-#1264 | prefix runs | "
          "scalar ms base | new | conversion ms base | new | ratio | digests equal |")
    print("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|")
    scalar = ("sequence_ns", "reconstruction_ns", "certificate_ns")
    for row, arm in order:
        base = [r["report"] for r in cells[(row, arm, "base")] if r.get("report")]
        new = [r["report"] for r in cells[(row, arm, "new")] if r.get("report")]
        if not base or not new:
            print(f"| {row} | {arm} | missing |")
            continue
        d = base[0]["dimension"]
        pb, pn = base[0]["wiedemann_products"], new[0]["wiedemann_products"]
        # Before #1264 a derogatory row spent three full attempts; a shape row spent one.
        derogatory = base[0].get("fallback") == "NonCyclicProjection"
        pre = (3 if derogatory else base[0]["attempts"]) * (2 * d - 1)
        runs = new[0].get("wiedemann_prefix_recurrences", 0)
        sb, sn = median_ms(base, *scalar), median_ms(new, *scalar)
        tb, tn = median_ms(base, "conversion_ns"), median_ms(new, "conversion_ns")
        digests = {r["basis_m33"] for r in base} | {r["basis_m33"] for r in new}
        print(f"| `{row}` | {arm} | {d:,} | {pb:,} → {pn:,} | "
              f"{pn / pre if pre else float('nan'):.2f} | {runs} | {sb:.1f} | {sn:.1f} | "
              f"{tb:.1f} | {tn:.1f} | {tn / tb:.2f} | "
              f"{'yes' if len(digests) == 1 else 'NO'} |")


if __name__ == "__main__":
    main()
