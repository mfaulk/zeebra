#!/usr/bin/env python3
"""Tables from #2147's `pivot-groups` and `pivot-groups-claim` lines.

usage: table.py batches FILE...   one row per batch the serial pass reduced
       table.py claims FILE...    one row per batch the cascade took (#2137's counters)
       table.py summary FILE...   one row per file: the pass, summed over its batches
"""
import json
import sys

BUCKETS = ["1", "2-7", "8-31", "32-255", "256+"]


def lines(path, tag):
    with open(path) as f:
        for line in f:
            if line.startswith(tag + " {"):
                yield json.loads(line[len(tag) + 1:])


def pct(a, b):
    return f"{100 * a / b:.1f}%" if b else "-"


def ratio(a, b):
    return f"{a / b:.2f}" if b else "-"


def cascade(rec, w):
    for workers, makespan, _ in rec["cascade"]:
        if workers == w:
            return makespan
    return None


def batches(paths):
    print("| File | Batch | Deg | Rows (promoted) | Products | Prefix | Serial/oracle | "
          "Serial/cascade ∞, 8, 32 | Depth | Groups ≥8 rows | Dominant class, share | "
          "Its groups ≥8 | Its serial/span | Loop s |")
    print("|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|--:|--:|--:|")
    for path in paths:
        for r in lines(path, "pivot-groups"):
            s = r["serial"]
            big = sum(r["groups"][2:])
            dbig = sum(r["dominant_groups"][2:])
            speed = ", ".join(
                ratio(s, m) for m in (r["cascade_inf"], cascade(r, 8), cascade(r, 32)))
            print(f"| {path.split('/')[-1]} | {r['batch']} | {r['degree']} | "
                  f"{r['rows']} ({r['promoted']}) | {s:,} | {pct(r['prefix'], s)} | "
                  f"{ratio(s, r['oracle'])} | {speed} | {r['depth']} | {pct(big, s)} | "
                  f"({r['dominant'][0]}, {r['dominant'][1]}) {pct(r['dominant_products'], s)} | "
                  f"{pct(dbig, r['dominant_products'])} | "
                  f"{ratio(r['dominant_products'], r['dominant_oracle'])} | "
                  f"{r['loop_ns'] / 1e9:.3f} |")


def claims(paths):
    print("| File | Batch | Deg | Targets | Workers | Band | Lane | Phase A s | Cascade s | "
          "Products | Kept | Fallback |")
    print("|---|--:|--:|--:|--:|---|---|--:|--:|--:|---|---|")
    for path in paths:
        for r in lines(path, "pivot-groups-claim"):
            print(f"| {path.split('/')[-1]} | {r['batch']} | {r['degree']} | {r['targets']} | "
                  f"{r['workers']} | {r['band']} | {r['lane']} | {r['phase_a_ns'] / 1e9:.3f} | "
                  f"{r['cascade_ns'] / 1e9:.3f} | {r['products']:,} | {r['kept']} | "
                  f"{r['fallback']} |")


def summary(paths):
    print("| File | Batches redone | Pass products | Largest batch: deg, share | Prefix | "
          "Serial/oracle | Serial/cascade at ∞, 8, 32 | Dominant share | "
          "Dominant products in groups of " + ", ".join(BUCKETS) + " |")
    print("|---|--:|--:|---|--:|--:|--:|--:|---|")
    for path in paths:
        recs = list(lines(path, "pivot-groups"))
        if not recs:
            continue
        s = sum(r["serial"] for r in recs)
        big = max(recs, key=lambda r: r["serial"])
        # Batches run one after another, so spans add.
        oracle = sum(r["oracle"] for r in recs)
        inf = sum(r["cascade_inf"] for r in recs)
        w8 = sum(cascade(r, 8) for r in recs)
        w32 = sum(cascade(r, 32) for r in recs)
        dom = sum(r["dominant_products"] for r in recs)
        dg = [sum(r["dominant_groups"][i] for r in recs) for i in range(5)]
        print(f"| {path.split('/')[-1]} | {len(recs)} | {s:,} | {big['degree']}, "
              f"{pct(big['serial'], s)} | {pct(sum(r['prefix'] for r in recs), s)} | "
              f"{ratio(s, oracle)} | {ratio(s, inf)}, {ratio(s, w8)}, {ratio(s, w32)} | "
              f"{pct(dom, s)} | {', '.join(pct(x, dom) for x in dg)} |")


if __name__ == "__main__":
    if len(sys.argv) < 3 or sys.argv[1] not in ("batches", "claims", "summary"):
        sys.exit(__doc__)
    {"batches": batches, "claims": claims, "summary": summary}[sys.argv[1]](sys.argv[2:])
