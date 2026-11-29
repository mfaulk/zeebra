#!/usr/bin/env python3
"""Tables for docs/research/adaptive-conversion-features.md from the #1017 laptop records.

    summarize.py mac-probe.jsonl.gz counts.jsonl.gz > tables.md

Operation counts are machine-independent; every millisecond figure is a macOS development reading.
"""
import gzip
import json
import statistics
import sys
from collections import defaultdict


def load(path):
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt") as f:
        return [json.loads(line) for line in f if line.strip()]


def ms(ns):
    return ns / 1e6


def main():
    timed, counted = load(sys.argv[1]), load(sys.argv[2])
    rows, probe, counts = [], {}, {}
    runs = defaultdict(list)
    for r in timed:
        rep = r.get("report")
        if rep is None:
            continue
        if r["row"] not in rows:
            rows.append(r["row"])
        if r["arm"] == "probe":
            probe[r["row"]] = rep
        else:
            runs[(r["row"], r["arm"])].append(rep)
    for r in counted:
        counts[(r["row"], r["arm"])] = r["report"]

    def med(row, arm, key="conversion_ns"):
        reps = [x for x in runs[(row, arm)] if x["status"] == "complete"]
        if not reps:
            return None
        return statistics.median(x[key] for x in reps)

    def status(row, arm):
        reps = runs[(row, arm)]
        return reps[0]["status"] if reps else "absent"

    print("## Features (probe arm; deterministic)\n")
    print("| Row | N | D | stable | c = cells + unit cols | c / D | Krylov degree m | closed | "
          "feature ms |")
    print("|---|---:|---:|---|---:|---:|---:|---|---:|")
    for row in rows:
        p = probe[row]
        d = p["dimension"]
        c = p["last_stored_cells"] + p["last_standard_columns"]
        print(f"| `{row}` | {p['variables']} | {d:,} | {p['stable']} | {c:,} | {c / d:.2f} | "
              f"{p['krylov_degree']:,} | {p['krylov_closed']} | {ms(p['krylov_ns']):.1f} |")

    print("\n## Conversion medians and regret (macOS, n = 3, ms)\n")
    print("| Row | adaptive route (fallback) | adaptive | wiedemann | classical | shape | "
          "conversion regret | task regret | shape ÷ best of W/C |")
    print("|---|---|---:|---:|---:|---:|---:|---:|---:|")
    for row in rows:
        a = runs[(row, "adaptive")][0]
        route = a.get("route", "?")
        if a.get("fallback"):
            route += f" ({a['fallback']}, {a.get('attempts', 0)} att.)"
        cells = {arm: med(row, arm) for arm in ("adaptive", "wiedemann", "classical", "shape")}
        calls = {arm: med(row, arm, "call_ns") for arm in ("adaptive", "wiedemann", "classical")}
        text = {arm: (f"{ms(v):,.1f}" if v is not None else status(row, arm))
                for arm, v in cells.items()}
        best = min(cells["wiedemann"], cells["classical"])
        regret = cells["adaptive"] / best
        task = calls["adaptive"] / min(calls["wiedemann"], calls["classical"])
        shape = f"{cells['shape'] / best:.2f}" if cells["shape"] else "-"
        print(f"| `{row}` | {route} | {text['adaptive']} | {text['wiedemann']} | "
              f"{text['classical']} | {text['shape']} | {regret:.2f} | {task:.2f} | {shape} |")

    print("\n## Operation counts (machine-independent) and laptop rates\n")
    print("Wiedemann success: (2D - 1) c transposed products + D c certificate products. Classical "
          "walk: R row operations of length D. Rates are the laptop's stage time per counted "
          "operation.\n")
    print("| Row | D | c | W ops = 3Dc | R | C ops = R D | W / C ops | operators built (C arm) | "
          "C operator ms | W operator ms | W scalar ns/op | C walk ns/op |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for row in rows:
        p = probe[row]
        d = p["dimension"]
        c = p["last_stored_cells"] + p["last_standard_columns"]
        classical = counts.get((row, "classical"))
        if classical is None or classical["status"] != "complete":
            continue
        r_ops = classical["span_row_operations"]
        w_ops = 3 * d * c
        c_ops = r_ops * d
        scalar = None
        if med(row, "wiedemann") is not None and runs[(row, "wiedemann")][0]["route"] == "Wiedemann":
            scalar = (med(row, "wiedemann", "sequence_ns") +
                      med(row, "wiedemann", "certificate_ns")) / w_ops
        walk = med(row, "classical", "classical_walk_ns")
        walk_rate = walk / c_ops if walk and c_ops else None
        w_op_ms = med(row, "wiedemann", "operator_ns")
        print(f"| `{row}` | {d:,} | {c:,} | {w_ops:.3g} | {r_ops:,} | {c_ops:.3g} | "
              f"{w_ops / c_ops:.2f} | {classical['operators_built']} | "
              f"{ms(med(row, 'classical', 'operator_ns')):,.1f} | "
              f"{ms(w_op_ms):,.1f} | "
              f"{'-' if scalar is None else f'{scalar:.2f}'} | "
              f"{'-' if walk_rate is None else f'{walk_rate:.2f}'} |")

    print("\n## Failed projections: discarded work and the one-projection certificate\n")
    print("| Row | D | m | attempts | discarded ms (adaptive) | share of adaptive | "
          "products now = 3(2D - 1) | with certificate = 2D - 1 + m | ratio |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    for row in rows:
        p = probe[row]
        if not runs[(row, "adaptive")]:
            continue
        a = runs[(row, "adaptive")][0]
        if a.get("fallback") != "NonCyclicProjection":
            continue
        d, m = p["dimension"], p["krylov_degree"]
        discarded = statistics.median(
            x["sequence_ns"] + x["reconstruction_ns"] + x["certificate_ns"]
            for x in runs[(row, "adaptive")] if x["status"] == "complete")
        now, then = 3 * (2 * d - 1), 2 * d - 1 + m
        print(f"| `{row}` | {d:,} | {m:,} | {a['attempts']} | {ms(discarded):,.1f} | "
              f"{discarded / med(row, 'adaptive'):.0%} | {now:,} | {then:,} | {then / now:.2f} |")


if __name__ == "__main__":
    main()
