#!/usr/bin/env python3
"""Tables for docs/research/2149-elimination-reuse.md from the run records in this directory.

Usage: python3 -B research/2149-elimination-reuse/summarize.py [DIR]

Each `<row>.jsonl.gz` holds one line per batch and, if the run finished, a last line with its
totals, as `examples/elimination_reuse_replay.rs` prints them. A run stopped by its timeout has no
totals line; its batches are summed here and the row is marked partial (the store's run-level
fields are then missing). `plain-<row>.json` is the same engine's call with no observer.
"""
import gzip
import json
import pathlib
import sys

ROWS = [
    ("p2-rp0", "Poseidon2 R_P = 0", "f4"),
    ("p2-rp1", "Poseidon2 R_P = 1", "f4"),
    ("p2-rp2", "Poseidon2 R_P = 2", "f4"),
    ("p2-rp3-b24", "Poseidon2 R_P = 3, batches 1-24", "f4"),
    ("mq10", "dense MQ-10 (f4)", "f4"),
    ("mq12", "dense MQ-12 (f4)", "f4"),
    ("mq14", "dense MQ-14 (f4)", "f4"),
    ("mq16", "dense MQ-16 (f4)", "f4"),
    ("mq18", "dense MQ-18 (f4)", "f4"),
    ("full9", "mq-full-9 (f4)", "f4"),
    ("full10", "mq-full-10 (f4)", "f4"),
    ("full11", "mq-full-11 (f4)", "f4"),
    ("full12", "mq-full-12 (f4)", "f4"),
    ("sigmq12", "dense MQ-12 (sig, 2^31-1)", "sig"),
    ("sigmq14", "dense MQ-14 (sig, 2^31-1)", "sig"),
    ("sigmq16", "dense MQ-16 (sig, 2^31-1)", "sig"),
    ("sigfull9", "mq-full-9 (sig, 2^31-1)", "sig"),
    ("sigfull10", "mq-full-10 (sig, 2^31-1)", "sig"),
    ("sigfull11", "mq-full-11 (sig, 2^31-1)", "sig"),
    ("sigfull12", "mq-full-12 (sig, 2^31-1)", "sig"),
    ("bl5x5", "bilinear 5x5 (sig)", "sig"),
    ("bl7x7", "bilinear 7x7 (sig)", "sig"),
    ("bl4x12", "bilinear 4x12 (sig)", "sig"),
]


def merge(total, batch):
    """Add `batch`'s numeric fields into `total`, recursively, lists element by element."""
    for key, value in batch.items():
        if isinstance(value, dict):
            merge(total.setdefault(key, {}), value)
        elif isinstance(value, list):
            mine = total.setdefault(key, [{} for _ in value])
            for a, b in zip(mine, value):
                if key == "interreduced":
                    a["min_uses"] = b["min_uses"]
                    merge(a, {k: v for k, v in b.items() if k != "min_uses"})
                else:
                    merge(a, b)
        elif key == "max_columns":
            total[key] = max(total.get(key, 0), value)
        else:
            total[key] = total.get(key, 0) + value


def load(directory, name):
    path = directory / f"{name}.jsonl.gz"
    if not path.exists():
        return None
    with gzip.open(path, "rt") as f:
        lines = [json.loads(line) for line in f if line.strip()]
    if lines and "totals" in lines[-1]:
        return lines[-1]["totals"], False
    total = {}
    for line in lines:
        merge(total, line["analysis"])
    return (total, True) if lines else None


def plain(directory, name):
    path = directory / f"plain-{name}.json"
    if not path.exists():
        return None
    line = json.loads(path.read_text().strip().splitlines()[-1])
    return line["wall_ms"] / 1e3, line["stages"]["elimination_ms"] / 1e3


def pct(part, whole):
    return f"{100 * part / whole:.1f}%" if whole else "n/a"


def ratio(part, whole):
    return f"{part / whole:.2f}x" if whole else "n/a"


def mega(n):
    return f"{n / 1e6:,.1f}M"


def path_products(t, engine):
    """The B winner's elimination products: sweep, echelon and tails (f4); phase A (sig)."""
    if engine == "f4":
        return t["sweep_products"] + t["echelon_products"] + t["sweep_backward_products"]
    return t["kernel_products"]


def best_interreduced(t):
    base = t["sweep_products"]
    return max(t["interreduced"], key=lambda a: base - a["sweep_products"] - a["upkeep_products"])


def main():
    directory = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else pathlib.Path(__file__).parent)
    runs = []
    for name, label, engine in ROWS:
        loaded = load(directory, name)
        if loaded:
            t, partial = loaded
            runs.append((name, label + (" [partial]" if partial else ""), engine, t))
    conventional = [r for r in runs if r[2] == "f4"]
    signature = [r for r in runs if r[2] == "sig"]

    print("## Conventional: forward order, sweep and the two association orders of D − C A⁻¹ B\n")
    print("| Row | Batches | Forward+backward | Sweep+echelon+tails | Sweep / forward | "
          "(C A⁻¹) B: solve share | nnz X / nnz C | nnz S / nnz D | Dense tiles / sparse X·B | "
          "C (A⁻¹ B): net vs sweep | Singular panels |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for _, label, _, t in conventional:
        b = t["blocked"]
        fwd = t["forward_products"] + t["forward_backward_products"]
        swp = path_products(t, "f4")
        right = t["interreduced"][0]
        net = t["sweep_products"] - right["sweep_products"] - right["upkeep_products"]
        print(f"| {label} | {t['batches']} | {mega(fwd)} | {mega(swp)} | {ratio(swp, fwd)} | "
              f"{pct(b['solve_products'], t['sweep_products'])} | "
              f"{ratio(b['x_nonzeros'], b['c_nonzeros'])} | {ratio(b['s_nonzeros'], b['d_nonzeros'])} | "
              f"{ratio(b['dense_tile_products'], b['product_products'])} | {pct(net, t['sweep_products'])} | "
              f"{b['singular_panels']} of {b['panels']} |")

    print("\n## Conventional: one-thread clocks (development figures)\n")
    print("| Row | Sweep s | Solve s | X·B s | (C A⁻¹) B / sweep | Run total of X, MB |")
    print("|---|---:|---:|---:|---:|---:|")
    for _, label, _, t in conventional:
        b = t["blocked"]
        s, a, p = t["sweep_us"] / 1e6, b["solve_us"] / 1e6, b["product_us"] / 1e6
        print(f"| {label} | {s:.2f} | {a:.2f} | {p:.2f} | {ratio(a + p, s)} | {b['x_bytes'] / 1e6:.1f} |")

    print("\n## Selective interreduction inside the batch (products against the sweep)\n")
    print("| Row | Sweep | Secondary share | k | Rows reduced | Sweep after | Upkeep | Net saving | "
          "Reducer nnz after | Sweep + upkeep s / sweep s |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for _, label, _, t in runs:
        base = t["sweep_products"]
        for i, arm in enumerate(t["interreduced"]):
            head = (f"| {label} | {mega(base)} | {pct(t['sweep_secondary_products'], base)} "
                    if i == 0 else "| | | ")
            net = base - arm["sweep_products"] - arm["upkeep_products"]
            clock = "n/a"
            if "sweep_us" in arm and t["sweep_us"]:
                clock = ratio(arm["sweep_us"] + arm["upkeep_us"], t["sweep_us"])
            print(f"{head}| {arm['min_uses']} | {arm['reduced_rows']:,} | {mega(arm['sweep_products'])} | "
                  f"{mega(arm['upkeep_products'])} | {pct(net, base)} | "
                  f"{ratio(arm['reducer_nonzeros_after'], t['reducer_nonzeros'])} | {clock} |")

    print("\n## Reuse across batches\n")
    print("| Row | Used | Hits | Exact | Reworked | Outside | Divergent | Bound saving | "
          "Served net | Store upkeep | Upkeep of served | Store peak MB |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for _, label, _, t in runs:
        u = t["reuse"]
        base = t["sweep_products"]
        bound = base - u["bound_sweep_products"]
        upkeep = u.get("upkeep_products", u["stored_upkeep_products"])
        served = base - u["served_sweep_products"] - u["rework_products"] - upkeep
        peak = f"{u['store_peak_bytes'] / 1e6:.1f}" if "store_peak_bytes" in u else "n/a"
        of_served = mega(u["upkeep_of_served_products"]) if "upkeep_of_served_products" in u else "n/a"
        print(f"| {label} | {u['used']:,} | {u['hits']:,} ({pct(u['hits'], u['used'])}) | {u['exact']:,} | "
              f"{u['reworked']:,} | {u['outside']:,} | {u['divergent']:,} | {pct(bound, base)} | "
              f"{pct(served, base)} | {mega(upkeep)} | {of_served} | {peak} |")

    print("\n## Signature restrictions (claim kernels, phase A replayed)\n")
    print("| Row | Kernels | Targets | Kernel products | Phase A products | Blocked incidences | "
          "Targets left with a blocked column |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    for _, label, _, t in signature:
        print(f"| {label} | {t['batches']} | {t['lower']:,} | {mega(t['kernel_products'])} | "
              f"{mega(t['sweep_products'])} | {t['blocked_incidences']:,} | {t['rows_with_blocked']:,} |")

    print("\n## Projection: the best arm of each mechanism against the B winner's elimination\n")
    print("Net products saved over the B winner's elimination products (f4: sweep, echelon and tails; "
          "sig: the claim kernel's), times the plain call's elimination share.\n")
    print("| Row | Plain call s | Elimination share | Best interreduction k | Its net / elimination | "
          "Store served net / elimination | Projected call saving, best |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    for name, label, engine, t in runs:
        base = t["sweep_products"]
        whole = path_products(t, engine)
        arm = best_interreduced(t)
        inter = base - arm["sweep_products"] - arm["upkeep_products"]
        u = t["reuse"]
        upkeep = u.get("upkeep_products", u["stored_upkeep_products"])
        served = base - u["served_sweep_products"] - u["rework_products"] - upkeep
        clocks = plain(directory, name.replace("-b24", ""))
        share = clocks[1] / clocks[0] if clocks else None
        best = max(inter, served, 0) / whole if whole else 0
        print(f"| {label} | {f'{clocks[0]:.1f}' if clocks else 'n/a'} | "
              f"{f'{100 * share:.0f}%' if share else 'n/a'} | {arm['min_uses']} | {pct(inter, whole)} | "
              f"{pct(served, whole)} | {f'{100 * best * share:.1f}%' if share else 'n/a'} |")


if __name__ == "__main__":
    main()
