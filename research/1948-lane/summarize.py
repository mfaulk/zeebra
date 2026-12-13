"""Compare timed calls and check the actual reuse decisions."""
import sys
from pathlib import Path
from statistics import median

from collect import ARMS, ROWS

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file


def admit(prev, b, arm, w):
    if arm == "field":
        return False
    if arm == "0":
        return True
    return prev is not None and prev["products"] * b["targets"] >= (
        int(arm) * w * prev["targets"] * prev["entries"])


def check(group, w):
    runs = {(r["arm"], r["rep"]): r for r in group}
    assert len(runs) == len(group) == 14
    assert set(runs) == {(a, i) for a in ARMS for i in range(3)} | {("0", -1), ("4", -1)}
    forced = runs["0", -1]["batches"]
    for (arm, rep), run in runs.items():
        prev = None
        for b, ref in zip(run["batches"], forced, strict=True):
            for k in ("degree", "targets", "rows", "columns", "entries", "products"):
                assert b[k] == ref[k], (run["name"], w, arm, k, b, ref)
            assert b["used"] == admit(prev, b, arm, w)
            assert 0 <= b["setup_ns"] <= b["ns"]
            if rep >= 0 or not b["used"]:
                assert not any(b[k] for k in ("pack", "unpack", "load", "drain", "lane_products"))
            prev = b
    return runs


def ratio(runs, arm, baseline):
    return median(runs[arm, i]["wall_ns"] / runs[baseline, i]["wall_ns"] for i in range(3))


def batches(runs, w):
    prev = None
    for i, b in enumerate(runs["0", -1]["batches"]):
        def clock(arm, key="ns"):
            return median(runs[arm, j]["batches"][i][key] for j in range(3))
        predicted = (None if prev is None else prev["products"] * b["targets"] /
                     (w * prev["targets"] * prev["entries"]))
        yield dict(b, index=i+1, predicted=predicted, default=runs["4", -1]["batches"][i]["used"],
                   packed=b["pack"] + b["load"], unpacked=b["unpack"] + b["drain"],
                   reuse=b["products"] / b["entries"] / w, field=clock("field"),
                   lane=clock("0"), setup=clock("0", "setup_ns"))
        prev = b


def header(names):
    print("\n| " + " | ".join(names) + " |")
    print("|---|" + "---|" * (len(names)-1))


def value(n):
    return "–" if n is None else f"{n:.3f}"


path = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "runs.jsonl.gz"
records = list(iter_jsonl(path))
assert len(records) == 28 * len(ROWS)
print("# Small-prime lane census\n")
print(f"Record SHA-256 `{sha256_file(path)}`")
print("\n## Whole calls\n")
print("Median paired wall ratios. Smaller is faster. The rule at four is the baseline.")
header(["Row", "Workers", "Rule 4 (s)", "Field / 4", "Forced / 4", "2 / 4", "4 / field"])
panel = {}
shipping = {}
for name in ROWS:
    row = [r for r in records if r["name"] == name]
    for key in ("input_hash", "basis_hash"):
        assert len({r[key] for r in row}) == 1, (name, key)
    for w in (1, 8):
        runs = check([r for r in row if r["workers"] == w], w)
        panel[name, w] = list(batches(runs, w))
        shipping[name, w] = runs["4", -1]["batches"]
        seconds = median(runs["4", i]["wall_ns"] for i in range(3)) / 1e9
        print(f'| {name} | {w} | {seconds:.4f} | {ratio(runs, "field", "4"):.3f} | '
              f'{ratio(runs, "0", "4"):.3f} | {ratio(runs, "2", "4"):.3f} | '
              f'{ratio(runs, "4", "field"):.3f} |')

print("\n## Observed break-even by family and shape\n")
print("Realized products per entry per worker. Highest loss and lowest win compare median "
      "elimination time with the lane forced versus field. Overlap gives no single separating "
      "threshold. All nonzero-product batches are included.")
header(["Row", "Workers", "Highest loss", "Lowest win", "Wins / compared", "Rule 4 batches",
        "Forced in", "Forced out", "Lane products", "Setup (ms)"])
for (name, w), group in panel.items():
    wins = [b["reuse"] for b in group if b["products"] and b["lane"] < b["field"]]
    losses = [b["reuse"] for b in group if b["products"] and b["lane"] >= b["field"]]
    def total(key):
        return sum(b[key] for b in group)
    print(f'| {name} | {w} | {value(max(losses, default=None))} | {value(min(wins, default=None))} | '
          f'{len(wins)} / {len(wins)+len(losses)} | {total("default")} / {len(group)} | '
          f'{total("packed"):,} | {total("unpacked"):,} | {total("lane_products"):,} | '
          f'{total("setup")/1e6:.3f} |')

print("\n## Traffic at the shipped threshold\n")
print("Credited counts all settled products including field batches. Coverage counts the "
      "fraction credited to admitted batches. Executed counts actual lane products including retries.")
header(["Row", "Workers", "Credited", "Coverage", "Executed", "Pivot in", "Pivot out",
        "Workspace in", "Workspace out"])
for (name, w), group in shipping.items():
    credited = sum(b["products"] for b in group)
    used = sum(b["products"] for b in group if b["used"])
    traffic = [sum(b[k] for b in group) for k in ("lane_products", "pack", "unpack", "load", "drain")]
    print(f"| {name} | {w} | {credited:,} | {used/credited:.2%} | "
          + " | ".join(f"{x:,}" for x in traffic) + " |")

print("\n## Batches\n")
print("Traffic counts are from the forced lane. In and out include pivot and workspace "
      "traffic. Reuse and predicted reuse are per worker. All clocks below are medians in milliseconds. Setup is part of lane time.")
for (name, w), group in panel.items():
    print(f"\n### {name}, {w} worker" + ("s" if w != 1 else ""))
    header(["Batch", "Degree", "Rows", "Columns", "Entries", "In", "Out", "Credited", "Lane products",
            "Reuse", "Predicted", "Rule 4", "Field", "Lane", "Setup"])
    for b in group:
        counts = " | ".join(f"{b[k]:,}" for k in ("index", "degree", "rows", "columns", "entries",
                                                  "packed", "unpacked", "products", "lane_products"))
        print(f'| {counts} | {b["reuse"]:.3f} | {value(b["predicted"])} | {b["default"]} | {b["field"]/1e6:.4f} | '
              f'{b["lane"]/1e6:.4f} | {b["setup"]/1e6:.4f} |')
