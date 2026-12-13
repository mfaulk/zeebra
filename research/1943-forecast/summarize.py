"""Replay one fixed rule. Times are lower bounds for an actual restart."""
import sys
from pathlib import Path

from collect import PANEL
from rule import forecasts

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file


def complete(row):
    return not row["status"].startswith("stop ")


def status(row):
    if complete(row):
        return "complete"
    return row["status"][5:].removeprefix("Budget(").split()[0].rstrip(")")


def table(columns):
    print("\n| " + " | ".join(columns) + " |")
    print("|" + "---|" * len(columns))


def show(*cells):
    print("| " + " | ".join(map(str, cells)) + " |")


def seconds(ns):
    return f"{ns / 1e9:.4f}"


def main(path):
    records = list(iter_jsonl(path))
    assert [(r["name"], r["arm"]) for r in records] == [
        (name, arm) for name, arms in PANEL.items() for arm in arms]
    print("# Forecast replay (#1943)\n\n**Measured at:** `98e4bd3f` with the [private overlay](README.md).")
    print(f"\nRecord SHA-256 `{sha256_file(path)}`. All times in seconds. A dash means unavailable.")
    table(["Row", "Arm", "Outcome", "Wall", "Peak MiB", "Batches", "Max by half",
           "Max overall", "First >1 (k)", "Time", "Remaining %"])
    series = {}
    for r in records:
        assert r["workers"] == 8 and r["seconds"] == 120
        assert r["budget"] == (8_000_000_000 if r["name"] == "eco" else 3_000_000_000)
        assert r["columns"] == (200_000 if r["arm"] == "f4" else 2_000_000)
        last = 0
        for cut in r["cuts"]:
            assert last < cut["ns"] <= r["ns"] and 0 < cut["rss"] <= r["rss"]
            last = cut["ns"]
        points = list(forecasts(r))
        ratios = [(k, ns, max(s.values())) for k, ns, s in points]
        series[r["name"], r["arm"]] = r, ratios
        first = next(((k, ns) for k, ns, score in ratios if score > 1), None)
        peak = max((s for _, _, s in ratios), default=0)
        early = max((s for _, ns, s in ratios if 2 * ns <= r["ns"]), default=0)
        show(r["name"], r["arm"], status(r), seconds(r["ns"]), round(r["rss"] / 2**20),
             len(r["cuts"]), f"{early:.5g}", f"{peak:.5g}", first[0] if first else "-",
             seconds(first[1]) if first else "-",
             f"{100 * (1 - first[1] / r['ns']):.2f}" if first else "-")

    print("\n## One restart\n\nOn a size stop the baseline restarts after refusal. A completion stands. "
          "The forecast restarts at its first warning. Totals must fit the original wall allowance.")
    table(["Row", "First", "Alternate", "Late total", "Forecast total", "Ratio"])
    for name, arms in PANEL.items():
        if len(arms) != 2:
            continue
        r, ratios = series[name, arms[0]]
        alt, _ = series[name, arms[1]]
        if complete(r) and complete(alt):
            assert r["status"] == alt["status"]
        if not complete(alt):
            show(name, arms[0], arms[1], "-", "-", "-")
            continue
        late = r["ns"] if complete(r) else r["ns"] + alt["ns"]
        early = next((ns + alt["ns"] for _, ns, score in ratios if score > 1), late)
        limit = r["seconds"] * 10**9
        show(name, arms[0], arms[1], seconds(late) if late <= limit else "over",
             seconds(early) if early <= limit else "over",
             f"{early / late:.4f}" if late <= limit else "-")

    print("\n## All eligible cuts\n\nRatios to the stated limit. Degree peaks are updated online.")
    table(["Row", "Arm", "k", "Degree", "Time", "Bytes", "Entries", "Columns"])
    for r in records:
        for k, ns, scores in forecasts(r):
            show(r["name"], r["arm"], k, r["cuts"][k-1]["degree"], seconds(ns),
                 *(f"{scores[x]:.6g}" if x in scores else "-" for x in ("bytes", "entries", "columns")))


if __name__ == "__main__":
    main(Path(sys.argv[1]) if sys.argv[1:] else HERE / "runs.jsonl.gz")
