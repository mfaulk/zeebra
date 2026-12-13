"""Rebuild the cost, signal and transfer tables from paired process records."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file
from run import PANEL, WIDE

CRITERIA = "product chain gm koszul syzygy rewrite duplicate".split()
SIGNALS = "live growth zero reuse leads pending degree selected rows columns entries reducers".split() + CRITERIA


def ratio(x, n):
    return x / n if n else None


def signals(run, k):
    cuts = run["cuts"]
    c = cuts[k - 1]
    prev = cuts[k - 2] if k > 1 else {}
    sig = run["arm"] == "sig"
    out = {key: c[key] for key in ("live", "pending", "degree", "selected", "rows",
                                    "columns", "entries", "reducers")}
    out.update(growth=c["live"] - prev.get("live", 0),
               zero=ratio(c["zero"], c["rows"]),
               reuse=ratio(c["reused"], c["reducers"]) if not sig else None,
               leads=c["leads"] - (prev.get("leads", 0) if sig else 0))
    for key in CRITERIA:
        present = key in (["product"] + (CRITERIA[3:] if sig else ["chain", "gm"]))
        out[key] = ratio(c[key], c["pairs"]) if present else None
    return out


def winner(a, b):
    # A stopped call only establishes a lower bound on time to completion.
    done = [not r["status"].startswith("stop ") for r in (a, b)]
    if all(done):
        assert a["status"] == b["status"], (a["name"], a["workers"])
    if a["wall"] == b["wall"]:
        return None
    i = int(a["wall"] > b["wall"])
    return (a, b)[i] if done[i] else None


def fit(samples):
    """Return a threshold and the label on its high side. True means signature."""
    x = sorted({v for v, _ in samples})
    thresholds = [(a + b) / 2 for a, b in zip(x, x[1:])] + [float("inf")]
    rules = [(t, high) for t in thresholds for high in (False, True)]
    return min(rules, key=lambda rule: sum(((v > rule[0]) == rule[1]) != y
                                            for v, y in samples))


def transfer(data, single=False):
    """Each family stays intact even across team sizes and seeds."""
    errors = total = 0
    for family in sorted({f for f, _, _ in data}):
        train = [(v, y) for f, v, y in data if (f == family) == single]
        test = [(v, y) for f, v, y in data if (f == family) != single]
        if not train or not test:
            continue
        t, high = fit(train)
        errors += sum(((v > t) == high) != y for v, y in test)
        total += len(test)
    return f"{errors}/{total}" if total else "-"


def fmt(v):
    return "-" if v is None else f"{v:.6g}"


def table(columns):
    print("\n| " + " | ".join(columns) + " |")
    print("|" + "---|" * len(columns))


def row(*items):
    print("| " + " | ".join(map(str, items)) + " |")


def main(path, wide):
    records = list(iter_jsonl(path))
    assert [(r["family"], r["name"], r["workers"], r["arm"]) for r in records] == [
        (f, n, w, arm) for f, n, teams in PANEL for w in teams for arm in ("f4", "sig")]
    extended = list(iter_jsonl(wide))
    def identity(r):
        return r["family"], r["name"], r["workers"], r["arm"]

    assert list(map(identity, extended)) == [identity(r) for r in records if r["name"] in WIDE]
    reruns = {identity(r): r for r in extended}
    for r in records:
        if identity(r) in reruns:
            again = reruns[identity(r)]
            if not r["status"].startswith("stop ") and not again["status"].startswith("stop "):
                assert r["status"] == again["status"]
    records = [reruns.get(identity(r), r) for r in records]
    pairs = []
    print("# Prefix measurements (#1944)\n\n**Measured at:** `10bda8ae` with the [private overlay](README.md).")
    print(f"\nRecord SHA-256 `{sha256_file(path)}`. Wide rerun `{sha256_file(wide)}`.")
    print("\nF means conventional F4 and S means signature.")
    print("A star marks a stopped call. A dash means unresolved or unavailable.")
    table(["Input", "Workers", "Winner", "F ms", "S ms", "F MiB", "S MiB"])
    for a, b in zip(records[::2], records[1::2]):
        win = winner(a, b)
        label = "-" if win is None else ("F" if win is a else "S")
        pairs.append((a, b, win, label))
        row(a["name"], a["workers"], label,
            *(fmt(r["wall"] / 1e6) + ("*" if r["status"].startswith("stop ") else "") for r in (a, b)),
            *(fmt(r["peak"] / 2**20) for r in (a, b)))

    print("\n## Prefixes\n\nWall and process high water through k. Percentages use the winner's full call.")
    table(["Input", "Workers", "Win", "Arm", "k", "ms", "MiB", "wall %", "peak %", *SIGNALS])
    for a, b, win, label in pairs:
        for r in (a, b):
            assert 0 < r["peak"] and len(r["cuts"]) <= 5
            last = 0
            for k, c in enumerate(r["cuts"], 1):
                assert last < c["ns"] <= r["wall"] and 0 < c["rss"] <= r["peak"]
                last = c["ns"]
                s = signals(r, k)
                row(a["name"], a["workers"], label, r["arm"], k,
                    fmt(c["ns"] / 1e6), fmt(c["rss"] / 2**20),
                    fmt(100 * c["ns"] / win["wall"] if win else None),
                    fmt(100 * c["rss"] / win["peak"] if win else None),
                    *(fmt(s[key]) for key in SIGNALS))

    print("\n## Thresholds\n\nErrors / predictions. Hold out one family, then train on just one family.")
    print("Cost is the maximum percent of winner wall over scored cells. Both arms run serially for S−F.")
    table(["k", "Read", "Signal", "Held out", "Train one", "Max cost %"])
    for k in range(1, 6):
        for arm in ("F", "S", "S−F"):
            for key in SIGNALS:
                data, costs = [], []
                for a, b, win, _ in pairs:
                    runs = [r for r, code in ((a, "F"), (b, "S")) if code in arm]
                    if not win or any(len(r["cuts"]) < k for r in runs):
                        continue
                    values = [signals(r, k)[key] for r in runs]
                    if None in values:
                        continue
                    value = values[0] if len(values) == 1 else values[1] - values[0]
                    data.append((a["family"], value, win is b))
                    costs.append(100 * sum(r["cuts"][k-1]["ns"] for r in runs) / win["wall"])
                if data:
                    row(k, arm, key, transfer(data), transfer(data, True), fmt(max(costs)))


if __name__ == "__main__":
    directory = Path(sys.argv[1]) if sys.argv[1:] else HERE
    main(directory / "runs.jsonl.gz", directory / "wide.jsonl.gz")
