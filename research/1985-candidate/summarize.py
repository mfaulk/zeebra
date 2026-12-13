"""Check paired runs and report the most optimistic candidate cut."""
import sys
from pathlib import Path

from collect import PANEL

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file


def triangular(supports, n):
    """Ignore roots and vanishing leading coefficients. Any variable order is allowed."""
    known = 0
    while True:
        before = known
        for mask in supports:
            left = mask & ~known
            if left and (left & (left - 1)) == 0:
                known |= left
        if before == known:
            return known == (1 << n) - 1


def summarize(off, on):
    n = off["n"]
    assert on["n"] == n and off["basis"] == on["basis"]
    assert not off["stopped"] and off["check"] == 0
    trace = off["trace"]
    assert on["trace"] and on["trace"] == trace[:len(on["trace"])]
    assert on["stopped"] or on["trace"] == trace
    for i, row in enumerate(trace, 1):
        assert row["round"] == i
        assert row["verified"] == (1 if row["rank"] == n else -1)
        assert row["products"] <= off["products"]
    linear = next((r for r in trace if r["rank"] == n), None)
    chain = next((r for r in trace if triangular(r["supports"], n)), None)
    cut = min((r for r in (linear, chain) if r), key=lambda r: r["round"], default=None)
    before = cut["products"] if cut else off["products"]
    total = on["products"] + on["check"]
    saved = total - before if cut and cut in on["trace"] else 0
    assert 0 <= saved <= total
    print("|", " | ".join(map(str, [
        off["name"], n, trace[-1]["batch"], on["trace"][-1]["batch"], trace[-1]["rank"],
        linear["batch"] if linear else "-", chain["batch"] if chain else "-",
        before if cut else "-", off["products"], on["products"], on["check"],
        f'{1 - before / off["products"]:.2%}', f'{saved / total:.5%}',
    ])), "|")


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "runs.jsonl.gz"
    records = list(iter_jsonl(path))
    pairs = {(r["name"], r["arm"]): r for r in records}
    assert len(records) == len(pairs) == 2 * len(PANEL)
    print(f"SHA-256 of {path.name} is `{sha256_file(path)}`.\n")
    print("| Fixture | n | Off batches | On batches | Final rank | Linear | Chain | Cut products | Off | On | Check | Left off | Upper bound on |")
    print("|" + "---|" * 13)
    for name in PANEL:
        summarize(pairs[name, "off"], pairs[name, "on"])
