"""Print the cost ceilings and trace budgets of #1993 from one staged panel."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl

ROWS = {"Katsura-12": 12, "Eco-13": 13, "dense MQ-12": 12, "planted MQ-18": 18}


def costs(r):
    """Shares overlap. Discard and no-rank are disjoint parts of the cascade."""
    cascade = r["elimination"] - r["setup"] - r["settle"]
    pair_work = r["criteria"] + r["pairs"] + r["selection"]
    if (r["discard"] + r["no_rank"] > cascade or
            r["symbolic"] + r["elimination"] + r["interreduce"] + pair_work > r["call"] or
            r["discard_products"] + r["zero_products"] + r["singular_products"] > r["products"]):
        raise ValueError("stage or product accounting failed")
    return [r["symbolic"], cascade, r["no_rank"], r["discard"], r["interreduce"],
            r["criteria"], pair_work]


def sizes(r):
    """Flat payload models with u32 IDs and exponents. See the study for the schema."""
    n = ROWS[r["row"]]
    # Shared by every model: batch directory and ordered target outcome + leading exponent vector.
    common = 16 * r["batches"] + (1 + 4 * n) * r["targets"]
    return [common, common + (4 + 4 * n) * r["reducers"],
            common + 4 * (r["targets"] + r["pivots"]),
            common + (4 + 4 * n) * r["kept"], common + (r["visited"] + 7) // 8]


def main(path):
    rows = list(iter_jsonl(path))
    if [r["row"] for r in rows] != list(ROWS):
        raise ValueError("expected one complete panel in fixture order")
    def line(r, *fields):
        print("| " + " | ".join(map(str, [r["row"], *fields])) + " |")

    for r in rows:
        shares = [f"{100*t/r['call']:.2f}" for t in costs(r)]
        line(r, f"{r['call']/1e9:.3f}", *shares)
    for r in rows:
        line(r, r["batches"], f"{r['targets']:,}", r["promotions"],
             f"{r['elements']:,} → {r['kept']:,}", f"{r['pivots']:,}",
             f"{100*r['zero_products']/r['products']:.2f}%")
    for r in rows:
        line(r, *(f"{b / 2**20:.3f}" for b in sizes(r)))
    for r in rows:
        checks = [r["random_check"], r["check"]]
        line(r, *(f"{t/1e9:.6f}" if t < 10**7 else f"{t/1e9:.3f}" for t in checks),
             "passed" if r["checked"] else "stopped")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "records.jsonl")
