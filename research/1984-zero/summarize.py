"""Reconcile complete traces and select rows at the predeclared product threshold."""
import sys
from pathlib import Path

from collect import FIELDS, PANEL

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file


def totals(record):
    rounds = record["rounds"]
    assert len(rounds) == record["batches"] and record["basis"] > 0
    for r in rounds:
        assert 0 <= r["zeros"] <= r["pairs"]
        assert 0 <= r["zero_products"] <= r["products"]
        assert r["zeros"] or not r["zero_products"]
    return tuple(sum(r[k] for r in rounds) for k in FIELDS)


def eligible(products, zero_products):
    return products > 0 and 5 * zero_products >= products


def summarize(path):
    records = list(iter_jsonl(path))
    assert tuple(r["name"] for r in records) == PANEL
    print(f"SHA-256 of {path.name} is `{sha256_file(path)}`.\n")
    print("| Model | Batches | Pair rows | Zero rows | Zero share | Products | On zeros | Product share | Time trials |")
    print("|" + "---|" * 9)
    for record in records:
        pairs, zeros, products, spent = totals(record)
        decision = "yes" if eligible(products, spent) else "no"
        print(f'| {record["name"]} | {record["batches"]} | {pairs:,} | {zeros:,} | '
              f'{zeros/pairs:.2%} | {products:,} | {spent:,} | {spent/products:.3%} | {decision} |')


if __name__ == "__main__":
    summarize(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "counts.jsonl.gz")
