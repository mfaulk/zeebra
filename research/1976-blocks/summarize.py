"""Check complete model coverage and reproduce the split decision."""
import sys
from pathlib import Path
from statistics import median

from collect import SPLITS
from compare import PANEL, REPS

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file


def ms(ns):
    return f"{ns / 1e6:.3f}"


def summarize(path):
    rows = list(iter_jsonl(path))
    index = {(r["model"], r["split"], r["rep"]): r for r in rows}
    assert len(index) == len(rows) == 3 * sum(1 + len(s) for s in SPLITS.values())
    print(f"SHA-256 of {path.name} is `{sha256_file(path)}`.")
    for model, splits in SPLITS.items():
        print(f"\n## {model}\n")
        base = [index[model, 0, i] for i in range(3)]
        for key in ("result", "dimension", "lex", "route"):
            assert len({r[key] for r in base}) == 1
        ref = median(r["basis_ns"] + r["conversion_ns"] for r in base)
        print(f'Grevlex plus {base[0]["route"]} conversion at D = {base[0]["dimension"]} '
              f'took {ms(ref)} ms. Median conversion was '
              f'{ms(median(r["conversion_ns"] for r in base))} ms. '
              f'Extraction took {ms(median(r["extraction_ns"] for r in base))} ms '
              f'({base[0]["result"]}).\n')
        print("| Prefix | Peak matrix | Column degree | Pair degree | Basis ms | Basis / reference | Status |")
        print("|---|---|---|---|---|---|---|")
        for split in (0, *splits):
            group = [index[model, split, i] for i in range(3)]
            ns = median(r["basis_ns"] for r in group)
            row = max(group, key=lambda r: r["rows"] * r["columns"])
            if all("source" in r for r in group):
                for key in ("source", "rows", "columns", "degree", "pair_degree", "batches"):
                    assert len({r[key] for r in group}) == 1
                status = "complete"
            else:
                status = ", ".join(sorted({r.get("stop", "complete").split()[0] for r in group}))
            degree = max(r["degree"] for r in group)
            pair = max(r["pair_degree"] for r in group)
            print(f'| {split or "grevlex"} | {row["rows"]} × {row["columns"]} | {degree} | '
                  f'{pair} | {ms(ns)} | {ns/ref:.4f}× | {status} |')


def compare(path, splits):
    records = list(iter_jsonl(path))
    index = {(r["model"], r["split"], r["rep"]): r for r in records}
    assert len(index) == len(records) == sum(len(v) * REPS[k] for k, v in PANEL.items())
    print(f"\n## Round orders\n\nSHA-256 of {path.name} is `{sha256_file(path)}`.\n")
    print("| Model | Order | Peak | Column degree | Pair degree | Basis ms | Conversion ms | Extraction ms | Total ms |")
    print("|" + "---|" * 9)
    for model, orders in PANEL.items():
        reference = next(r for r in splits if r["model"] == model and r["split"] == 0)
        for split in orders:
            rows = [index[model, split, i] for i in range(REPS[model])]
            label = {0: "grevlex", 6: "split 6", 8: "lex"}.get(split, "rounds")
            if any("stop" in r for r in rows):
                stopped = [r for r in rows if "stop" in r]
                assert all("source" not in r for r in stopped)
                reasons = ", ".join(sorted({r["stop"].split()[0] for r in stopped}))
                stop = ms(median(r["basis_ns"] for r in stopped))
                pair = max(r["pair_degree"] for r in stopped)
                print(f"| {model} | {label} | {reasons} ({len(stopped)}/{len(rows)}) "
                      f"| — | {pair} | {stop} (stop) | — | — | — |")
                continue
            for r in rows:
                assert r.get("lex", r["source"]) == reference["lex"]
                assert r["result"] == reference["result"]
            for key in ("rows", "columns", "degree", "pair_degree", "source"):
                assert len({r[key] for r in rows}) == 1
            prior = [r for r in splits if r["model"] == model and r["split"] == split]
            if prior:
                assert all(r["source"] == rows[0]["source"] for r in prior)
            times = [(r["basis_ns"], r.get("conversion_ns", 0), r["extraction_ns"]) for r in rows]
            columns = [ms(median(t)) for t in zip(*times)]
            columns.append(ms(median(map(sum, times))))
            first = rows[0]
            print(f'| {model} | {label} | {first["rows"]} × {first["columns"]} | '
                  f'{first["degree"]} | {first["pair_degree"]} | ' + " | ".join(columns) + " |")


if __name__ == "__main__":
    directory = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE
    path = directory / "splits.jsonl.gz"
    summarize(path)
    compare(directory / "rounds.jsonl.gz", list(iter_jsonl(path)))
