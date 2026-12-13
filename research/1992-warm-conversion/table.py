"""Reproduce #1992 from archived JSONL, checking the full-degree case before pricing it."""
from pathlib import Path
from statistics import median
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl


def price(r):
    d = r["quotient_dimension"]
    (degree, terms, checks, prefix), = r["recurrence"]
    if (r["route"] != "Wiedemann" or r["wiedemann_attempts"] != 1 or
            r["operators_built"] != 1 or r["wiedemann_fallback"] is not None or
            r["stopped_at"] is not None or r["scalar_certificate_ns"] <= 0 or
            (degree, terms, r["wiedemann_products"]) != (d, 2*d, 2*d-1)):
        raise ValueError("expected one certified full-degree conversion")
    if checks != 7 or r["normal_form_calls"] or r["closure_ns"]:
        raise ValueError("unexpected prefix schedule or operator work")
    if sum(r["kinds_usd"]) != d or r["kinds_usd"][2] != r["dense_columns"]:
        raise ValueError("column accounting")
    # Even grant the entire construction and all time outside the three scalar stages.
    wall = r["conversion_ns"]
    outside = wall - r["scalar_sequence_ns"] - r["scalar_reconstruction_ns"] - r["scalar_certificate_ns"]
    if outside < 0 or not 0 <= prefix <= r["scalar_reconstruction_ns"]:
        raise ValueError("inconsistent clocks")
    # Price every block as another full output allocation, summed even across workers.
    members = min(14, 16, (r["operator_cells"] + r["kinds_usd"][0]) // 50000)
    return 100 * (outside + prefix + (1 + members) * r["allocation_ns"]) / wall


def report(rows, serial):
    if len(rows) != 14 or len(serial) != 14:
        raise ValueError("expected two panels of 14")
    for team, one in zip(rows, serial):
        for key in ("field", "seed", "digest", "lex", "leads", "stairs", "pattern", "kinds"):
            if team[key] != one[key]:
                raise ValueError(f"worker mismatch: {key}")
        if one["field"] == "goldilocks":
            if one["route"] != "Wiedemann" or one["recurrence"][0][:3] != team["recurrence"][0][:3]:
                raise ValueError("unexpected serial recurrence")
        elif (one["route"] != "Classical" or one["wiedemann_fallback"] != "DenseOperator"
              or one["recurrence"] or one["wiedemann_attempts"]):
            raise ValueError("unexpected serial route")
    for field, d in [("goldilocks", 2401), ("koalabear", 2187)]:
        group = [r for r in rows if r["field"] == field]
        if [r["seed"] for r in group] != list(range(7)) or any(r["quotient_dimension"] != d for r in group):
            raise ValueError("missing or reordered seeds")
        if len({r["digest"] for r in group}) != 7:
            raise ValueError("duplicate inputs")
        ref = group[0]
        print(field, "different lex outputs", len({r["lex"] for r in group}))
        for key in ("leads", "stairs", "pattern", "kinds"):
            matches = [r[key] == ref[key] for r in group]
            if matches != [r[key + "_same"] for r in group]:
                raise ValueError("snapshot equality disagrees with digest")
            print(key, sum(matches[1:]), "of 6")
        for r in group:
            if r["different_cells"] != 0 or not all(r[k + "_same"] for k in ("leads", "stairs", "pattern", "kinds")):
                raise ValueError("layout changed")
            print(r["seed"], r["different_cells"], r["kinds_usd"], r["recurrence"][0][:3],
                  f'{r["conversion_ns"]/1e6:.2f} ms', f'{price(r):.3f}%')
        warm = group[1:]
        for key in ("conversion", "stairs", "classification", "closure", "assembly",
                    "operator_construction", "allocation", "scalar_sequence", "scalar_certificate"):
            print(key, f'{median(r[key+"_ns"] for r in warm)/1e6:.3f} ms')
        print("prefix", f'{median(r["recurrence"][0][3] for r in warm)/1e6:.3f} ms')
        print("median/max percent", *(f"{fn(map(price, warm)):.3f}" for fn in (median, max)))


if __name__ == "__main__":
    folder = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE
    report(list(iter_jsonl(folder / "records.jsonl")), list(iter_jsonl(folder / "serial.jsonl")))
