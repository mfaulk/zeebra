"""Validate #1950 and join the one-worker #1787 stage records by fixture."""
import argparse
import runpy
import sys
from pathlib import Path
from statistics import mean

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from research_records import iter_jsonl, sha256_file

parse = runpy.run_path(str(ROOT / "tools/external/grobx-trajectory.py"))["parse_report"]
PANEL = HERE.parent / "1787-small-field-gap"
ROWS = {"q7": "gamba-minrank_d_3_p_2_q_7_r_2-15", "mq": "mq-dense-20-s20@gf31"}


def rounds(reply):
    return [b for run in parse(reply["report"])["runs"] for b in run["rounds"]]


def table(header, rows):
    print("| " + " | ".join(header) + " |")
    print("|---" * len(header) + "|")
    for row in rows:
        assert len(row) == len(header)
        print("| " + " | ".join(map(str, row)) + " |")
    print()


def report(records):
    census = {r["id"]: r for r in iter_jsonl(PANEL / "census.jsonl.gz") if "id" in r}
    stages = [r for r in iter_jsonl(PANEL / "stages.jsonl.gz") if r.get("workers") == 1]
    assert len(records) == 11
    spans, = [r for r in records if r["mode"] == "spans"]
    assert spans["row"] == "q7"
    for key, name in ROWS.items():
        ref = census[name]
        data = [r for r in records if r["row"] == key]
        counted, = [r for r in data if r["mode"] == "count"]
        timing = [r for r in data if r["mode"] in ("base", "reuse")]
        assert [r["mode"] for r in timing] == ["base", "reuse", "reuse", "base"]
        assert len({r["binary"] for r in timing}) == 1
        assert counted["binary"] != timing[0]["binary"]
        z, = [r["reply"] for r in stages if r["row"] == name and r["arm"] == "zeebra-lane16"]
        g, = [r["reply"] for r in stages if r["row"] == name and r["arm"] == "grobx"]
        assert z["digest"] == ref["normalized_input_digest"]
        assert g["input_sha256"] == ref["grobx"]["input_sha256"]
        assert z["basis_sha256"] == g["basis_reduced_v1"] == ref["zeebra"]["basis_sha256"]
        assert all(r["basis"] == z["basis_sha256"] for r in data)
        batches = counted["batches"]
        keys = "degree targets reducers entries terms hits repeated fresh calls slots requests searches".split()
        totals = {k: sum(b[k] for b in batches) for k in keys}
        for k, field in (("targets", "targets"), ("reducers", "reducer_rows")):
            assert totals[k] == ref["zeebra"]["counters"][field]
        assert len(batches) == ref["zeebra"]["batches"]
        assert batches[0]["hits"] == 0
        for b in batches:
            assert 0 <= b["hits"] <= b["reducers"] <= b["requests"]
            assert 0 <= b["repeated"] <= b["terms"] <= b["entries"]
            assert b["slots"] >= b["calls"] >= b["fresh"] >= 0
            assert 0 <= b["searches"] <= b["requests"]
            assert b["calls"] == b["entries"] - b["reducers"]
        for r in timing:
            assert r["rss"] > 0 and r["wall"] >= r["symbolic"] > 0
            if r["mode"] == "base":
                assert r["served_rows"] == r["served_terms"] == r["peak_buffer"] == 0
            else:
                assert 0 < r["served_rows"] <= totals["hits"]
                assert 0 < r["served_terms"] <= totals["repeated"] - totals["hits"]
                if key == "q7":
                    assert r["served_rows"] == totals["hits"]
                    assert r["served_terms"] == totals["repeated"] - totals["hits"]
        other = rounds(g)
        for k in ("entries", "kept", "columns", "given", "rows"):
            assert [b[k] for b in other] == [b[k] for b in rounds(ref["grobx"])]
        gross = sum(b["entries"] for b in other)
        kept = sum(b["kept"] for b in other)
        if key == "q7":
            assert (spans["rows"], spans["entries"]) == (kept, gross)
            saved = spans["terms"]
            assert kept <= saved < gross
        else:
            assert kept == 0
            saved = 0
        if key != "q7":
            print()
        print(f"## {name}\n")
        table(keys, [[b[k] for k in keys] for b in batches] + [["Sum"] + [totals[k] for k in keys[1:]]])
        fields = "degree given rows kept entries columns".split()
        table(["grobx degree"] + fields[1:], [[b[k] for k in fields] for b in other] +
              [["Sum"] + [sum(b[k] for b in other) for k in fields[1:]]])
        zn = z["stages"]["symbolic_ns"]
        gn = round(sum(b["symbolic"] for b in other) * 1e9)
        assert zn > gn > 0
        table(["Engine", "Gross entries", "Kept entries", "Fresh entries", "Stage ms",
               "ns/gross", "ns/fresh"], [
            [engine, n, h, n-h, f"{t/1e6:.3f}", f"{t/n:.3f}", f"{t/(n-h):.3f}"]
            for engine, n, h, t in [("Zeebra", totals["entries"], 0, zn), ("grobx", gross, saved, gn)]])
        delta = zn - gn
        shares = []
        for engine, rate in (("grobx", gn/(gross-saved)), ("Zeebra", zn/totals["entries"])):
            volume = rate * (totals["entries"] - gross) / delta
            kept_share = rate * saved / delta
            shares.append([engine, f"{volume:.1%}", f"{kept_share:.1%}", f"{1-volume-kept_share:.1%}"])
        table(["Rate used", "Gross volume", "Kept terms", "Residual rate"], shares)
        table(["Arm", "Call ms", "Symbolic ms", "Served rows", "Served terms", "Dropped", "Buffer B", "RSS B"],
              [[r["mode"], f'{r["wall"]/1e6:.3f}', f'{r["symbolic"]/1e6:.3f}',
                r["served_rows"], r["served_terms"], r["unkept"], r["peak_buffer"], r["rss"]] for r in timing])
        base, reuse = [mean(r["symbolic"] for r in timing if r["mode"] == mode) for mode in ("base", "reuse")]
        print(f"Reuse changes mean symbolic wall by {reuse/base-1:+.1%}. "
              f"Normalizing to the archived ratio closes {(1-reuse/base)/(1-gn/zn):.1%} of the gap.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", nargs="?", type=Path, default=HERE / "runs.jsonl.gz")
    path = parser.parse_args().record
    print("# Symbolic work (#1950)\n")
    print("**Measured at:** `c768ae3c` for counts and reuse, `610eb940` for stage comparisons, grobx `0ac297af`.\n")
    print("See [definitions](README.md). Record SHA-256", sha256_file(path) + "\n")
    report(list(iter_jsonl(path)))
