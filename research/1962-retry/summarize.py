"""Validate the panel and compare retry sweeps at the observed stopping point."""
import json
import sys
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file


def panel(row, lines):
    if row == "powers":
        result, = (line.split() for line in lines if line.startswith("1 "))
        _, arm, route, attempts, fallback, dimension = result[:6]
        reason = fallback.removeprefix("Some(").removesuffix(")")
        return arm.lower(), route, int(attempts), reason, int(dimension), result[-1]
    report = json.loads("\n".join(lines))
    assert report["status"] == "complete"
    return (report["arm"], report["route"], report["attempts"], report["fallback"],
            report["dimension"], report["basis_m33"])


def replay(lines):
    cases, samples = {}, {}
    for line in lines:
        kind, dim, *values = line.split()
        d = int(dim)
        if kind == "case":
            attempts, route = values
            assert d not in cases and 1 <= int(attempts) <= 3
            cases[d] = int(attempts), route
        else:
            assert kind == "sample"
            rep, batch, ns = values
            key = d, int(rep), batch
            assert key not in samples and int(ns) > 0
            samples[key] = int(ns)
    assert set(cases) == set(range(128, 160))
    print("\n| Attempts | Rows | Wiedemann successes | Scalar µs | Pair µs | Scalar / pair |")
    print("|---|---|---|---|---|---|")
    total_scalar = total_pair = 0
    for count in (1, 2, 3):
        dims = [d for d, (n, _) in cases.items() if n == count]
        wins = sum(cases[d][1] == "Wiedemann" for d in dims)
        prefix = f"| {count} | {len(dims)} | {wins} |"
        if count == 1:
            print(prefix, "— | — | — |")
            continue
        scalar, pair = [
            sum(median(samples.pop((d, rep, batch)) for rep in range(10)) for d in dims)
            for batch in ("false", "true")
        ]
        total_scalar += scalar
        total_pair += pair
        print(prefix, f"{scalar/1000:.1f} | {pair/1000:.1f} | {scalar/pair:.3f} |")
    assert not samples
    print(f"\nAcross all retries the ratio of sums is {total_scalar / total_pair:.3f}×.")


def main(path):
    records = list(iter_jsonl(path))
    print(f"SHA-256 of {path.name} is `{sha256_file(path)}`.\n")
    print("| Fixture | Arm | Dimension | Route | Attempts | Fallback |")
    print("|---|---|---|---|---|---|")
    assert len(records) == 7 and records[-1]["row"] == "binary"
    digests = {}
    for record in records[:-1]:
        row = record["row"]
        arm, route, attempts, fallback, dimension, digest = panel(row, record["output"])
        assert digest and (row, arm) not in digests
        digests[row, arm] = digest
        print(f"| {row} | {arm} | {dimension} | {route} | {attempts} | {fallback or '—'} |")
    for row in ("powers", "cyclic-7", "wd-4-8"):
        assert digests[row, "adaptive"] == digests[row, "wiedemann"]
    replay(records[-1]["output"])


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "runs.jsonl.gz")
