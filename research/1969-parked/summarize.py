"""Parse the private probes and replay the three matched conversion trials."""
import json
import sys
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file

KEYS = "dimension trial requested gate width products spawns delay_ns wall_ns sequence_ns reconstruction_ns certificate_ns cells".split()


def extract(lines):
    for line in lines:
        if line.startswith("ROW "):
            values = list(map(int, line.split()[1:]))
            assert len(values) == len(KEYS)
            print(json.dumps(dict(zip(KEYS, values))))


def summarize(path):
    rows = list(iter_jsonl(path))
    print(f"SHA-256 of {path.name} is `{sha256_file(path)}`.\n")
    print("| D | Cap | Parked gate | Members | Spawns | First worker µs | Conversion ms | Sequence ms | Certificate ms | Reconstruction % |")
    print("|" + "---|" * 10)
    assert len(rows) == 60
    for d in (2187, 2401):
        for cap, gate in [(1, 0), (1, 50000), (8, 0), (8, 50000), (16, 0),
                          (16, 50000), (32, 0), (32, 50000), (32, 25000), (32, 100000)]:
            group = [r for r in rows if (r["dimension"], r["requested"], r["gate"]) == (d, cap, gate)]
            assert sorted(r["trial"] for r in group) == [1, 2, 3]
            width = group[0]["width"]
            for r in group:
                assert 1 <= r["width"] == width <= cap
                assert r["products"] == (3*d-1 if width > 1 else 0)
                assert r["spawns"] == (width-1) * (1 if gate else r["products"])
                assert r["wall_ns"] >= sum(r[k] for k in ("sequence_ns", "certificate_ns", "reconstruction_ns"))
            delay = "–" if width == 1 else "%.2f" % median(r["delay_ns"]/r["products"]/1000 for r in group)
            ms = [median(r[k] for r in group)/1e6 for k in ("wall_ns", "sequence_ns", "certificate_ns")]
            share = median(100*r["reconstruction_ns"]/r["wall_ns"] for r in group)
            print(f"| {d:,} | {cap} | {gate or 'off'} | {width} | {group[0]['spawns']:,} | {delay} | "
                  + " | ".join(f"{v:.2f}" for v in ms) + f" | {share:.2f} |")


if __name__ == "__main__":
    if sys.argv[1:] == ["extract"]:
        extract(sys.stdin)
    else:
        summarize(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "runs.jsonl.gz")
