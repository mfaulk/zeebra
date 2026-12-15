"""Replay #1843's counts and cross-check the live single-worker probes."""
from pathlib import Path
from statistics import median
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file

ROWS = ([f"noon-{n}@gf32003" for n in range(6, 10)]
        + [f"gamba/minrank_d_3_p_2_q_{q}_r_2-15" for q in (7, 8)]
        + [f"mq-dense-{n}-s{n}@gf31" for n in (18, 20)]
        + ["katsura-11@gf32003", "eco-12@gf32003"])
FIELDS = ("rows", "columns", "nonzeros", "products")


def counts():
    data = {}
    for name in ("repro", "panel", "gap"):
        stream = iter_jsonl(HERE.parent / "1843-small-prime-lane-rule" / f"counts-{name}.jsonl.gz")
        for record in stream:
            if record.get("header"):
                assert record["zeebra_revision"].startswith("af0b488b")
                continue
            r = record["reply"]
            key = r["id"]
            if key not in ROWS or record["workers"] != 1:
                continue
            assert r["status"] == "complete"
            value = tuple(r["counters"]["interreduction_" + k] for k in FIELDS) + (r["basis_sha256"],)
            assert data.setdefault(key, value) == value
    assert set(data) == set(ROWS)
    return data


def report(path):
    data = counts()
    print("**Measured at:** counts `af0b488b`, live read `adcfba20`. [Protocol](README.md).\n")
    print(f"SHA-256 of {path.name} is `{sha256_file(path)}`.\n")
    print("| Row | Rows | Columns | Entries | Products | Products/entry | Entries/column | Pack |")
    print("|" + "---|" * 8)
    for name in ROWS:
        rows, cols, nz, products, _ = data[name]
        print(f"| {name} | {rows:,} | {cols:,} | {nz:,} | {products:,} | {products/nz:.2f} | "
              f"{nz/cols:.1f} | {'yes' if nz >= 512*cols else 'no'} |")
    runs = list(iter_jsonl(path))
    assert len(runs) == 104
    for r in runs:
        assert tuple(r[k] for k in FIELDS) + (r["digest"],) == data[r["row"]]
        assert r["packed"] == (r["arm"] == "pack" or
                               (r["arm"] == "gate" and r["nonzeros"] >= 512*r["columns"]))
    print("\n| Noon-7 | Allocations | Requested bytes | Workspaces | Payload bytes | Charged bytes | Lane batches | Call ms | Sweep stage ms |")
    print("|" + "---|" * 9)
    for arm in ("off", "never", "default", "pack", "gate"):
        group = [r for r in runs if r["row"] == ROWS[1] and r["arm"] == arm]
        probes = [r for r in group if r["counted"]]
        probe = probes[0]
        assert len(probes) == 5 and all(p["work"] == probe["work"] for p in probes)
        times = [r for r in group if not r["counted"]]
        assert len(times) == 15 and probe["work"]
        if arm in ("off", "never"):
            assert not probe["batches"]
        sizes, charges, lanes = zip(*probe["work"])
        assert not any(lanes)
        calls, allocated = (median(a) for a in zip(*(r["allocations"] for r in probes)))
        print(f"| {arm} | {calls:,} | {allocated:,} | {len(sizes)} | {sum(sizes):,} | {sum(charges):,} | "
              f"{probe['batches']} | {median(r['call_ns'] for r in times)/1e6:.3f} | "
              f"{median(r['ns'] for r in times)/1e6:.3f} |")
    print("\n| MinRank | Arm | Call s | Final stage s | Basis SHA-256 prefix |\n|---|---|---|---|---|")
    for key in ROWS[4:6]:
        for arm in ("default", "gate"):
            [r] = [r for r in runs if r["row"] == key and r["arm"] == arm]
            print(f"| {key} | {arm} | {r['call_ns']/1e9:.3f} | {r['ns']/1e9:.3f} | `{r['digest'][:16]}` |")


if __name__ == "__main__":
    report(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "runs.jsonl.gz")
