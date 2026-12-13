"""One process per distinct relabelling, alternating forward and reverse passes."""
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import sha256_file

MODELS = ("k2", "k3", "g2", "g3", "m7", "m8", "m9", "air", "katsura", "mq")
ORDERS = ("import", "reverse", "early", "late", "incidence", "width")
AIR = "515bf972d07354903ec01ddfb5f9907d8ab728aeed5074ea11db067899452f51"


def collect(work, models):
    binary = work / "target/release/examples/orders"
    digest = sha256_file(binary)
    for model in models:
        if model == "air":
            assert sha256_file(work.parent / "data/chain1.ms") == AIR
        plan = json.loads(subprocess.check_output([binary, model, "plan"], cwd=work, text=True))
        assert len(plan) == len(ORDERS)
        unique = [i for i, order in enumerate(plan) if plan.index(order) == i]
        for rep in range(2):
            for i in (unique if rep == 0 else reversed(unique)):
                names = [name for name, order in zip(ORDERS, plan) if order == plan[i]]
                print(model, rep, names, file=sys.stderr, flush=True)
                run = subprocess.run(["/usr/bin/time", "-l", binary, model, str(i)], cwd=work,
                                     text=True, capture_output=True, timeout=120)
                if run.returncode:
                    raise RuntimeError(run.stderr[-1500:])
                record = dict(model=model, orders=names, rep=rep, sources=plan[i], binary=digest)
                record["rss"] = next(int(l.split()[0]) for l in run.stderr.splitlines()
                                     if "maximum resident set size" in l)
                for line in run.stdout.splitlines():
                    tag, rest = line.split(" ", 1)
                    if tag == "basis":
                        record.update(zip(("basis_ns", "rows", "cols"), map(int, rest.split())))
                    elif tag == "shape":
                        record.update(zip(("dimension", "border", "missing"), map(int, rest.split())))
                    elif tag in ("conversion", "extraction"):
                        ns, state = rest.split(" ", 1)
                        record[tag + "_ns"] = int(ns)
                        record["route" if tag == "conversion" else "outcome"] = state
                    else:
                        assert tag in ("digest", "stop")
                        record[tag] = rest
                assert ("outcome" in record) != ("stop" in record)
                print(json.dumps(record), flush=True)


if __name__ == "__main__":
    collect(Path(sys.argv[1]).resolve(), sys.argv[2:] or MODELS)
