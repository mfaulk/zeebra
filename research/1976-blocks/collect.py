"""Run one fresh process per order and repetition."""
import json
import subprocess
import sys
from pathlib import Path

SPLITS = {"poseidon": (2, 3, 4), "mimc": (1, 2, 3, 4, 5, 6)}


def measure(work, model, split, rep):
    run = subprocess.run(["target/release/examples/blocks", model, str(split)],
                         cwd=work, text=True, capture_output=True, timeout=120)
    if run.returncode:
        raise RuntimeError(run.stderr[-1200:])
    lines = run.stdout.splitlines()
    tag, *values = lines[0].split()
    assert tag == "basis" and len(values) == 6
    record = dict(model=model, split=split, rep=rep)
    record.update(zip(("basis_ns", "rows", "columns", "degree", "pair_degree", "batches"),
                      map(int, values)))
    for line in lines[1:]:
        tag, value = line.split(" ", 1)
        if tag in ("stop", "source"):
            record[tag] = value
        elif tag == "conversion":
            ns, d, route, digest = value.split()
            record.update(conversion_ns=int(ns), dimension=int(d), route=route, lex=digest)
        else:
            assert tag == "extraction"
            ns, result = value.split()
            record.update(extraction_ns=int(ns), result=result)
    assert ("source" in record) != ("stop" in record)
    return record


if __name__ == "__main__":
    work = Path(sys.argv[1])
    for rep in range(3):
        for model, splits in SPLITS.items():
            orders = (0, *splits)
            for split in orders if rep % 2 == 0 else reversed(orders):
                print(model, split, rep, file=sys.stderr, flush=True)
                print(json.dumps(measure(work, model, split, rep)), flush=True)
