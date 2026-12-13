"""Run one fixture per process and retain every forward round."""
import json
import subprocess
import sys
from pathlib import Path

PANEL = ("k2", "k3", "air", "k2s6", "g2", "g3")
FIELDS = ("pairs", "zeros", "products", "zero_products")


def count(work, name):
    rounds = []
    with subprocess.Popen(["target/release/examples/zero", name, "count"], cwd=work,
                          stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            print(name, line.strip(), file=sys.stderr, flush=True)
            kind, *values = line.split()
            if kind == "round":
                assert len(values) == len(FIELDS)
                rounds.append(dict(zip(FIELDS, map(int, values))))
            else:
                assert kind == "complete"
                basis, batches = map(int, values)
        if proc.wait():
            raise RuntimeError(f"{name} failed")
    assert len(rounds) == batches
    return dict(name=name, basis=basis, batches=batches, rounds=rounds)


if __name__ == "__main__":
    for name in sys.argv[2:] or PANEL:
        assert name in PANEL
        print(json.dumps(count(Path(sys.argv[1]), name)), flush=True)
