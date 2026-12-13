"""Capture both arms separately, without stopping on a candidate."""
import json
import subprocess
import sys
from pathlib import Path

PANEL = ("mq12", "mq13", "m31-12", "m31-13", "katsura", "poseidon", "q7", "mq16", "q8")
KEYS = ("round", "batch", "degree", "products", "pending", "elements", "rank", "verified")


def measure(work, name, arm):
    result = subprocess.run(
        ["target/release/examples/census", name, arm], cwd=work,
        capture_output=True, text=True, timeout=240,
    )
    if result.returncode:
        raise RuntimeError(result.stderr[-1500:])
    n, total, check, stopped, digest = result.stdout.split()
    trace = []
    for line in result.stderr.splitlines():
        if line.startswith("trace "):
            values = line.split(maxsplit=9)
            row = dict(zip(KEYS, map(int, values[1:9])))
            row["supports"] = json.loads(values[9])
            trace.append(row)
    return dict(name=name, arm=arm, n=int(n), products=int(total), check=int(check),
                stopped=json.loads(stopped), basis=digest, trace=trace)


if __name__ == "__main__":
    for name in sys.argv[2:] or PANEL:
        for arm in ("off", "on"):
            print(name, arm, file=sys.stderr, flush=True)
            print(json.dumps(measure(Path(sys.argv[1]), name, arm)), flush=True)
