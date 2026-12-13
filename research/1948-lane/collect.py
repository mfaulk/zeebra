"""Fresh-process forced signature solves. Run from the disposable build."""
import json
import subprocess
import sys

ROWS = ("k11", "k12", "eco", "cyclic", "minrank", "mq31", "mq32003", "noon")
ARMS = ("field", "0", "2", "4")
FIELDS = ("degree targets rows columns entries products used ns setup_ns "
          "pack unpack load drain lane_products").split()


def run(name, workers, arm, rep):
    cmd = ["target/release/examples/traffic", name, str(workers), arm,
           "count" if rep < 0 else "time"]
    p = subprocess.run(cmd, text=True, capture_output=True, timeout=360)
    if p.returncode:
        raise RuntimeError((cmd, p.returncode, p.stderr[-1200:]))
    system, basis, wall, used, products = p.stdout.split()
    batches = [dict(zip(FIELDS, map(int, line.split()[1:]), strict=True))
               for line in p.stderr.splitlines() if line.startswith("batch ")]
    assert batches and sum(b["used"] for b in batches) == int(used)
    assert sum(b["products"] for b in batches) == int(products)
    return dict(name=name, workers=workers, arm=arm, rep=rep, input_hash=system,
                basis_hash=basis, wall_ns=int(wall), batches=batches)


if __name__ == "__main__":
    for name in sys.argv[1:] or ROWS:
        assert name in ROWS
        for w in (1, 8):
            for arm in ("0", "4"):
                print(json.dumps(run(name, w, arm, -1)), flush=True)
            for rep in range(3):
                for arm in ARMS[rep:] + ARMS[:rep]:
                    print(json.dumps(run(name, w, arm, rep)), flush=True)
