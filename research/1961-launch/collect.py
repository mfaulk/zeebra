"""One instrumented solve per process. Run from the disposable build."""
import json
import subprocess
import sys

FIELDS = ["threads", "caller_ns", "helper_ns", "max_helper_ns"]


def collect(row, workers):
    cmd = ["target/release/examples/launch", row, str(workers)]
    process = subprocess.run(cmd, text=True, timeout=480, stdout=subprocess.PIPE, check=True)
    header, *lines = process.stdout.splitlines()
    tag, system, basis, ns, pairs = header.split()
    assert tag == "solve"
    groups = []
    for line in lines:
        tag, stage, *values = line.split()
        assert tag == "dispatch"
        groups.append(dict(stage=stage, **dict(zip(FIELDS, map(int, values), strict=True))))
    assert sum(g["stage"] == "pairs" for g in groups) == int(pairs)
    return dict(row=row, workers=workers, input_sha256=system, basis_sha256=basis,
                call_ns=int(ns), pairs_team_blocks=int(pairs), groups=groups)


if __name__ == "__main__":
    for row in sys.argv[2:]:
        print(json.dumps(collect(row, int(sys.argv[1]))), flush=True)
