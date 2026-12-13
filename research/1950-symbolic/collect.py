"""Collect one-worker counts or interleaved timing pairs on macOS."""
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from research_records import sha256_file

work = Path(sys.argv[1]).resolve()
binary = work / "target/release/examples/count"
digest = sha256_file(binary)
keys = "degree targets reducers entries terms hits repeated fresh calls slots requests searches".split()
modes = ["base", "reuse", "reuse", "base"] if sys.argv[2:] == ["--timing"] else ["count"]
for row in ("q7", "mq"):
    for mode in modes:
        print(row, mode, file=sys.stderr, flush=True)
        argv = ["/usr/bin/time", "-l", binary, row]
        if mode != "count":
            argv.append(mode)
        run = subprocess.run(argv, cwd=work, text=True, capture_output=True, timeout=540)
        if run.returncode:
            sys.exit(run.stderr)
        lines = run.stderr.splitlines()
        result = dict(row=row, mode=mode, binary=digest, basis=run.stdout.strip())
        if mode == "count":
            batches = []
            for line in lines:
                if line.startswith("batch "):
                    values = list(map(int, line.split()[1:]))
                    assert len(values) == len(keys)
                    batches.append(dict(zip(keys, values)))
            assert batches
            result["batches"] = batches
        else:
            times, = [l for l in lines if l.startswith("timing ")]
            fields = "wall symbolic served_rows served_terms unkept peak_buffer".split()
            result.update(zip(fields, map(int, times.split()[1:])))
            result["rss"] = next(int(l.split()[0]) for l in lines if "maximum resident set size" in l)
        print(json.dumps(result), flush=True)
