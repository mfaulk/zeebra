"""One fresh macOS process per attempt. Redirect stdout to a new JSONL file."""
import json
import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from research_records import sha256_file

keys = ("entries targets reducers lane parallel_targets parallel_pack "
        "start columns convert allocate metadata pivots policy pack").split()
binary = Path(sys.argv[1]).resolve()
digest = sha256_file(binary)
for spec in sys.argv[2:]:
    row, workers, mode = spec.split("/")
    print(spec, file=sys.stderr, flush=True)
    result = subprocess.run(["/usr/bin/time", "-l", binary, row, workers],
                            env=dict(os.environ, SETUP=mode), capture_output=True, text=True)
    if result.returncode:
        sys.exit(result.stderr)
    lines = result.stderr.splitlines()
    batches = []
    alloc = []
    for line in lines:
        if line.startswith("batch "):
            values = list(map(int, line.split()[1:]))
            assert len(values) == len(keys)
            batches.append(dict(zip(keys, values)))
        if line.startswith("allocator "):
            alloc.append(int(line.split()[1]))
    assert batches and len(alloc) == (len(batches) if mode == "alloc" else 0)
    peak = next(int(line.split()[0]) for line in lines if "maximum resident set size" in line)
    tag, source, basis, wall, setup = result.stdout.split()
    assert tag == "solve"
    print(json.dumps(dict(row=row, workers=int(workers), mode=mode, binary=digest,
                          input=source, basis=basis, wall=int(wall), setup=int(setup),
                          rss=peak, batches=batches, allocator=alloc)), flush=True)
