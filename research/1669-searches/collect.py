"""Replay all five locally captured traces and check the two generations."""
import json
import subprocess
import sys
from hashlib import sha256
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / "tools"))
from research_records import sha256_file

scratch = Path(sys.argv[1]).resolve()
binary = scratch / "replay/target/release/examples/search"
old = (here.parent / "1653-table-rounds/traces.sha256").read_text().splitlines()
new = (scratch / "traces.sha256").read_text().splitlines()
assert len(old) == len(new) == 5
for original, extended in zip(old, new):
    name, _, basis, size, *_, digest = original.split()
    row = name.rstrip(":")
    print(row, file=sys.stderr, flush=True)
    path = scratch / "traces" / (row + ".tabletrace")
    data = path.read_bytes()
    assert data[:8] == b"ZB1669T2"
    assert int.from_bytes(data[8:16], "little") == int(size)
    assert sha256(data[16:16+int(size)]).hexdigest() == digest
    assert extended == f"{name} basis {basis} {len(data)} bytes, sha256 {sha256_file(path)}"
    del data
    result = subprocess.run([binary, path], capture_output=True, text=True, timeout=240)
    if result.returncode:
        sys.exit(result.stderr or result.returncode)
    for line in result.stdout.splitlines():
        fields = "workers rounds lookups sightings cached scans indexed".split()
        values = line.split()
        assert len(values) == len(fields) + 1
        print(json.dumps(dict(zip(fields, map(int, values[:-1])), row=row, digest=values[-1],
                              trace=extended.split()[-1], binary=sha256_file(binary))), flush=True)
