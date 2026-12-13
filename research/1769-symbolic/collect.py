"""Run three bounded forced attempts from the disposable checkout."""
import hashlib
import json
import subprocess
from pathlib import Path

fields = ("targets reducers columns entries pieces build_ns team_ns search_ns "
          "order_ns symbolic_ns").split()
digest = hashlib.sha256(Path("../data/rp3").read_bytes()).hexdigest()
command = ["target/release/examples/prefix", "rp3", "sig", "8", "120", "6000000000"]
for rep in range(3):
    result = subprocess.run(command, capture_output=True, text=True, check=True, timeout=180)
    ns, rss, stop = result.stdout.strip().split(maxsplit=2)
    phases = [dict(zip(fields, map(int, line.split()[1:]), strict=True))
              for line in result.stderr.splitlines() if line.startswith("phase ")]
    assert "TooManyColumns" in stop and phases, (stop, result.stderr[-500:])
    print(json.dumps(dict(rep=rep, command=command, input_sha256=digest, ns=int(ns),
                          rss=int(rss), stop=stop, phases=phases)), flush=True)
