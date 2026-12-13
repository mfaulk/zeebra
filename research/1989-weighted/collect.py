"""One separate matrix trace, then untraced calls under each key."""
import json
import os
import subprocess
import sys
from pathlib import Path

PANEL = ("sd-ellipsoid-2", "sd-ellipsoid-4", "sd-ellipsoid-m2",
         "chain-d2-n2", "chain-d2-n3", "chain-d3-n3", "chain-d3-n4",
         "chain-d3-n5", "chain-d4-n3", "chain-d4-n4", "chain-d4-n5",
         "chain-d5-n3", "chain-d5-n4", "mimc", "unit")


def run(work, name, key, trace):
    env = dict(os.environ)
    for flag, enabled in (("WEIGHTED_KEY", key == "weighted"), ("TRACE_MATRIX", trace)):
        env.pop(flag, None)
        if enabled:
            env[flag] = "1"
    result = subprocess.run(["target/release/examples/weighted", name], cwd=work, env=env,
                            capture_output=True, text=True, timeout=90)
    if result.returncode:
        raise RuntimeError(result.stderr[-1000:])
    digest, *counts = result.stdout.splitlines()
    matrices = [list(map(int, line.split()[1:])) for line in result.stderr.splitlines()
                if line.startswith("matrix ")]
    return dict(name=name, key=key, trace=trace, digest=digest, matrices=matrices,
                calls=[list(map(int, line.split())) for line in counts])


if __name__ == "__main__":
    for name in PANEL:
        for trace in (True, False):
            for key in ("total", "weighted"):
                print(json.dumps(run(Path(sys.argv[1]), name, key, trace)), flush=True)
