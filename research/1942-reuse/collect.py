"""Run the instrumented binary once per fixture and keep no clocks."""
from pathlib import Path
import json
import subprocess
import sys

ROWS = {"poseidon2-air-chain-1@babybear": "height1",
        "poseidon2-air-chain-2@babybear": "height2",
        "katsura-11@m31": "controls"}


def collect(folder, name):
    binary = folder / "work/target/release/examples/m34_matrix"
    cmd = [binary, "--catalog", folder / ROWS[name], "--id", name, "--engine", "f4",
           "--workers", "1", "--task", "gb", "--wall-s", "900",
           "--matrix-side", "100000000", "--live-budget-mb", "68720"]
    reply = json.loads(subprocess.check_output(cmd, text=True, timeout=1000))
    return {key: reply[key] for key in ("id", "digest", "basis_sha256", "n", "reuse")}


if __name__ == "__main__":
    for name in ROWS:
        print(json.dumps(collect(Path(sys.argv[1]), name)), flush=True)
