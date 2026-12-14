"""Run both binaries on identical catalogs. Retain counts and digests only."""
import json
from pathlib import Path
import subprocess
import sys

CONTROLS = ("cyclic-7@m31", "katsura-11@m31", "mq-dense-12-s12@m31", "mq-dense-16-s16@m31")
ROWS = dict.fromkeys(CONTROLS, "controls")
ROWS.update({f"poseidon2-air-chain-{h}@babybear": f"height{h}" for h in range(1, 5)})
WIDTHS = ("input", "constructed", "lcm", "product", "output")


def run(binary, folder, name):
    command = [binary, "--catalog", folder / ROWS[name], "--id", name, "--engine", "f4",
               "--task", "gb", "--workers", "1", "--live-budget-mb", "68720",
               "--matrix-side", "100000000", "--wall-s", "900"]
    reply = json.loads(subprocess.check_output(command, text=True, timeout=1000))
    return {key: reply[key] for key in ("id", "digest", "basis_sha256", "n", *WIDTHS)}


def collect(folder, name):
    def binary(arm):
        return folder / arm / "target/release/examples/m34_matrix"

    probe = run(binary("work"), folder, name)
    control = run(binary("baseline"), folder, name)
    for key in ("id", "digest", "basis_sha256", "n", "input", "output"):
        if probe[key] != control[key]:
            raise ValueError(f"{name}: {key} mismatch")
    for key in ("constructed", "lcm", "product"):
        if any(control[key]) or not all(probe[key]):
            raise ValueError(f"{name}: invalid {key} counters")
    return dict(probe, reference=control["basis_sha256"])


if __name__ == "__main__":
    for row in sys.argv[2:] or ROWS:
        print(json.dumps(collect(Path(sys.argv[1]), row)), flush=True)
