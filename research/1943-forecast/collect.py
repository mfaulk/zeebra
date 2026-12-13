"""Run from the disposable work directory. Write one JSON line per forced arm."""
import json
import subprocess

FIELDS = ("ns rss degree selected rows columns entries live zero pending reducers reused "
          "leads pairs product chain gm koszul syzygy rewrite duplicate").split()
# Named attempt first. The second arm prices a restart on the same input and team.
PANEL = {
    "ellipsoid": ("f4", "sig"),
    "rp2": ("sig", "f4"),
    "rp3": ("sig", "f4"),
    "air": ("sig", "f4"),
    "bilinear": ("sig", "f4"),
    "noon": ("sig",),
    "minrank": ("sig",),
    "eco": ("sig",),
    "mq15": ("sig",),
}


def run(name, arm):
    seconds = 120
    budget = 8_000_000_000 if name == "eco" else 3_000_000_000
    command = ["target/release/examples/prefix", name, arm, "8", str(seconds), str(budget)]
    process = subprocess.run(command, text=True, capture_output=True, timeout=seconds + 120)
    if process.returncode:
        raise RuntimeError((name, arm, process.stderr[-1024:]))
    ns, rss, status = process.stdout.strip().split(maxsplit=2)
    cuts = []
    for line in process.stderr.splitlines():
        if line.startswith("cut "):
            values = list(map(int, line.split()[1:]))
            assert len(values) == len(FIELDS)
            cuts.append(dict(zip(FIELDS, values)))
    return dict(name=name, arm=arm, workers=8, budget=budget, seconds=seconds, ns=int(ns),
                columns=200_000 if arm == "f4" else 2_000_000,
                rss=int(rss), status=status, cuts=cuts)


if __name__ == "__main__":
    for name, arms in PANEL.items():
        for arm in arms:
            print(json.dumps(run(name, arm)), flush=True)
