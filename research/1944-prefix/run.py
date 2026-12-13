"""Run from the instrumented copy, one process per arm."""
import json
import subprocess
import sys

FIELDS = ("ns rss degree selected rows columns entries live zero pending reducers reused "
          "leads pairs product chain gm koszul syzygy rewrite duplicate").split()
WIDE = ("poseidon", "noon", "minrank")
PANEL = [
    ("bilinear", "bilinear-6x6-s1-m14-d150", [1, 8]),
    ("bilinear", "bilinear-6x6-s1-m15-d100", [1, 8]),
    ("bilinear", "bilinear-6x6-s2-m18-d100", [1, 8]),
    ("ks", "ks-m8-n8-k4-r6-s1", [1, 8]),
    ("mq", "mq10", [4, 8]),
    ("katsura", "katsura", [4, 8]),
    ("spread", "cyclic", [1, 8]),
    ("spread", "reimer", [1, 8]),
    ("air", "air", [1, 8]),
    ("poseidon", "poseidon", [1, 8]),
    ("mq", "mq15", [8]),
    ("noon", "noon", [8]),
    ("minrank", "minrank", [8]),
]


def measure(family, name, workers, arm):
    limit = 45 if name in ("noon", "minrank") else 25
    process = subprocess.run(["target/release/examples/prefix", name, arm, str(workers),
                              str(limit)], capture_output=True, text=True, timeout=limit + 120)
    if process.returncode:
        raise RuntimeError((name, arm, process.stderr))
    wall, rss, status = process.stdout.strip().split(maxsplit=2)
    cuts = []
    for line in process.stderr.splitlines():
        if line.startswith("cut "):
            values = list(map(int, line.split()[1:]))
            assert len(values) == len(FIELDS)
            cuts.append(dict(zip(FIELDS, values)))
    assert len(cuts) <= 5
    return dict(family=family, name=name, workers=workers, arm=arm, limit=limit,
                wall=int(wall), peak=int(rss), status=status, cuts=cuts)


if __name__ == "__main__":
    for family, name, teams in PANEL:
        if "--wide" in sys.argv and name not in WIDE:
            continue
        for workers in teams:
            for arm in ("f4", "sig"):
                print(json.dumps(measure(family, name, workers, arm)), flush=True)
