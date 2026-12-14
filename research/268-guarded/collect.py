"""Fresh processes, balanced orders, exact comparison of sorted polynomial terms."""
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROWS = ("cyclic-7@m31", "katsura-11@m31", "mq-dense-16-s16@m31")
ORDERS = tuple(itertools.permutations(("stock", "guard", "tiny")))


def run(folder, name, arm, answer):
    cmd = [folder / 'work/target/release/examples/m34_matrix', '--catalog', folder / 'controls',
           '--id', name, '--engine', 'f4', '--workers', '1', '--task', 'gb',
           '--wall-s', '900', '--live-budget-mb', '68720', '--matrix-side', '100000000']
    r = json.loads(subprocess.check_output(cmd, env=dict(os.environ, KEYS=arm, ANSWER=str(answer)),
                                           timeout=1000, text=True))
    if r["id"] != name:
        raise ValueError("wrong row")
    return {k: r[k] for k in ("id", "digest", "basis_sha256", "n", "peak", "words", "full")}


def collect(folder):
    with tempfile.TemporaryDirectory(dir=folder) as tmp:
        answer = Path(tmp) / "answer"
        for rep, order in enumerate(ORDERS):
            for name in ROWS:
                reference = None
                for arm in order:
                    row = run(folder, name, arm, answer)
                    data = answer.read_bytes()
                    answer.unlink()
                    if reference is None:
                        reference = data
                    if len(data) <= 8 or data != reference:
                        raise ValueError(f"basis mismatch on {name}, {arm}")
                    print(json.dumps(dict(row, arm=arm, rep=rep)), flush=True)


if __name__ == "__main__":
    collect(Path(sys.argv[1]).resolve())
