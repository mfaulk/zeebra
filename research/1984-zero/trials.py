"""Alternate exact and screened solves. The shipping solver includes any exact retry."""
import json
import subprocess
import sys
from pathlib import Path

from summarize import eligible, iter_jsonl, totals

REPS = {"k2": 5, "k2s6": 5, "k3": 5, "g2": 5, "g3": 3}


def trial(work, name, seed, arm):
    p = subprocess.run(["target/release/examples/zero", name, arm, str(seed)],
                       cwd=work, text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError(p.stderr[-1200:])
    tag, ns, answer, check, basis, stages, hit, bound = p.stdout.split()
    assert tag == "solve"
    return dict(name=name, seed=seed, arm=arm, ns=int(ns), answer=answer,
                check_ns=int(check), basis_ns=int(basis), stages_ns=int(stages),
                hit=json.loads(hit), bound=float(bound))


if __name__ == "__main__":
    work = Path(sys.argv[1])
    selected = {r["name"] for r in iter_jsonl(sys.argv[2]) if eligible(*totals(r)[2:])}
    assert selected == set(REPS)
    for name in sys.argv[3:] or REPS:
        for i in range(REPS[name]):
            for arm in (("exact", "mc") if i % 2 == 0 else ("mc", "exact")):
                print(name, i, arm, file=sys.stderr, flush=True)
                print(json.dumps(trial(work, name, 1984 + i, arm)), flush=True)
