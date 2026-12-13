"""Stage two with the extended comparator. Rotate the first order across repetitions."""
import json
import os
import sys
from pathlib import Path

from collect import measure

PANEL = {"poseidon": (0, 20), "mimc": (0, 6, 7, 8)}
REPS = {"poseidon": 3, "mimc": 8}

if __name__ == "__main__":
    work = Path(sys.argv[1])
    for model, orders in PANEL.items():
        for rep in range(REPS[model]):
            start = rep % len(orders)
            for split in orders[start:] + orders[:start]:
                print(model, split, rep, file=sys.stderr, flush=True)
                row = measure(work, model, split, rep)
                if split == 0:
                    os.environ["REFERENCE_LEX"] = row["lex"]
                print(json.dumps(row), flush=True)
