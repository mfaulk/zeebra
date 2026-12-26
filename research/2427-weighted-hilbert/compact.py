#!/usr/bin/env python3
"""Drop the polynomial texts from the study's output, leaving the counts: full.json -> stdout.

The texts are what `check_singular.py` reads, and they are 99.9% of the output's size. The
generator is seeded, so a fresh run reproduces them.
"""

import json
import sys

import records

for row in records.load(sys.argv[1]):
    del row["generators"]
    for arm in ("grevlex", "weighted"):
        del row[arm]["basis"]
    print(json.dumps(row, separators=(",", ":")))
