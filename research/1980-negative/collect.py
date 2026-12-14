"""Alternate fresh processes for each complete point task."""
from pathlib import Path
import json
import subprocess
import sys

work = Path(sys.argv[1])
panel = json.loads((work / 'panel').read_text())
for rep in range(4):
    for case in panel:
        name = case['id']
        for arm in (['full', 'screen'] if rep % 2 == 0 else ['screen', 'full']):
            reply = subprocess.check_output([work / 'probe', name, arm], timeout=180)
            row = json.loads(reply)
            if row['name'] != name or row['fast'] != (arm == 'screen'):
                raise ValueError(name)
            print(json.dumps(dict(row, rep=rep, digest=case['normalized_input_digest'])), flush=True)
