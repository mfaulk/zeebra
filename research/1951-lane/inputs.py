"""Regenerate M38 inputs without rewriting the archived digest file."""
import json
from pathlib import Path
import runpy
import sys

base = Path(__file__).resolve().parents[1] / '1566-m38-g'
panel = runpy.run_path(str(base / 'reads.py'))
import catalog

pins = json.loads((base / 'gf65521-digests.json').read_text())
records = []
for field, prime in [('gf65521', 65521), ('babybear', 2013265921)]:
    declared = dict(fields={field: dict(characteristic=str(prime))},
                    split=dict(untouched_support=[], untouched_rows=[]),
                    lineage_label='m38-g-gf65521 (#1566)')
    for regime, lineage, generator, name in panel['GF65521_ROWS']:
        if field == 'babybear' and regime not in ('R2', 'R3'):
            continue
        family = dict(regime=regime, lineage=lineage, generator=generator)
        record = catalog.record(declared, family, name, field, sys.argv[1])
        if field == 'gf65521' and record['normalized_input_digest'] != pins[name + '@' + field]['normalized_input_digest']:
            raise ValueError(name)
        records.append(record)
print(json.dumps(records))
