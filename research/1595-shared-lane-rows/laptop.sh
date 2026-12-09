#!/usr/bin/env bash
# From the repository root, pass the sigf4_held_bytes binary and a new output directory.
set -euo pipefail
held=${1:?provide sigf4_held_bytes built with research-sigf4}
output=${2:?provide a new output directory}
mkdir "$output"

for workers in 1 8; do
    for row in eco-13 eco-12 katsura-12; do
        for arm in default shared; do
            flags=()
            if [[ $arm == shared ]]; then
                flags+=(--shared-lane-reducers)
            fi
            "$held" --field m31 --row "$row" --workers "$workers" ${flags[@]+"${flags[@]}"} \
                > "$output/$row-$workers-$arm.json"
        done
    done
done

python3 - "$output" <<'PYTHON'
import json
from pathlib import Path
import sys

output = Path(sys.argv[1])
keys = (
    'basis_sha256', 'elements', 'basis_terms', 'batches', 'lane_batches',
    'coefficient_products', 'reducer_rows', 'targets', 'signature_basis_terms',
    'peak_pending', 'interreduction_nonzeros', 'interreduction_columns',
)
for path in sorted(output.glob('*-default.json')):
    candidate = path.with_name(path.name.removesuffix('-default.json') + '-shared.json')
    default, shared = (json.loads(record.read_text()) for record in (path, candidate))
    differences = [key for key in keys if default[key] != shared[key]]
    if differences:
        raise SystemExit(f'{path.name}: changed digest or counters: {differences}')
    print(default['row'], default['workers'], default['heap_peak_bytes'],
          shared['heap_peak_bytes'], round(shared['call_ns'] / default['call_ns'], 3))
PYTHON
