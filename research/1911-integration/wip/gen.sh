#!/bin/bash
# gen.sh REPO JOB [extra plan.py args]: write the manifest of one job to $W/jobs/JOB.json
set -euo pipefail
W=/buildcache/cargo-target/zeebra-1911-i
cd "$1"; job="$2"; shift 2
mkdir -p "$W/jobs"
python3 research/1911-integration/plan.py "$job" --agent "$(scripts/agent/zb-claim.sh id)" --final "$W" \
  --commit 6c1e9ad320050b28d8c00c7682b6c6ad2376efe7 --heldout "$W/heldout-instances.json" "$@" > "$W/jobs/$job.json"
python3 -c "
import json; m=json.load(open('$W/jobs/$job.json'))
print('$job', m['mode'], len(m['instances']), 'rows', m['run']['repetitions'], 'reps', m['run']['limits']['aggregate_wall_seconds'], 's', m['run']['limits']['wall_seconds'])
for a in m['arms']: print('  ', a['name'], a['workers'], a.get('instances','all'), a['commit'][:8], a['sha256'][:8])
"
