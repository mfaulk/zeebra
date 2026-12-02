#!/usr/bin/env bash
# grobx's peak at the call's return on M37's memory rows (development split), three runs each,
# with the #1476 driver. Memory does not depend on load, so this needs no reservation.
set -euo pipefail
T=/buildcache/cargo-target/zeebra-1476
IN=/buildcache/cargo-target/zeebra-1424/inputs
out=/buildcache/cargo-target/zeebra-1424/grobx-call-peak.jsonl
: > "$out"
for field in m31 w59; do
  for row in eco-13 gen-chandrasekhar-h-12 gen-chandrasekhar-h-13 katsura-12; do
    d="$IN/$field/$row"
    python3 -c "import json; r=json.load(open('$d/grobx.json')); r['digest_only']=True; json.dump(r,open('$T/tmp/mem.json','w'))"
    for rep in 0 1 2; do
      /usr/bin/time -f '%M' -o $T/tmp/mem.rss $T/release/grobx-driver $T/tmp/mem.json > $T/tmp/mem.out
      python3 -c "
import json
r=json.loads(open('$T/tmp/mem.out').read().splitlines()[-1])
print(json.dumps(dict(id='$row@$field',rep=$rep,call_peak_rss_bytes=r['call_peak_rss_bytes'],kernel_peak_rss_bytes=r['kernel_peak_rss_bytes'],process_kib=int(open('$T/tmp/mem.rss').read()),solve_ns=r['solve_ns'],basis_reduced_v1=r['basis_reduced_v1'],stopped=r['stopped'])))" >> "$out"
    done
  done
done
wc -l "$out"
