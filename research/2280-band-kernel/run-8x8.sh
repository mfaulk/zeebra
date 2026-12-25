#!/usr/bin/env bash
# #2280: bilinear 8x8 at BabyBear, 32 workers, no flags, under one perf session, with the band probe saving sweeps.
set -uo pipefail
S=/buildcache/cargo-target/zeebra-2280/k-ae220
BIN=/buildcache/cargo-target/zeebra-2280/release/examples/m34_matrix
REC=/buildcache/bench-jobs/pinned/sha256/ee00d7f2cfbffbf70d7007301ba088dc48902c341a748db96f9ab5761412bc91/babybear__bilinear-8x8-s1.record.json
OUT=$S/${NAME:-run-8x8}; mkdir -p "$OUT/trace" "$OUT/tmp"
export TMPDIR=$OUT/tmp
[ -x "$BIN" ] || { echo "no binary"; exit 2; }
sha256sum "$BIN" "$REC" > "$OUT/sha256.txt"
export ZEEBRA_BAND_TRACE_DIR=$OUT/trace ZEEBRA_BAND_TRACE_MIN_COLUMNS=${MIN_COLUMNS:-100000} \
  ZEEBRA_BAND_TRACE_SWEEPS=${SWEEPS:-10} ZEEBRA_BAND_TRACE_PIVOT_BYTES=${PIVOT_BYTES:-3221225472}
echo "block ${ZEEBRA_BAND_BLOCK:-0}" > "$OUT/arm.txt"
date -u +%FT%TZ > "$OUT/started"
DEBUGINFOD_URLS='' ${PERF:-perf record -q -e cycles:u -F 199 -o $OUT/perf.data --} "$BIN" --catalog "$REC" --id bilinear-8x8-s1@babybear --workers 32 --task gb \
  --engine adaptive --wall-s 1500 --live-budget-mb 68720 --matrix-side 100000000 --conversion-mb 68720 \
  --conversion-dimension 40000 --memory-ceiling 68719476736 --stages ${EXTRA:-} > "$OUT/reply.json" 2> "$OUT/solver.stderr"
echo "solver rc $?"
date -u +%FT%TZ > "$OUT/ended"
if [ -e "$OUT/perf.data" ]; then
  DEBUGINFOD_URLS='' perf report -i "$OUT/perf.data" --no-children --sort symbol --stdio -F overhead,sample,sym 2>/dev/null \
    | grep '%' | head -25 | sed 's/  */ /g' | cut -c1-160 > "$OUT/top-symbols.txt"
  cat "$OUT/top-symbols.txt"
fi
python3 -I -c 'import json,sys; r=json.load(open(sys.argv[1])); print({k:r.get(k) for k in ("status","route","basis_sha256","call_ns","call_cpu_ns","call_peak_rss_bytes","band_rows")})' "$OUT/reply.json"
du -sh "$OUT/trace"; ls -la "$OUT/trace" | head -40
