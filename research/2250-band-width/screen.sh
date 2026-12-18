#!/usr/bin/env bash
# #2250: is the band's sparse AVX2 step bound by memory or by arithmetic? A development screen, not a
# publication read. It builds the lib tests once (release, private target directory) and runs the
# ignored `band_kernel_screen` once per arm under user-mode `perf stat` (perf_event_paranoid 2 allows
# counting a child's own user-mode events), pinned to CPUS, one CCD (8 cores sharing a 32 MiB L3).
#
# Retired with docs/research/2250-band-rows.md: the test it runs was last carried at dc7ea60f, so
# check that commit out to rerun it.
#
# Arms: degree 10's shape of 9x9 (384,973 columns, ~22,000 entries a pivot row, 5.7% dense; a band
# of 12.3 MB at four rows, 24.6 MB at eight) at widths 4 and 8, one thread and eight, plus width 4
# with the per-entry bounds check the step had before #2250; and a band small enough for L2 (8,192
# columns, 256 KiB at four rows, the same density) as the arithmetic-bound reference.
#
#   research/2250-band-width/screen.sh [CPUS] > research/2250-band-width/screen.txt
set -euo pipefail
cpus="${1:-40-47}"
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-2250/dev RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
export TMPDIR="$CARGO_TARGET_DIR/tmp"
mkdir -p "$TMPDIR"
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here/../.."
bin=$(cargo test --release --lib --no-run --message-format=json 2>/dev/null |
  python3 -I -c 'import json,sys
for l in sys.stdin:
    m = json.loads(l)
    if m.get("reason") == "compiler-artifact" and m.get("executable") and m["target"]["kind"] == ["lib"]:
        print(m["executable"])')
events=cycles:u,instructions:u,l1-dcache-load-misses:u,l2_cache_req_stat.ic_dc_miss_in_l2:u,ls_any_fills_from_sys.lcl_l2:u,ls_any_fills_from_sys.int_cache:u,ls_any_fills_from_sys.ext_cache_local:u,ls_any_fills_from_sys.mem_io_local:u
echo "commit $(git rev-parse HEAD), binary $(sha256sum "$bin" | cut -c1-12), cpus $cpus, $(date -u +%FT%TZ)"
echo "load before: $(cut -d' ' -f1-3 /proc/loadavg)"
for arm in 384973,4,1,22000,0 384973,8,1,22000,0 384973,4,8,22000,0 384973,8,8,22000,0 \
           384973,4,8,22000,1 384973,8,8,22000,1 8192,4,8,470,0 8192,8,8,470,0; do
  out=$(ZB_SCREEN=$arm perf stat -x, -e "$events" -o "$TMPDIR/stat.csv" \
    taskset -c "$cpus" "$bin" linalg::lane::band::tests::band_kernel_screen --ignored --exact \
    --nocapture --test-threads 1 2>&1 | grep -o 'screen columns.*')
  echo "$out"
  awk -F, '$1 ~ /^[0-9]+$/ { printf "  %s=%s", $3, $1 } END { print "" }' "$TMPDIR/stat.csv"
done
echo "load after: $(cut -d' ' -f1-3 /proc/loadavg)"
