#!/bin/bash
# build_mac.sh <label> <tree> <target-dir>: one cold `--release --example m34_matrix` build on macOS.
#
# The tree is a `git worktree add --detach` of the commit. Appends wall, user and system CPU, the
# largest resident set and the 1-minute load before and after to $RESULTS (default results.tsv
# beside this script).
set -u
label="$1"; tree="$2"; target="$3"
results="${RESULTS:-$(cd "$(dirname "$0")" && pwd)/results.tsv}"
rm -rf "$target"
load0="$(sysctl -n vm.loadavg | awk '{print $2}')"
start=$(python3 -c 'import time; print(time.time())')
(cd "$tree" && CARGO_TARGET_DIR="$target" CARGO_INCREMENTAL=0 RUSTC_WRAPPER="" \
  /usr/bin/time -l cargo +1.99.1 build --release --example m34_matrix >"$target.log" 2>&1)
rc=$?
wall=$(python3 -c "import time; print(round(time.time() - $start, 1))")
load1="$(sysctl -n vm.loadavg | awk '{print $2}')"
user=$(awk '/ user /{print $3}' "$target.log")
sys=$(awk '/ sys$/{print $5}' "$target.log")
rss=$(awk '/maximum resident set size/{print $1}' "$target.log")
text=$(size -m "$target/release/examples/m34_matrix" 2>/dev/null | awk '/Section __text/{print $3}')
commit=$(git -C "$tree" rev-parse --short HEAD)
printf '%s\t%s\t%s\twall=%s\tuser=%s\tsys=%s\tmaxrss_bytes=%s\ttext_bytes=%s\tload=%s->%s\trc=%s\n' \
  "$(date -u +%FT%TZ)" "$label" "$commit" "$wall" "$user" "$sys" "$rss" "$text" "$load0" "$load1" "$rc" | tee -a "$results"
