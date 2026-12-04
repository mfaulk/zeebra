#!/bin/bash
# build-pairs.sh <worktree> <out.tsv> <order...>   order items: full | narrow
# One cold `cargo build --release --example m34_matrix` per item, each into an emptied private
# target dir, timed with /usr/bin/time -l. Appends: label, wall_s, user_s, sys_s, max_rss_bytes,
# load_before, load_after, binary_bytes, commit. macOS: `time -l`, `sysctl vm.loadavg`, `stat -f`.
# Target dirs and logs go under $ZB_SCRATCH (the session scratch directory of #1574's read).
set -euo pipefail
wt="$1"; out="$2"; shift 2
base="${ZB_SCRATCH:-/private/tmp/claude-501/s/936431933629/scratchpad}"
mkdir -p "$base/1574"
cd "$wt"
commit="$(git rev-parse --short=12 HEAD)"
for label in "$@"; do
  case "$label" in
    full) features=research-sigf4 ;;
    narrow) features=research-sigf4,m34-narrow-shapes ;;
    *) echo "bad label $label" >&2; exit 2 ;;
  esac
  target="$base/target-1574-$label"
  rm -rf "$target"
  mkdir -p "$target/tmp"
  before="$(sysctl -n vm.loadavg | awk '{print $2}')"
  log="$base/1574/build-$label-$(date +%H%M%S).log"
  CARGO_TARGET_DIR="$target" TMPDIR="$target/tmp" RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 \
    /usr/bin/time -l cargo build --release --example m34_matrix --features "$features" >"$log" 2>&1
  after="$(sysctl -n vm.loadavg | awk '{print $2}')"
  wall="$(awk '/ real /{print $1}' "$log")"
  user="$(awk '/ real /{print $3}' "$log")"
  sys="$(awk '/ real /{print $5}' "$log")"
  rss="$(awk '/maximum resident set size/{print $1}' "$log")"
  size="$(stat -f %z "$target/release/examples/m34_matrix")"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$label" "$wall" "$user" "$sys" "$rss" "$before" "$after" "$size" "$commit" | tee -a "$out"
done
