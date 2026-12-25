#!/bin/bash
# One release row of docs/research/2358-runtime-ring-rfc.md §3: a cargo command under
# /usr/bin/time -l at six jobs.
#
#   SCRATCH=<a directory outside the worktree> release-row.sh LABEL cargo ARGS...
#
#   release-row.sh R1-lib cargo build --release --lib
#   release-row.sh R1-bin cargo build --release --bin zeebra
#   release-row.sh R2-lib cargo build --release --lib --features proto-ring-facade
#   release-row.sh R2-bin cargo build --release --bin zeebra --features proto-ring-facade
#   release-row.sh EXT cargo test --release --test proto_runtime_extension -- --nocapture
set -u
label="$1"; shift
export CARGO_TARGET_DIR="$SCRATCH/target" RUSTC_WRAPPER="" CARGO_BUILD_JOBS=6
out="$SCRATCH/$label.out"
/usr/bin/time -l "$@" > "$out" 2>&1; rc=$?
real=$(grep -E '^ +[0-9.]+ real' "$out" | awk '{print $1, $3, $5}')
rss=$(grep 'maximum resident set size' "$out" | awk '{print $1}')
echo "$label rc=$rc real/user/sys=$real maxrss_bytes=$rss load=$(sysctl -n vm.loadavg)" | tee -a "$SCRATCH/log.txt"
exit $rc
