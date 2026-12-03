#!/usr/bin/env bash
# build-time.sh <label> <target-subdir> <cargo build args...>
#
# Times one `cargo build --timings` and appends a row to $ZB_ROOT/results.tsv: wall, user and
# system CPU, the largest resident set of any one process, and the 1-minute load before and after.
# The timing report is kept as $ZB_ROOT/logs/<label>.html.
#
#   ZB_ROOT   scratch root, on /buildcache (target directories, TMPDIR, logs, results.tsv)
#   SRC       the extracted tree to build (`git archive <commit> | tar -x`)
#   INCR      CARGO_INCREMENTAL for this build, default 0 (the shell's own value is ignored)
#   COLD=1    remove the target subdirectory first
#   GATE=n    wait, up to 30 minutes, for the 1-minute load to fall below n before starting
#   JOBS      cargo -j, default 24
#
# A tree outside ~/projects does not inherit the workstation's mold setting; put
# `[target.x86_64-unknown-linux-gnu] rustflags = ["-C", "link-arg=-fuse-ld=mold"]` in
# $ZB_ROOT/.cargo/config.toml and extract the tree under $ZB_ROOT.
set -u
ROOT="${ZB_ROOT:?set ZB_ROOT to a scratch directory on /buildcache}"
SRC="${SRC:?set SRC to the extracted tree}"
label="$1"; sub="$2"; shift 2
export CARGO_TARGET_DIR="$ROOT/$sub"
export RUSTC_WRAPPER=""
export TMPDIR="$ROOT/tmp"
export CARGO_INCREMENTAL="${INCR:-0}"
mkdir -p "$TMPDIR" "$ROOT/logs"
if [ "${COLD:-0}" = 1 ]; then rm -rf "$CARGO_TARGET_DIR"; fi
cd "$SRC" || exit 2
if [ -n "${GATE:-}" ]; then
  for _ in $(seq 1 180); do
    awk -v g="$GATE" '{exit !($1 < g)}' /proc/loadavg && break
    sleep 10
  done
fi
load0="$(cut -d' ' -f1 /proc/loadavg)"
t0=$(date +%s.%N)
/usr/bin/time -v -o "$ROOT/logs/$label.time" cargo build -j"${JOBS:-24}" --timings "$@" >"$ROOT/logs/$label.log" 2>&1
rc=$?
t1=$(date +%s.%N)
load1="$(cut -d' ' -f1 /proc/loadavg)"
wall=$(echo "$t1 - $t0" | bc)
user=$(grep "User time" "$ROOT/logs/$label.time" | awk '{print $NF}')
sys=$(grep "System time" "$ROOT/logs/$label.time" | awk '{print $NF}')
rss=$(grep "Maximum resident" "$ROOT/logs/$label.time" | awk '{print $NF}')
html=$(find "$CARGO_TARGET_DIR/cargo-timings" -name 'cargo-timing-2*.html' -printf '%T@ %p\n' 2>/dev/null | sort -rn | head -1 | cut -d' ' -f2-)
[ -n "$html" ] && cp "$html" "$ROOT/logs/$label.html"
printf '%s\t%s\twall=%.1f\tuser=%s\tsys=%s\tmaxrss_kb=%s\tload=%s->%s\tincr=%s\trc=%s\t%s\n' \
  "$(date -Is)" "$label" "$wall" "$user" "$sys" "$rss" "$load0" "$load1" "$CARGO_INCREMENTAL" "$rc" "$*" | tee -a "$ROOT/results.tsv"
