#!/usr/bin/env bash
# Builds the runtime arms: one extracted source tree, once per candidate profile.
#   build-arms.sh <source-dir> [jobs-per-profile]
# RP_ARM_IDS narrows the profiles and RP_ARM_SUFFIX (default `rt`) names the target directories,
# which is how the `#[inline]` arms are built from a second tree (`add-inline.py`).
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=research/1171-release-profile/profiles.sh
source "$HERE/profiles.sh"
SRC="$1"
JOBS="${2:-16}"
mkdir -p "$RP_ROOT/logs"
cd "$SRC"
read -r -a ARMS <<< "${RP_ARM_IDS:-${RP_IDS[*]}}"
SUFFIX="${RP_ARM_SUFFIX:-rt}"
for id in "${ARMS[@]}"; do
  (
    rp_env "$id" "$SUFFIX"
    rc=0
    cargo build --release --locked -j"$JOBS" "${RP_MOLD[@]}" --features research-sigf4 \
      --example sig_f4_study --example sparse_matvec_throughput \
      --bench field_arithmetic --bench sparse_linear_algebra --bench linear_algebra \
      > "$RP_ROOT/logs/$SUFFIX-$id.log" 2>&1 || rc=$?
    echo "$id rc=$rc" >> "$RP_ROOT/logs/$SUFFIX-done.txt"
  ) &
done
wait
