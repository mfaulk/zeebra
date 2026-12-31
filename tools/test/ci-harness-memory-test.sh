#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
SCRIPT="$ROOT/tools/ci-harness-memory.sh"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
fail() {
    echo "FAIL: $*" >&2
    exit 1
}
meminfo() {
    printf 'MemTotal: 16000000 kB\nSwapTotal: %s kB\nSwapFree: %s kB\n' "$1" "$2" >"$work/meminfo"
}

# The command's exit status is the script's, and a clean build reports no swap and no warning.
meminfo 8388608 8388608
out="$(ZEEBRA_MEMINFO="$work/meminfo" GITHUB_STEP_SUMMARY="$work/summary" bash "$SCRIPT" -- true)" ||
    fail "true exited $?"
[[ "$out" == *"peak swap in use 0.00 GiB (#2167)"* ]] || fail "no swap line: $out"
[[ "$out" =~ peak\ RSS\ ([0-9]+\.[0-9]{2}\ GiB|unavailable), ]] || fail "malformed RSS: $out"
[[ "$out" != *"::warning::"* ]] || fail "warned on a clean build: $out"
grep -q "peak swap in use 0.00 GiB" "$work/summary" || fail "nothing in the step summary"
rc=0
ZEEBRA_MEMINFO="$work/meminfo" bash "$SCRIPT" -- false >/dev/null || rc=$?
((rc == 1)) || fail "false exited $rc, not 1"

# Swap that grows during the build past the threshold is reported and warned about.
meminfo 8388608 8388608
out="$(ZEEBRA_MEMINFO="$work/meminfo" ZEEBRA_HARNESS_SWAP_WARN_MIB=1024 bash "$SCRIPT" -- \
    bash -c "printf 'SwapTotal: 8388608 kB\nSwapFree: 5242880 kB\n' >'$work/meminfo'; sleep 2.5")"
[[ "$out" == *"peak swap in use 3.00 GiB"* ]] || fail "swap growth not read: $out"
[[ "$out" == *"::warning::"* ]] || fail "no warning past the threshold: $out"

# Swap already in use when the build starts is not counted against it.
meminfo 8388608 4194304
out="$(ZEEBRA_MEMINFO="$work/meminfo" bash "$SCRIPT" -- sleep 1.5)"
[[ "$out" == *"peak swap in use 0.00 GiB"* ]] || fail "counted swap from before the build: $out"

# A call without `--` and a command is a usage error, status 2.
rc=0
bash "$SCRIPT" true 2>/dev/null || rc=$?
((rc == 2)) || fail "usage exited $rc, not 2"
echo "ci-harness-memory-test: ok"
