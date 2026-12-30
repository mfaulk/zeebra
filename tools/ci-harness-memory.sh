#!/usr/bin/env bash
#
# Runs a build and reports the memory it took, for CI's lib test harness step (#2167).
#
#   tools/ci-harness-memory.sh -- cargo test --lib --no-run -j1
#
# The harness is one rustc near the hosted runner's 14.7 GiB available. Its resident peak alone
# cannot show growth there: once the build swaps, RSS stops rising with it. So this also samples
# the swap in use once a second, and the figure that grows is the peak swap above where the build
# started. Both go to stdout and to `$GITHUB_STEP_SUMMARY`, and a peak swap above
# `ZEEBRA_HARNESS_SWAP_WARN_MIB` (default 3072) is a `::warning::` annotation on the run.
#
# The exit status is the command's. `ZEEBRA_MEMINFO` replaces /proc/meminfo, for the test.
set -uo pipefail

if [[ "${1:-}" != "--" || $# -lt 2 ]]; then
    echo "usage: $0 -- COMMAND..." >&2
    exit 2
fi
shift

meminfo="${ZEEBRA_MEMINFO:-/proc/meminfo}"
warn_mib="${ZEEBRA_HARNESS_SWAP_WARN_MIB:-3072}"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT

swap_used_kib() {
    awk '/^SwapTotal:/ { t = $2 } /^SwapFree:/ { f = $2 } END { print (t - f) + 0 }' "$meminfo"
}

start="$(swap_used_kib)"
echo 0 >"$scratch/swap"
(
    peak=0
    while :; do
        used=$(($(swap_used_kib) - start))
        if ((used > peak)); then
            peak=$used
            echo "$peak" >"$scratch/swap"
        fi
        sleep 1
    done
) &
sampler=$!

if [[ -x /usr/bin/time ]]; then
    /usr/bin/time -v -o "$scratch/time" "$@"
    status=$?
else
    "$@"
    status=$?
fi
kill "$sampler" 2>/dev/null
wait "$sampler" 2>/dev/null

rss_kib="$(awk '/Maximum resident set size/ { print $NF }' "$scratch/time" 2>/dev/null)"
swap_kib="$(cat "$scratch/swap")"
gib() { awk -v k="$1" 'BEGIN { printf "%.2f GiB", k / 1048576 }'; }
rss="unavailable"
if [[ -n "$rss_kib" ]]; then
    rss="$(gib "$rss_kib")"
fi
line="Harness build: largest process peak RSS $rss, peak swap in use $(gib "$swap_kib") (#2167)"
echo "$line"
if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
    echo "$line" >>"$GITHUB_STEP_SUMMARY"
fi
if ((swap_kib > warn_mib * 1024)); then
    echo "::warning::The lib test harness build swapped $(gib "$swap_kib"), past" \
        "${warn_mib} MiB: it has outgrown the runner's memory again (#2167," \
        "docs/guide/development.md)."
fi
exit "$status"
