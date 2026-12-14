#!/bin/bash
# queue.sh REPO JOB[:planarg...] ...: run jobs one after another; stop at the first that does not finish.
set -uo pipefail
S="$(dirname "$0")"; REPO="$1"; shift
for spec in "$@"; do
    job="${spec%%:*}"; extra=()
    [ "$spec" != "$job" ] && IFS=' ' read -r -a extra <<< "${spec#*:}"
    bash "$S/run-job.sh" "$REPO" "$job" "${extra[@]}" > "/buildcache/cargo-target/zeebra-1911-i/jobs/$job.out" 2>&1
    line="$(grep -E '^run rc=' "/buildcache/cargo-target/zeebra-1911-i/jobs/$job.out" || echo "no run: $(tail -1 /buildcache/cargo-target/zeebra-1911-i/jobs/$job.out)")"
    echo "$line :: $(tail -1 "/buildcache/cargo-target/zeebra-1911-i/jobs/$job.out")"
    case "$line" in "run rc=0 "*) ;; *) echo "queue stopped at $job"; exit 1 ;; esac
done
echo "queue done"
