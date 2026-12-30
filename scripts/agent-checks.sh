#!/usr/bin/env bash
# Every script-level check of CI's `agent-scripts` job: shellcheck, the tooling's unit tests, the
# research helpers' tests and table checks, measurement provenance and the comparand driver
# profiles. The workflow calls this script and so does scripts/preflight, so the list exists once.
#
#   bash scripts/agent-checks.sh          run every check; one PASS / FAIL / NOT RUN line each
#   bash scripts/agent-checks.sh --list   print the commands, run nothing
#
# A failing check does not stop the run: its output is printed and the rest still run.
# Exit status, three outcomes (CLAUDE.md §0):
#   0  every check ran and passed
#   1  at least one check failed
#   2  none failed, but at least one could not be run (a missing tool). Never a pass.
#
# The suite needs Linux (GNU coreutils, bash 4, /proc); on macOS run it through
# `scripts/preflight --docker`.
set -uo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.." || exit 2

list=false
case "${1:-}" in
    --list) list=true ;;
    "") ;;
    *) echo "usage: scripts/agent-checks.sh [--list]" >&2; exit 64 ;;
esac

passed=0
failed=0
not_run=0
log=
if [[ "$list" == false ]]; then
    log="$(mktemp "${TMPDIR:-/tmp}/zb-agent-checks.XXXXXX")" || exit 2
    trap 'rm -f "$log"' EXIT
fi

check() {
    if [[ "$list" == true ]]; then
        printf '%s\n' "$*"
        return 0
    fi
    if ! command -v "$1" >/dev/null 2>&1 && [[ "$(type -t "$1")" != function ]]; then
        printf 'NOT RUN  %s  (%s is not installed)\n' "$*" "$1"
        not_run=$((not_run + 1))
        return 0
    fi
    local start=$SECONDS rc=0
    "$@" >"$log" 2>&1 || rc=$?
    if [[ $rc -eq 0 ]]; then
        printf 'PASS     %s  (%ss)\n' "$*" "$((SECONDS - start))"
        passed=$((passed + 1))
    else
        printf 'FAIL     %s  (exit %s, %ss)\n' "$*" "$rc" "$((SECONDS - start))"
        sed 's/^/    | /' "$log"
        failed=$((failed + 1))
    fi
}

# `regenerates <committed file> <command...>`: the command's stdout is the committed file.
regenerates() {
    local committed="$1"
    shift
    "$@" | diff -u "$committed" -
}

unit_tests() {
    check python3 -m unittest discover -s "$1" -p 'test_*.py'
}

# Globs, so a new script is checked without anyone adding it here.
check shellcheck -S warning \
    scripts/*.sh scripts/preflight scripts/fetch-eprint scripts/release-notes scripts/test/*.sh \
    scripts/agent/*.sh scripts/agent/test/*.sh .githooks/pre-push \
    tools/*.sh tools/test/*.sh tools/external/*.sh tools/external/smoke/*.sh

# Every `*-test.sh` and `*-test.py` under these directories runs here unless something else
# already runs it, so a new test needs no edit to this file.
for t in scripts/agent/test/*-test.sh scripts/test/*-test.sh tools/test/*-test.sh tools/test/*-test.py; do
    [[ -e "$t" ]] || continue
    # tools/test/bench-job-test.sh is the entry point for this one: it runs it after its own checks.
    [[ "$t" == tools/test/bench-job-test.py ]] && continue
    # A test a research set runs belongs to the nightly `Research artifacts` job; most replay
    # committed records beside a cargo build of the same set.
    grep -Eq "^[[:space:]]*(bash|python3) $t\$" tools/ci-research.sh && continue
    case "$t" in
        *.py) check python3 "$t" ;;
        *) check bash "$t" ;;
    esac
done

# Helper tests that live beside their research records, with the tables they generate.
unit_tests bindings/sage/tests
unit_tests research/m29-baseline
unit_tests research/concurrent-calibration
unit_tests research/1180-aa-width
unit_tests research/m33-baseline
unit_tests research/m33-final
check python3 research/m33-final/summarize.py --check
unit_tests research/m33-qualification
unit_tests research/m34-qualification
unit_tests research/1009-feature-costs
check python3 research/1009-feature-costs/summarize.py --check
unit_tests research/1135-size-gated-workers
check python3 research/1135-size-gated-workers/study.py summarize --check
unit_tests research/m33-grobx-attribution
check python3 research/m33-grobx-attribution/summarize.py --check
unit_tests research/m33-msolve-attribution
check python3 research/m33-msolve-attribution/summarize.py --check
unit_tests research/m33-small-prime-experiments
check python3 research/m33-small-prime-experiments/summarize.py --check
unit_tests research/m33-wide-experiments
check python3 research/m33-wide-experiments/summarize.py --check
unit_tests research/m30-symbolic
unit_tests research/giac
check regenerates research/giac/table.md python3 research/giac/summary.py
unit_tests research/ntt-caller-gate
check regenerates research/ntt-caller-gate/table.md python3 research/ntt-caller-gate/summary.py
unit_tests research/transform-tree-gate
check regenerates research/transform-tree-gate/table.md python3 research/transform-tree-gate/estimate.py
unit_tests research/2002-groebner-jl-apply
check regenerates research/2002-groebner-jl-apply/laptop/summary.md \
    python3 research/2002-groebner-jl-apply/harness.py summarize research/2002-groebner-jl-apply/laptop/*.jsonl.gz
unit_tests research/2010-extension-field-compare
check regenerates research/2010-extension-field-compare/laptop/summary.md \
    python3 research/2010-extension-field-compare/run.py summarize research/2010-extension-field-compare/laptop/attempts.jsonl.gz

# These read the repository's own documents and manifests: a finding is a document, a driver
# `Cargo.toml`, a changelog fragment, a feature comment or a research note's header to fix, not
# a broken script (#335, #1173, #1710, #1711, #1712).
check bash tools/check-measurement-provenance.sh
check python3 tools/check-driver-profiles.py
check python3 tools/changelog.py check
check python3 tools/check-research-features.py
# The nightly research sets' Python, read and not run: a module deleted under them fails here (#2621).
check python3 tools/check-research-imports.py
check python3 tools/research-index.py --check

[[ "$list" == true ]] && exit 0
printf 'agent-checks: %s passed, %s failed, %s not run\n' "$passed" "$failed" "$not_run"
[[ $failed -eq 0 ]] || exit 1
[[ $not_run -eq 0 ]] || exit 2
exit 0
