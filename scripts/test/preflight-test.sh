#!/usr/bin/env bash
# The pure half of scripts/preflight: changed paths -> the plan, and the CARGO_TARGET_DIR guard.
# Needs neither cargo nor a network; runs under macOS bash 3.2 too.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
PREFLIGHT="$ROOT/scripts/preflight"
checks=0

fail() {
    echo "FAIL: $*" >&2
    exit 1
}

# `plan_for <flags> <path>...`: the --list output for those changed paths.
plan_for() {
    local flags="$1"
    shift
    # shellcheck disable=SC2086  # the flags are words
    printf '%s\0' "$@" | bash "$PREFLIGHT" --list --stdin $flags
}

runs() {
    local out="$1" cmd="$2"
    grep -Fxq "run: $cmd" <<<"$out" || fail "expected 'run: $cmd' in: $out"
    checks=$((checks + 1))
}

no_cargo_run() {
    local out="$1"
    if grep -E '^run: .*(cargo|ci-lint)' <<<"$out"; then fail "a cargo step is planned in: $out"; fi
    checks=$((checks + 1))
}

suggests() {
    local out="$1" cmd="$2"
    grep -Fxq "  $cmd" <<<"$out" || fail "expected the suggestion '$cmd' in: $out"
    checks=$((checks + 1))
}

lacks() {
    local out="$1" text="$2"
    if grep -Fq -- "$text" <<<"$out"; then fail "unexpected '$text' in: $out"; fi
    checks=$((checks + 1))
}

authorship="bash tools/check-agent-authorship.sh origin/main HEAD"
scripts="bash scripts/agent-checks.sh"
lint="scripts/ci-lint.sh fmt rustdoc clippy clippy-no-default"
tests="cargo nextest run --profile ci --tests"
doctest="cargo test --doc -j24 -- --test-threads=16"
optimized="cargo nextest run --profile ci --cargo-profile ci-release --tests"

# A research-only diff runs the two always-on checks and no cargo, as CI does for that row.
out="$(plan_for "" docs/research/notes.md research/competitive/CURATION.md CLAUDE.md)"
runs "$out" "$authorship"
runs "$out" "$scripts"
no_cargo_run "$out"
lacks "$out" "also run"

# A guide-only diff adds the doctests, rustdoc and the guide-inclusion test, not the test suite.
out="$(plan_for "" docs/guide/f4.md)"
runs "$out" "$scripts"
runs "$out" "scripts/ci-lint.sh fmt rustdoc"
runs "$out" "$doctest"
runs "$out" "cargo test --test documentation"
lacks "$out" "nextest"
lacks "$out" "clippy"

# A code diff runs lint, the debug tests and the doctests, and names the optimized suite.
out="$(plan_for "" src/linalg/dense/mod.rs)"
runs "$out" "$authorship"
runs "$out" "$scripts"
runs "$out" "$lint"
runs "$out" "$tests"
runs "$out" "$doctest"
suggests "$out" "$optimized"
suggests "$out" "bash tools/ci-research.sh <set>"
lacks "$out" "run: $optimized"
lacks "$out" "cargo bench"
lacks "$out" "equality_corpus"

# An engine change also names the Adaptive equality corpus and the comparand coverage assertion.
out="$(plan_for "" src/grobner/f4/mod.rs)"
grep -q 'equality_corpus::test_adaptive_equals_conventional' <<<"$out" || fail "no equality corpus in: $out"
grep -q 'ZEEBRA_REQUIRE_MSOLVE=1' <<<"$out" || fail "no comparand coverage assertion in: $out"
checks=$((checks + 2))

# A benchmark change names the smoke run.
out="$(plan_for "" benches/f4.rs)"
suggests "$out" "cargo bench --profile ci-release -- --test"

# A script diff is an unknown path to the classifier: script checks and the code row.
out="$(plan_for "" scripts/preflight tools/rss-guard.sh)"
runs "$out" "$scripts"
runs "$out" "$lint"
runs "$out" "$tests"
lacks "$out" "ci-research.sh default"

# A research record or the comparand tooling names the research sets that replay them.
out="$(plan_for "" research/competitive/results/history.json)"
suggests "$out" "bash tools/ci-research.sh default"
lacks "$out" "comparand-replay"
out="$(plan_for "" tools/external/proof_artifacts.py)"
suggests "$out" "bash tools/ci-research.sh comparand-replay"

# --full runs the suites it can name completely; the `<set>` placeholder stays a suggestion.
out="$(plan_for "--full" src/linalg/dense/mod.rs benches/f4.rs)"
runs "$out" "$optimized"
runs "$out" "cargo bench --profile ci-release -- --test"
suggests "$out" "bash tools/ci-research.sh <set>"
lacks "$out" "run: bash tools/ci-research.sh <set>"

# --scripts-only drops every cargo step, even for a code diff.
out="$(plan_for "--scripts-only" src/lib.rs)"
runs "$out" "$authorship"
runs "$out" "$scripts"
no_cargo_run "$out"
lacks "$out" "also run"

# --base reaches the authorship check.
out="$(plan_for "--base origin/release" src/lib.rs)"
runs "$out" "bash tools/check-agent-authorship.sh origin/release HEAD"

# Empty input is not a prose-only diff: the conservative code row, with every suite named.
out="$(bash "$PREFLIGHT" --list --stdin </dev/null)"
runs "$out" "$lint"
runs "$out" "$tests"
suggests "$out" "$optimized"
suggests "$out" "bash tools/ci-research.sh comparand-replay"

# Truncated (non-NUL-terminated) input after valid prose fails closed the same way.
out="$(printf 'docs/research/notes.md\0docs/research/more.md' | bash "$PREFLIGHT" --list --stdin)"
runs "$out" "$lint"
runs "$out" "$tests"
suggests "$out" "cargo bench --profile ci-release -- --test"

# NUL separation: a newline in a filename cannot smuggle source past the prose rule.
out="$(plan_for "" $'docs/research/note.md\nsrc/lib.rs')"
runs "$out" "$tests"

# The CARGO_TARGET_DIR guard: <dir> <checkout> <home> <os>.
guard() {
    local expected="$1" rc=0
    shift
    bash "$PREFLIGHT" --check-target-dir "$@" >/dev/null || rc=$?
    [[ $rc -eq $expected ]] || fail "target dir guard gave $rc, expected $expected, for: $*"
    checks=$((checks + 1))
}
guard 1 "" /home/u/zeebra /home/u Linux                                # unset
guard 1 target /home/u/zeebra /home/u Linux                            # relative
guard 1 /home/u/zeebra/target /home/u/zeebra /home/u Linux             # inside the checkout
guard 1 /home/u/zeebra /home/u/zeebra /home/u Linux                    # the checkout itself
guard 1 /home/u/.cache/target /work/zeebra /home/u Linux               # under $HOME on Linux
guard 0 /buildcache/cargo-target/zeebra-1713 /home/u/zeebra /home/u Linux
guard 0 /home/user2/target /work/zeebra /home/u Linux                  # a prefix is not a parent
guard 0 /Users/u/scratch/target /Users/u/zeebra /Users/u Darwin        # $HOME is allowed on macOS
guard 1 /Users/u/zeebra/target-x /Users/u/zeebra /Users/u Darwin       # the checkout is not
reason="$(bash "$PREFLIGHT" --check-target-dir "" /w /h Linux || true)"
[[ "$reason" == *"CARGO_TARGET_DIR is unset"* ]] || fail "no reason for an unset target dir: $reason"
checks=$((checks + 1))

# An unknown flag is a usage error, not a run.
rc=0
bash "$PREFLIGHT" --no-such-flag >/dev/null 2>&1 || rc=$?
[[ $rc -eq 64 ]] || fail "unknown flag exited $rc"
checks=$((checks + 1))

# scripts/agent-checks.sh --list: the suite CI's agent-scripts job runs. Every test script is run
# there, by a research set, or by its wrapper; none is orphaned.
listed="$(bash "$ROOT/scripts/agent-checks.sh" --list)"
for t in "$ROOT"/scripts/agent/test/*-test.sh "$ROOT"/scripts/test/*-test.sh \
    "$ROOT"/tools/test/*-test.sh "$ROOT"/tools/test/*-test.py; do
    rel="${t#"$ROOT"/}"
    grep -Fq " $rel" <<<"$listed" && continue
    grep -Eq "^[[:space:]]*(bash|python3) $rel\$" "$ROOT/tools/ci-research.sh" && continue
    [[ "$rel" == tools/test/bench-job-test.py ]] && grep -q 'bench-job-test.py' "$ROOT/tools/test/bench-job-test.sh" && continue
    fail "$rel is run by neither scripts/agent-checks.sh nor tools/ci-research.sh"
done
checks=$((checks + 1))
for want in "bash scripts/test/preflight-test.sh" "bash tools/test/ci-scope-test.sh" \
    "python3 tools/test/records-inventory-test.py" "bash tools/check-measurement-provenance.sh" \
    "python3 tools/check-driver-profiles.py" "python3 -m unittest discover -s research/giac -p test_*.py"; do
    grep -Fxq "$want" <<<"$listed" || fail "agent-checks.sh --list lacks: $want"
    checks=$((checks + 1))
done
grep -q '^shellcheck -S warning .*scripts/preflight' <<<"$listed" || fail "shellcheck does not cover scripts/preflight"
if grep -Eq 'tools/test/(wide-corpus|bench-job)-test\.py' <<<"$listed"; then
    fail "agent-checks.sh runs a test that a research set or a wrapper already runs"
fi
checks=$((checks + 2))

echo "preflight: $checks checks passed"
