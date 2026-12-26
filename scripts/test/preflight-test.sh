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

# The quiet gate (#2442), over a copy of the script in a stub checkout: `tools/bench-job
# quiet-needed` is asked before every compiling step, and only its exit 1 lets one start.
if [[ "$(uname -s)" == Linux ]]; then
    scratch="$(mktemp -d "${TMPDIR:-/tmp}/zb-preflight-test.XXXXXX")"
    trap 'rm -rf "$scratch"' EXIT
    stub="$scratch/checkout"
    mkdir -p "$stub/scripts" "$stub/tools" "$scratch/bin" "$scratch/home" "$scratch/target"
    cp "$PREFLIGHT" "$stub/scripts/preflight"
    printf '#!/usr/bin/env bash\ncat >/dev/null\necho "rust=true docs=false comparand=false"\n' >"$stub/tools/ci-scope.sh"
    printf '#!/usr/bin/env bash\nexit 0\n' >"$stub/tools/check-agent-authorship.sh"
    printf '#!/usr/bin/env bash\necho checks >>"$ZB_TEST_LOG"\n' >"$stub/scripts/agent-checks.sh"
    printf '#!/usr/bin/env bash\necho "compile ci-lint" >>"$ZB_TEST_LOG"\n' >"$stub/scripts/ci-lint.sh"
    printf '#!/usr/bin/env bash\necho "compile cargo" >>"$ZB_TEST_LOG"\n' >"$scratch/bin/cargo"
    # The stub queue: `busy` and `failed` hold; `busy-once` is busy for the first ask only.
    cat >"$stub/tools/bench-job" <<'EOF'
#!/usr/bin/env bash
[[ "$1" == quiet-needed ]] || exit 64
echo ask >>"$ZB_TEST_LOG"
case "$FAKE_QUEUE" in
    busy) echo 'cbe0317103c4 running'; echo 'whole-box a window is open'; exit 0 ;;
    busy-once)
        [[ -e "$ZB_TEST_LOG.asked" ]] && exit 1
        : >"$ZB_TEST_LOG.asked"; echo 'cbe0317103c4 running'; exit 0 ;;
    empty) exit 1 ;;
    failed) echo 'bench-job: the jobs root is unreadable' >&2; exit 2 ;;
esac
EOF
    chmod +x "$stub/scripts/ci-lint.sh" "$stub/tools/bench-job" "$scratch/bin/cargo"

    # `gate <queue> <flags>`: runs the stub checkout's preflight; leaves $gate_rc, $gate_out, $gate_log.
    gate() {
        local queue="$1" flags="$2"
        gate_rc=0
        rm -f "$scratch/log" "$scratch/log.asked"
        : >"$scratch/log"
        # shellcheck disable=SC2086  # the flags are words
        gate_out="$(cd "$scratch" && FAKE_QUEUE="$queue" ZB_TEST_LOG="$scratch/log" HOME="$scratch/home" \
            PATH="$scratch/bin:$PATH" CARGO_TARGET_DIR="$scratch/target" ZB_PREFLIGHT_QUIET_POLL=0 \
            bash "$stub/scripts/preflight" $flags 2>&1)" || gate_rc=$?
        gate_log="$(cat "$scratch/log")"
    }

    # A quiet host: every compiling step runs, each after its own ask.
    gate empty ""
    [[ $gate_rc -eq 0 ]] || fail "quiet host: preflight exited $gate_rc: $gate_out"
    [[ "$(grep -c '^compile' <<<"$gate_log")" -eq 3 ]] || fail "quiet host: expected 3 compiling steps, log: $gate_log"
    [[ "$(grep -c '^ask' <<<"$gate_log")" -eq 3 ]] || fail "quiet host: expected an ask per compiling step, log: $gate_log"
    [[ "$(grep -m1 -n '^ask' <<<"$gate_log" | cut -d: -f1)" -lt "$(grep -m1 -n '^compile' <<<"$gate_log" | cut -d: -f1)" ]] \
        || fail "quiet host: a compile started before the first ask, log: $gate_log"
    checks=$((checks + 4))

    # A publication job or a window is live: nothing compiles, the list is printed, the checks
    # that need no compiler still run, and the exit is the NOT RUN status.
    gate busy ""
    [[ $gate_rc -eq 2 ]] || fail "busy host: preflight exited $gate_rc: $gate_out"
    if grep -q '^compile' <<<"$gate_log"; then fail "busy host: something compiled, log: $gate_log"; fi
    grep -q '^checks' <<<"$gate_log" || fail "busy host: the script suite did not run"
    [[ "$gate_out" == *"cbe0317103c4 running"* && "$gate_out" == *"whole-box a window is open"* ]] \
        || fail "busy host: the held jobs are not listed: $gate_out"
    [[ "$gate_out" == *"NOT RUN"*"--wait"* ]] || fail "busy host: no NOT RUN line naming --wait: $gate_out"
    checks=$((checks + 5))

    # --allow-skips does not forgive a held compile: the diff was not checked.
    gate busy "--allow-skips"
    [[ $gate_rc -eq 2 ]] || fail "busy host with --allow-skips: preflight exited $gate_rc: $gate_out"
    if grep -q '^compile' <<<"$gate_log"; then fail "busy host with --allow-skips: something compiled"; fi
    checks=$((checks + 2))

    # The read failed: that is not a quiet host. Nothing compiles and the failure is named.
    gate failed ""
    [[ $gate_rc -eq 2 ]] || fail "failed read: preflight exited $gate_rc: $gate_out"
    if grep -q '^compile' <<<"$gate_log"; then fail "failed read: something compiled, log: $gate_log"; fi
    [[ "$gate_out" == *"could not be read"*"exit 2"* ]] || fail "failed read: not reported as a failed read: $gate_out"
    [[ "$gate_out" == *"the jobs root is unreadable"* ]] || fail "failed read: the tool's message is lost: $gate_out"
    checks=$((checks + 4))

    # A missing tool is a failed read too, not a quiet host.
    mv "$stub/tools/bench-job" "$stub/tools/bench-job.away"
    gate empty ""
    [[ $gate_rc -eq 2 ]] || fail "missing bench-job: preflight exited $gate_rc: $gate_out"
    if grep -q '^compile' <<<"$gate_log"; then fail "missing bench-job: something compiled"; fi
    mv "$stub/tools/bench-job.away" "$stub/tools/bench-job"
    checks=$((checks + 2))

    # --wait holds the compile until the host is quiet, then runs everything.
    gate busy-once "--wait"
    [[ $gate_rc -eq 0 ]] || fail "--wait: preflight exited $gate_rc: $gate_out"
    [[ "$(grep -c '^compile' <<<"$gate_log")" -eq 3 ]] || fail "--wait: expected 3 compiling steps, log: $gate_log"
    [[ "$(grep -c '^ask' <<<"$gate_log")" -eq 4 ]] || fail "--wait: expected one repeated ask, log: $gate_log"
    [[ "$gate_out" == *"waiting"*"cbe0317103c4 running"* ]] || fail "--wait: did not say what it waits for: $gate_out"
    checks=$((checks + 4))

    # --wait does not wait out a failed read.
    gate failed "--wait"
    [[ $gate_rc -eq 2 ]] || fail "--wait over a failed read: preflight exited $gate_rc: $gate_out"
    if grep -q '^compile' <<<"$gate_log"; then fail "--wait over a failed read: something compiled"; fi
    checks=$((checks + 2))

    # --scripts-only plans no compile, so it does not ask.
    gate busy "--scripts-only"
    [[ $gate_rc -eq 0 ]] || fail "--scripts-only on a busy host: preflight exited $gate_rc: $gate_out"
    if grep -q '^ask' <<<"$gate_log"; then fail "--scripts-only asked the queue"; fi
    checks=$((checks + 2))
fi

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
