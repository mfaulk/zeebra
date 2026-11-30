#!/usr/bin/env bash
# The M36 five-score session: package A's at Z0 (#1321) and package I's at ZF (#1328).
#
#   session.sh STEP...      steps: probe plain r-5 certified r-3 long comparands score
#
# Environment (all required unless a default is shown):
#   W            work directory on /buildcache holding catalog.json and inputs/
#   ZEEBRA       m34_matrix built from the Z0 archive with --profile release-fat
#   Z0           the Z0 commit
#   GROBX        stock grobx driver;  GATED  the #1332 gated driver;  PATCH  its identity digest
#   MODE         publication (default) or dev
#   SPLIT        development (default) or untouched;  ISSUE  1321 (default)
#   LONG         the comma-separated rows of the `long` step: the timed arms once each
#   COMPARANDS   the split the comparands step reads (default: SPLIT);  COMPARAND_REPS (3)
#   MSOLVE_ONLY  set to leave Groebner.jl out of the comparands step
#   AGENT        the claim id (scripts/agent/zb-claim.sh id)
#
# Each step writes $W/<step>.json, submits and runs it, and extracts $W/<step>.jsonl.gz. A step
# whose run does not finish (exit 3: publication mode refused; 4: cancelled) stops the session.
# The caller reserves the bench CCDs first and releases them after (tools/bench-reserve.sh).
set -euo pipefail
: "${W:?}" "${ZEEBRA:?}" "${Z0:?}" "${GROBX:?}" "${GATED:?}" "${PATCH:?}" "${AGENT:?}"
MODE=${MODE:-publication}
SPLIT=${SPLIT:-development}
ISSUE=${ISSUE:-1321}
S=research/m36-scoreboard/scoreboard.py
PANEL=research/1333-m36-panel/panel.json
JOBS=${ZEEBRA_BENCH_JOBS:-/buildcache/bench-jobs}

manifest() { # job [extra...]
  local job=$1 out=$2
  shift 2
  python3 "$S" manifest --panel "$PANEL" --inputs "$W/inputs" --job "$job" --split "$SPLIT" \
    --zeebra "$ZEEBRA" --zeebra-commit "$Z0" --probabilistic "--engine mc" \
    --grobx "$GROBX" --grobx-gated "$GATED" --gated-patch "$PATCH" \
    --mode "$MODE" --issue "$ISSUE" --agent "$AGENT" "$@" >"$W/$out.json"
}

run() { # job
  local job=$1 id rc=0
  id=$(tools/bench-job submit "$W/$job.json" | tail -1)
  echo "$job $id $MODE $(date --iso-8601=seconds)" >>"$W/jobs.txt"
  tools/bench-job run "$id" >"$W/$job.log" 2>&1 || rc=$?
  python3 "$S" extract --job-dir "$JOBS/$id" --inputs "$W/inputs" --out "$W/$job.jsonl.gz"
  echo "$job $id rc=$rc"
  [ "$rc" -eq 0 ]
}

for step in "$@"; do
  case $step in
  probe)
    manifest probe probe
    run probe
    # The certified arm's deadlines come from the probe's times.
    python3 "$S" inputs --panel "$PANEL" --catalog "$W/catalog.json" --out "$W/inputs" \
      --times "$W/probe.jsonl.gz"
    ;;
  plain | certified)
    manifest "$step" "$step"
    run "$step"
    ;;
  r-5 | r-3)
    # The plain job's times class the rows the probe's exact arm did not finish.
    times=("$W/probe.jsonl.gz")
    [ -f "$W/plain.jsonl.gz" ] && times+=("$W/plain.jsonl.gz")
    manifest "$step" "$step" --times "${times[@]}"
    run "$step"
    ;;
  long)
    manifest extend long --reps 1 --rows "${LONG:?}"
    run long
    ;;
  comparands)
    # msolve reads the 31-bit rows only, all of them development rows; MSOLVE_ONLY=1 leaves
    # Groebner.jl out so that read does not repeat it on every development row.
    extra=(--reps "${COMPARAND_REPS:-3}")
    out=comparands-msolve
    if [ -z "${MSOLVE_ONLY:-}" ]; then
      extra+=(--groebner-jl "$W/inputs/groebner-jl.sh")
      out=comparands
    fi
    SPLIT=${COMPARANDS:-$SPLIT} manifest comparands "$out" "${extra[@]}"
    run "$out"
    ;;
  score)
    files=()
    for job in r-5 r-3 long certified; do
      [ -f "$W/$job.jsonl.gz" ] && files+=("$W/$job.jsonl.gz")
    done
    python3 "$S" score --panel "$PANEL" --split "$SPLIT" "${files[@]}" >"$W/score.md"
    ;;
  *)
    echo "unknown step $step" >&2
    exit 64
    ;;
  esac
done
