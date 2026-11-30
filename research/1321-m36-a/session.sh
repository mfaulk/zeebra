#!/usr/bin/env bash
# #1321 (M36-A): the five-score session at Z0 on the development split.
#
#   session.sh STEP...      steps: probe plain r-5 certified r-3 comparands score
#
# Environment (all required unless a default is shown):
#   W            work directory on /buildcache holding catalog.json and inputs/
#   ZEEBRA       m34_matrix built from the Z0 archive with --profile release-fat
#   Z0           the Z0 commit
#   GROBX        stock grobx driver;  GATED  the #1332 gated driver;  PATCH  its identity digest
#   MODE         publication (default) or dev
#   AGENT        the claim id (scripts/agent/zb-claim.sh id)
#
# Each step writes $W/<step>.json, submits and runs it, and extracts $W/<step>.jsonl.gz. A step
# whose run does not finish (exit 3: publication mode refused; 4: cancelled) stops the session.
# The caller reserves the bench CCDs first and releases them after (tools/bench-reserve.sh).
set -euo pipefail
: "${W:?}" "${ZEEBRA:?}" "${Z0:?}" "${GROBX:?}" "${GATED:?}" "${PATCH:?}" "${AGENT:?}"
MODE=${MODE:-publication}
S=research/m36-scoreboard/scoreboard.py
PANEL=research/1333-m36-panel/panel.json
JOBS=${ZEEBRA_BENCH_JOBS:-/buildcache/bench-jobs}

manifest() { # job [extra...]
  local job=$1
  shift
  python3 "$S" manifest --panel "$PANEL" --inputs "$W/inputs" --job "$job" --split development \
    --zeebra "$ZEEBRA" --zeebra-commit "$Z0" --probabilistic "--engine mc" \
    --grobx "$GROBX" --grobx-gated "$GATED" --gated-patch "$PATCH" \
    --mode "$MODE" --issue 1321 --agent "$AGENT" "$@" >"$W/$job.json"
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
    manifest probe
    run probe
    # The certified arm's deadlines come from the probe's times.
    python3 "$S" inputs --panel "$PANEL" --catalog "$W/catalog.json" --out "$W/inputs" \
      --times "$W/probe.jsonl.gz"
    ;;
  plain | certified)
    manifest "$step"
    run "$step"
    ;;
  r-5 | r-3)
    # The plain job's times class the rows the probe's exact arm did not finish.
    manifest "$step" --times "$W/probe.jsonl.gz" "$W/plain.jsonl.gz"
    run "$step"
    ;;
  comparands)
    manifest comparands --groebner-jl "$W/inputs/groebner-jl.sh"
    run comparands
    ;;
  score)
    files=()
    for job in r-5 r-3 certified; do
      [ -f "$W/$job.jsonl.gz" ] && files+=("$W/$job.jsonl.gz")
    done
    python3 "$S" score --panel "$PANEL" --split development "${files[@]}" >"$W/score.md"
    ;;
  *)
    echo "unknown step $step" >&2
    exit 64
    ;;
  esac
done
