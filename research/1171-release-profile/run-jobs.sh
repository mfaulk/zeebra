#!/usr/bin/env bash
# Submits and runs the runtime jobs of #1171, one after another, inside an existing CCD
# reservation. Each `bench-job run` queues on the CCD lock behind whatever holds it.
#   run-jobs.sh <agent-id> <kind:reps>...       e.g. run-jobs.sh "$(scripts/agent/zb-claim.sh id)" f4:9 field:7
# RP_ARMS narrows the arms (default: every profile in job.py), RP_INSTANCES the instances;
# RP_TAG names the manifest files.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$HERE/../.." && pwd)"
# shellcheck source=research/1171-release-profile/profiles.sh
source "$HERE/profiles.sh"
AGENT="$1"
shift
mkdir -p "$RP_ROOT/manifests" "$RP_ROOT/run" "$RP_ROOT/criterion"
# Criterion writes its estimates under CRITERION_HOME; without it they land in whichever
# CARGO_TARGET_DIR the shell exports, which on this workstation is the owner's interactive one.
export CRITERION_HOME="$RP_ROOT/criterion" TMPDIR="$RP_ROOT/tmp"
unset CARGO_TARGET_DIR
cd "$RP_ROOT/run"
for spec in "$@"; do
  kind="${spec%%:*}"
  reps="${spec##*:}"
  manifest="$RP_ROOT/manifests/${RP_TAG:-job}-$kind.json"
  # shellcheck disable=SC2086
  python3 "$HERE/job.py" "$kind" "$manifest" --agent "$AGENT" --reps "$reps" ${RP_ARMS:+--arms $RP_ARMS} \
    ${RP_INSTANCES:+--instances $RP_INSTANCES}
  id="$("$REPO/tools/bench-job" submit "$manifest" | tail -1 | awk '{print $NF}')"
  echo "$(date -Is) $kind $id submitted" | tee -a "$RP_ROOT/run/jobs.txt"
  rc=0
  "$REPO/tools/bench-job" run "$id" > "/buildcache/bench-jobs/$id.log" 2>&1 || rc=$?
  echo "$(date -Is) $kind $id rc=$rc" | tee -a "$RP_ROOT/run/jobs.txt"
done
