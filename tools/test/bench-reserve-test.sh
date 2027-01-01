#!/usr/bin/env bash
# Unit tests for tools/bench-reserve.sh, over a synthetic /sys and cgroup tree.
#
# systemctl is replaced by fake scripts that record its calls. What is tested is the arithmetic
# that decides which CPUs are fenced, which runners a reservation stops and restarts, and the
# reading of state that decides whether a reservation is real — a status that reported "reserved" over an unfenced CCD
# would publish contaminated figures as clean ones.
set -uo pipefail

SCRIPT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)/bench-reserve.sh"
# shellcheck source=../bench-reserve.sh
. "$SCRIPT"

pass=0 fail=0

check() { # <label> <expected> <actual>
  if [ "$2" = "$3" ]; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    printf 'FAIL  %s\n  expected: %q\n  actual:   %q\n' "$1" "$2" "$3" >&2
  fi
}

check_rc() { # <label> <expected-rc> <actual-rc>
  if [ "$2" -eq "$3" ]; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    printf 'FAIL  %s\n  expected rc: %s\n  actual rc:   %s\n' "$1" "$2" "$3" >&2
  fi
}

ROOT="$(mktemp -d)"
trap 'rm -rf "$ROOT"' EXIT
SYS="$ROOT/sys"
export ZEEBRA_BENCH_RESERVE_SYS="$SYS"

# Three CCDs of two cores each, SMT siblings offset by 6: CCD n = cores 2n,2n+1 and 2n+6,2n+7.
printf '0-11\n' >"$ROOT/online"
mkdir -p "$SYS" && cp "$ROOT/online" "$SYS/online"
for c in $(seq 0 11); do
  mkdir -p "$SYS/cpu$c/cache/index3"
  echo $(((c % 6) / 2)) >"$SYS/cpu$c/cache/index3/id"
done

# --- br_compress -----------------------------------------------------------

# Consecutive ids collapse to ranges, singletons stay single.
check "compress: ranges and singletons" "0-2,5,7-8" "$(br_compress 0 1 2 5 7 8)"
# Input order and duplicates do not matter.
check "compress: unsorted with duplicates" "3-4,9" "$(br_compress 9 4 3 4)"

# --- br_plan ---------------------------------------------------------------

# Reserving one CCD fences its cores and their SMT siblings, and leaves everything else.
check "plan: one CCD takes its siblings too" "bench=2-3,8-9 rest=0-1,4-7,10-11" "$(br_plan 1 | paste -sd' ')"
# Two CCDs given in any order and separator give the same plan.
check "plan: two CCDs, order-independent" "$(br_plan 1,2 | paste -sd' ')" "$(br_plan '2 1' | paste -sd' ')"
# A CCD that does not exist is refused rather than reserving nothing.
br_plan 7 >/dev/null 2>&1
check_rc "plan: an absent CCD is rc 64" 64 $?
# Reserving every CCD would leave the rest of the box nowhere to run.
br_plan 0,1,2 >/dev/null 2>&1
check_rc "plan: reserving every CCD is rc 64" 64 $?
# Unreadable topology is a failed read, not an empty plan.
rm "$SYS/cpu4/cache/index3/id"
br_plan 1 >/dev/null 2>&1
check_rc "plan: unreadable topology is rc 2" 2 $?
echo 2 >"$SYS/cpu4/cache/index3/id"

# --- br_subset -------------------------------------------------------------

# A run's CPUs must lie inside the reservation.
br_subset 2-3 2-3,8-9
check_rc "subset: inside" 0 $?
br_subset 3-4 2-3,8-9
check_rc "subset: straddling the edge is not inside" 1 $?
br_subset 'q' 2-3
check_rc "subset: malformed is rc 64" 64 $?

# --- br_lanes (#1338) ------------------------------------------------------
#
# A lane is a CPU list moved, whole CCDs at a time, onto other reserved CCDs. With CCDs 1 and 2
# reserved here the bench is cores 2-5 and their siblings 8-11.

# A list inside one CCD has a second lane on the other reserved CCD.
check "lanes: one core moves to the other reserved CCD" "2 4" "$(br_lanes 2 2-5,8-11 | paste -sd' ')"
check "lanes: a whole CCD's cores move together" "2-3 4-5" "$(br_lanes 2-3 2-5,8-11 | paste -sd' ')"
# A list given on the second CCD finds the first: the list itself is always lane one.
check "lanes: the list itself comes first" "4-5 2-3" "$(br_lanes 4-5 2-5,8-11 | paste -sd' ')"
# SMT siblings move with their cores.
check "lanes: siblings move with their cores" "2,8 4,10" "$(br_lanes 2,8 2-5,8-11 | paste -sd' ')"
# A list that already spans every reserved CCD has nowhere else to go.
check "lanes: a list spanning the reservation is the only lane" "2-5" "$(br_lanes 2-5 2-5,8-11 | paste -sd' ')"
# Nor does any list when only its own CCD is reserved.
check "lanes: one reserved CCD is one lane" "2-3" "$(br_lanes 2-3 2-3,8-9 | paste -sd' ')"
# A core keeps its position within the CCD.
check "lanes: the second core of a CCD moves to a second core" "3 5" "$(br_lanes 3 2-5,8-11 | paste -sd' ')"
# With all three CCDs offered, a one-CCD list has three lanes.
check "lanes: one lane per CCD" "0-1 2-3 4-5" "$(br_lanes 0-1 0-11 | paste -sd' ')"
# A two-CCD list has no second lane among three CCDs: one shift shares CCD 1 with the list, and
# the next would put two cores on sibling threads of CCD 0.
check "lanes: lanes never share a CCD or change shape" "0-3" "$(br_lanes 0-3 0-11 | paste -sd' ')"
br_lanes 'q' 2-5 >/dev/null 2>&1
check_rc "lanes: a malformed list is rc 64" 64 $?
rm "$SYS/cpu4/cache/index3/id"
br_lanes 2 2-5,8-11 >/dev/null 2>&1
check_rc "lanes: unreadable topology is rc 2" 2 $?
echo 2 >"$SYS/cpu4/cache/index3/id"

# --- growing a reservation (#1338) -----------------------------------------

# Adding CCDs to a live reservation leaves every run inside it where it was.
br_may_replace 2-3,8-9 2-5,8-11
check_rc "grow: a superset may replace a reservation" 0 $?
# Dropping a CCD could strand a run on it, so that still needs a release.
br_may_replace 2-5,8-11 2-3,8-9
check_rc "grow: a subset may not" 1 $?
br_may_replace 2-3,8-9 4-5,10-11
check_rc "grow: nor may a disjoint plan" 1 $?

# --- br_classify -----------------------------------------------------------

# A state file whose rest list matches what app.slice actually gets is a real reservation.
check "classify: state and cgroup agree" reserved "$(br_classify 0-1,4-7,10-11 0-1,4-7,10-11 0-11)"
# The same set spelled differently still agrees.
check "classify: equal sets, different spelling" reserved "$(br_classify 0-1,4-7,10-11 0,1,4-7,10,11 0-11)"
# A state file over an unfenced cgroup is the dangerous case: report it, never "reserved".
check "classify: state but no fence" inconsistent "$(br_classify 0-1,4-7,10-11 0-11 0-11)"
# No state and the full machine available is released.
check "classify: no state, full machine" released "$(br_classify '' 0-11 0-11)"
# No state but a fence nobody recorded is also not a clean release.
check "classify: fence without state" inconsistent "$(br_classify '' 0-5 0-11)"

# --- br_delegated ----------------------------------------------------------

printf 'cpu io memory pids\n' >"$ROOT/controllers"
br_delegated "$ROOT/controllers"
check_rc "delegated: without cpuset" 1 $?
printf 'cpuset cpu io memory pids\n' >"$ROOT/controllers"
br_delegated "$ROOT/controllers"
check_rc "delegated: with cpuset" 0 $?
br_delegated "$ROOT/missing"
check_rc "delegated: unreadable is rc 2" 2 $?

# --- the whole box (#1729) -------------------------------------------------
#
# Taking every CCD is its own mode: the fenced slices are parked on one thread, and a release
# puts back whatever reservation the whole box replaced. systemctl is replaced by a script that
# writes the cpuset a slice would be given.

# The plan gives the bench every CPU and parks the rest on the last one.
check "whole box: every CPU, parked on the last" "bench=0-11 rest=11" "$(br_whole_box_plan | paste -sd' ')"
check "whole box: a named park" "bench=0-11 rest=6-7" "$(br_whole_box_plan 6-7 | paste -sd' ')"
# A park that is offline, malformed or the whole machine is refused.
br_whole_box_plan 40 >/dev/null 2>&1
check_rc "whole box: an offline park is rc 64" 64 $?
br_whole_box_plan q >/dev/null 2>&1
check_rc "whole box: a malformed park is rc 64" 64 $?
br_whole_box_plan 0-11 >/dev/null 2>&1
check_rc "whole box: parking on everything is rc 64" 64 $?
mv "$SYS/online" "$ROOT/online.away"
br_whole_box_plan >/dev/null 2>&1
check_rc "whole box: unreadable topology is rc 2" 2 $?
mv "$ROOT/online.away" "$SYS/online"

WB="$ROOT/wb"
mkdir -p "$WB/cg/app.slice"
printf 'cpuset cpu io memory pids\n' >"$WB/cg/cgroup.controllers"
cat >"$WB/systemctl" <<'FAKE'
#!/bin/sh
# systemctl --user set-property --runtime <slice> AllowedCPUs=<list>
echo "$4 $5" >>"$WB_LOG"
# A unit named vanishing-* exits between discovery and the call: its cgroup goes, and the call fails.
case "$4" in vanishing-*) rmdir "$ZEEBRA_BENCH_RESERVE_CGROUP/$4"; exit 1 ;; esac
[ "$4" = app.slice ] || exit 0
list="${5#AllowedCPUs=}"
[ -n "$list" ] || list="$(cat "$ZEEBRA_BENCH_RESERVE_SYS/online")"
echo "$list" >"$ZEEBRA_BENCH_RESERVE_CGROUP/app.slice/cpuset.cpus.effective"
FAKE
chmod +x "$WB/systemctl"
export WB_LOG="$WB/log" ZEEBRA_BENCH_RESERVE_CGROUP="$WB/cg" ZEEBRA_BENCH_RESERVE_STATE="$WB/state" \
  ZEEBRA_BENCH_RESERVE_SYSTEMCTL="$WB/systemctl"

# A plain reservation of every CCD is still refused, and changes nothing.
br_reserve 0,1,2 >/dev/null 2>&1
check_rc "whole box: reserve with every CCD listed is rc 64" 64 $?
check "whole box: the refusal wrote no state" "" "$(cat "$WB/state" 2>/dev/null)"
# The explicit mode reserves, and status verifies it against the kernel's cpuset.
check "whole box: reserved and verified" "status=reserved mode=whole-box ccds=all bench=0-11 rest=11 app.slice=11" \
  "$(br_reserve --whole-box)"
br_status --quiet
check_rc "whole box: status is reserved" 0 $?
check "whole box: the bench slice got every CPU" "zbbench.slice AllowedCPUs=0-11" "$(head -1 "$WB/log")"
# Asking again, or for the default CCDs, leaves the whole box standing.
br_reserve --whole-box >/dev/null
br_reserve 1 >/dev/null
check "whole box: a narrower reserve does not shrink it" "whole-box" "$(br_state_get mode)"
# Release with nothing before it releases everything.
br_release >/dev/null
check_rc "whole box: release" 0 $?
br_status --quiet
check_rc "whole box: status is released" 1 $?
# Over a standing reservation, the whole box remembers it and release puts it back.
br_reserve 1 >/dev/null
br_reserve --whole-box >/dev/null
check "whole box: remembers the reservation it replaced" "1" "$(br_state_get prior)"
check "whole box: release restores it" "status=reserved ccds=1 bench=2-3,8-9 rest=0-1,4-7,10-11 app.slice=0-1,4-7,10-11" \
  "$(br_release)"
br_release >/dev/null
br_status --quiet
check_rc "whole box: the restored reservation releases as usual" 1 $?
# A cpuset that does not match the plan is not a reservation.
br_reserve --whole-box >/dev/null
echo 0-11 >"$WB/cg/app.slice/cpuset.cpus.effective"
br_status --quiet
check_rc "whole box: an unenforced whole box is rc 2" 2 $?
rm -f "$WB/state"

# --- sibling units of the fenced slices (#2780) ----------------------------
#
# The tmux server and every agent it starts live in a transient tmux-spawn-*.scope beside the
# slices, so the fence has to cover it. init.scope is the user manager itself, and the bench and
# attempt slices are where the measured runs go: those three stay untouched.
mkdir -p "$WB/cg/tmux-spawn-x.scope" "$WB/cg/init.scope" "$WB/cg/zbbench.slice" "$WB/cg/zbattempt.slice" \
  "$WB/cg/user.slice"
fenced_lines() { grep -E "^($1) " "$WB_LOG" | paste -sd' '; }
: >"$WB_LOG"
br_reserve 1 >/dev/null 2>&1
# A reservation fences a tmux-spawned scope to the rest of the box.
check "siblings: reserve fences a tmux scope" "tmux-spawn-x.scope AllowedCPUs=0-1,4-7,10-11" \
  "$(fenced_lines 'tmux-spawn-x\.scope')"
# It fences any other unit directly under the user manager, such as rootless podman's user.slice.
check "siblings: reserve fences the nested user.slice" "user.slice AllowedCPUs=0-1,4-7,10-11" \
  "$(fenced_lines 'user\.slice')"
# The user manager itself and the attempt slice are never given a cpuset.
check "siblings: init.scope and zbattempt.slice are untouched" "" "$(fenced_lines 'init\.scope|zbattempt\.slice')"
# The bench slice is set once, to the bench, not fenced to the rest.
check "siblings: zbbench.slice gets only the bench" "zbbench.slice AllowedCPUs=2-3,8-9" "$(fenced_lines 'zbbench\.slice')"
# A release clears the same units, discovered again, and a scope that vanished before then is skipped.
: >"$WB_LOG"
rmdir "$WB/cg/user.slice"
br_release >/dev/null 2>&1
check_rc "siblings: release" 0 $?
check "siblings: release clears the tmux scope" "tmux-spawn-x.scope AllowedCPUs=" "$(fenced_lines 'tmux-spawn-x\.scope')"
check "siblings: release skips a vanished unit and leaves init.scope alone" "" \
  "$(fenced_lines 'user\.slice|init\.scope|zbattempt\.slice')"
# A scope that exits between discovery and the call fails neither reserve nor release.
mkdir -p "$WB/cg/vanishing-a.scope"
br_reserve 1 >/dev/null 2>&1
check_rc "siblings: reserve survives a scope exiting mid-call" 0 $?
mkdir -p "$WB/cg/vanishing-b.scope"
br_release >/dev/null 2>&1
check_rc "siblings: release survives a scope exiting mid-call" 0 $?
# A scope started after the reservation is not fenced; status names it but still verifies the
# reservation, since app.slice is what the verdict has always read.
br_reserve 1 >/dev/null 2>&1
mkdir -p "$WB/cg/late.scope"
echo 0-11 >"$WB/cg/late.scope/cpuset.cpus.effective"
echo 0-1,4-7,10-11 >"$WB/cg/tmux-spawn-x.scope/cpuset.cpus.effective"
case "$(br_status)" in
  "status=reserved "*" unfenced=late.scope") pass=$((pass + 1)) ;;
  *) fail=$((fail + 1)); echo "FAIL  siblings: status does not name the unfenced scope: $(br_status)" >&2 ;;
esac
br_status --quiet
check_rc "siblings: an unfenced scope leaves the verdict reserved" 0 $?
br_release >/dev/null 2>&1
rm -rf "$WB/cg/late.scope" "$WB/cg/tmux-spawn-x.scope/cpuset.cpus.effective"
# The whole box parks a tmux scope with the slices.
: >"$WB_LOG"
br_reserve --whole-box >/dev/null 2>&1
check "siblings: the whole box parks a tmux scope" "tmux-spawn-x.scope AllowedCPUs=11" "$(fenced_lines 'tmux-spawn-x\.scope')"
br_release >/dev/null 2>&1
rmdir "$WB/cg/tmux-spawn-x.scope" "$WB/cg/init.scope" "$WB/cg/zbbench.slice" "$WB/cg/zbattempt.slice"
rm -f "$WB/state"

# --- runners (#2225) -------------------------------------------------------

# A reservation stops the idle runner units and release starts them again. systemctl is a script
# that lists $RN/units, logs stop and start, and refuses to start a unit named in $RN/nostart.
RN="$ROOT/rn"
mkdir -p "$RN/proc/40" "$RN/proc/41" "$WB/cg/app.slice/github-runner-a-1.service" \
  "$WB/cg/app.slice/github-runner-b-1.service/job" "$WB/cg/app.slice/github-runner-b-2.service"
echo Runner.Listener >"$RN/proc/40/comm"
echo Runner.Worker >"$RN/proc/41/comm"
echo 40 >"$WB/cg/app.slice/github-runner-a-1.service/cgroup.procs"
echo 41 >"$WB/cg/app.slice/github-runner-b-1.service/job/cgroup.procs"
: >"$WB/cg/app.slice/github-runner-b-2.service/cgroup.procs"
printf '%s\n' 'github-runner-a-1.service loaded active running A' 'github-runner-b-1.service loaded active running B' \
  'github-runner-b-2.service loaded active running B' 'github-runner-gone.service loaded active running X' >"$RN/units"
: >"$RN/nostart"
cat >"$RN/systemctl" <<'FAKE'
#!/bin/sh
case "$2" in
  list-units) cat "$RN_DIR/units" ;;
  stop) echo "stop $3" >>"$RN_DIR/log" ;;
  start) grep -qx "$3" "$RN_DIR/nostart" && exit 1; echo "start $3" >>"$RN_DIR/log" ;;
  *) exec "$WB_DIR/systemctl" "$@" ;;
esac
FAKE
chmod +x "$RN/systemctl"
export RN_DIR="$RN" WB_DIR="$WB" ZEEBRA_CPU_CONTEXT_PROC="$RN/proc" ZEEBRA_BENCH_RESERVE_SYSTEMCTL="$RN/systemctl"

# A unit with a Runner.Worker anywhere in its cgroup is busy; one with none is idle.
br_runner_busy github-runner-b-1.service
check_rc "runners: a Runner.Worker in a child cgroup is busy" 0 $?
br_runner_busy github-runner-a-1.service
check_rc "runners: a listener alone is idle" 1 $?
# A unit whose cgroup cannot be found counts as busy, so nothing is stopped on a guess.
br_runner_busy github-runner-gone.service
check_rc "runners: an unfound cgroup is busy" 0 $?

# Reserving stops the idle units only, records them, and names the paused count in the status.
reserved="$(br_reserve 1 2>"$RN/err")"
check "runners: only idle units are stopped" "stop github-runner-a-1.service stop github-runner-b-2.service" \
  "$(paste -sd' ' "$RN/log")"
check "runners: the stopped units are recorded" "github-runner-a-1.service github-runner-b-2.service" \
  "$(paste -sd' ' "$WB/state.runners")"
case "$reserved" in *" runners_paused=2") pass=$((pass + 1)) ;; *) fail=$((fail + 1)); echo "FAIL  status lacks runners_paused: $reserved" >&2 ;; esac
case "$(cat "$RN/err")" in *"github-runner-b-1.service"*) pass=$((pass + 1)) ;; *) fail=$((fail + 1)); echo "FAIL  busy runner not named" >&2 ;; esac
# Once the busy runner's job ends, pause-runners stops it too, and records each unit once.
: >"$WB/cg/app.slice/github-runner-b-1.service/job/cgroup.procs"
sed -i '/gone/d' "$RN/units"
: >"$RN/log"
br_main pause-runners 2>/dev/null
check_rc "runners: pause-runners with none busy" 0 $?
check "runners: a unit is recorded once" 3 "$(wc -l <"$WB/state.runners")"
# A unit that will not start stays recorded after release, and the next release retries it.
echo github-runner-b-2.service >"$RN/nostart"
: >"$RN/log"
br_release >/dev/null 2>&1
check_rc "runners: release with a unit that will not start is rc 2" 2 $?
check "runners: the failed unit stays recorded" "github-runner-b-2.service" "$(cat "$WB/state.runners")"
br_status --quiet
check_rc "runners: the CPUs are released all the same" 1 $?
: >"$RN/nostart"
br_release >/dev/null 2>&1
check_rc "runners: a second release restarts it" 0 $?
check "runners: and clears the record" absent "$([ -e "$WB/state.runners" ] && echo present || echo absent)"
check "runners: every stopped unit was started" \
  "start github-runner-a-1.service start github-runner-b-1.service start github-runner-b-2.service" "$(paste -sd' ' "$RN/log")"
# pause-runners refuses without a reservation, and KEEP_RUNNERS leaves every runner running.
br_main pause-runners 2>/dev/null
check_rc "runners: pause-runners without a reservation is rc 2" 2 $?
: >"$RN/log"
ZEEBRA_BENCH_RESERVE_KEEP_RUNNERS=1 br_reserve 1 >/dev/null 2>&1
check "runners: KEEP_RUNNERS stops nothing" "" "$(cat "$RN/log")"
br_release >/dev/null 2>&1
rm -f "$WB/state"
unset ZEEBRA_BENCH_RESERVE_CGROUP ZEEBRA_BENCH_RESERVE_STATE ZEEBRA_BENCH_RESERVE_SYSTEMCTL ZEEBRA_CPU_CONTEXT_PROC

# --- the root step it prints -----------------------------------------------

# setup names the drop-in and the controller it adds; it never runs sudo itself.
case "$(br_setup_text)" in
  *"user@.service.d"*"Delegate=cpu cpuset io memory pids"*) pass=$((pass + 1)) ;;
  *) fail=$((fail + 1)); printf 'FAIL  setup text lost the drop-in\n' >&2 ;;
esac

# --- usage -----------------------------------------------------------------

bash "$SCRIPT" >/dev/null 2>&1
check_rc "usage: no subcommand is rc 64" 64 $?
bash "$SCRIPT" run owner >/dev/null 2>&1
check_rc "usage: run without a CPU list and command is rc 64" 64 $?

printf '\n%d passed, %d failed\n' "$pass" "$fail"
[ "$fail" -eq 0 ]
