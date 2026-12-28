#!/usr/bin/env bash
#
# Serialize benchmark runs on this machine, and record that they were serialized.
#
#   tools/benchlock.sh <owner-tag> <command> [args...]
#
# This workstation runs many agents at once, and its shared L3 and memory bandwidth mean two
# concurrent measurements contaminate each other. Every ratio in `docs/` was taken while nothing
# else ran; the log this script appends to is what makes that claim checkable after the fact, and
# what makes two figures taken weeks apart — the pre- and post-#161 revisions in
# `docs/research/graeffe-root-finding-findings.md` §4.4, say — comparable with each other.
#
# Three lines go to the log per invocation: QUEUED when the caller asks for the lock, START when it
# gets it, END with the exit status and **why the run ended**. Two records whose START..END windows
# overlap were not taken under this protocol, and the log says so. The command's exit status is
# passed through, so a failing measurement fails the caller.
#
# START and END also carry `load=`, the one-minute load average. This lock serializes benchmarks
# and not builds, so `cargo test --release` in another worktree runs straight through it; #318 was
# a figure that would not reproduce in the binary that produced it, and the ambient load is the
# thing that differed and that the log did not record. See `bl_load`.
#
#   ZEEBRA_BENCHLOCK_DIR   where the lock and the log live (default `$HOME/.zeebra`). It must be
#                          outside every worktree: a per-checkout lock serializes nothing, and a
#                          log that a branch switch can remove is not an audit trail.
#
# An END that cannot distinguish its own cause (#344). An `END status=0` used to be the only
# evidence that a measurement completed, and it could not carry that weight: a 1.5-hour Anemoi run
# was killed at 3 177 s of a 5 400 s budget when the shell that launched it was stopped, and the log
# recorded `END status=0 elapsed=3177s`. From the lock's side the measurement had simply finished.
# The only way to know otherwise was that the output file held eleven header lines and no stage
# table. That made **every** historical `END status=0` retroactively ambiguous, which matters
# because the §9 resource policy authorizes bounded runs precisely on the grounds that a budget stop
# is observable and attributable — and it cannot be, if a budget stop and an unrelated kill look the
# same in the log.
#
# So END names the cause, and `end=exited` rather than `status=0` is what asserts completion:
#
#   end=exited                   the command ran and returned on its own; status= is its status
#   end=budget                   status 124, GNU timeout's convention — a resource-attributed stop
#   end=signalled-child(NAME)    the command itself died of a signal; status= is 128+n
#   end=launcher-signal(NAME)    THE LOCK ITSELF was signalled. status= is forced to 128+n however
#                                the command exited, and `child=` keeps the command's own status
#                                visible. In the incident above the child reported 0, because an
#                                intermediate `bash run.sh` with no `set -e` exited on its own last
#                                command after the binary beneath it had died
#   launcher=gone                the process that launched this lock is no longer this process's
#                                parent, so the run outlived its launcher. A note and not a status
#                                override, because `setsid` reparents a run to init deliberately
#   end=aborted                  the END was written from the EXIT trap, so the lock never reached
#                                its own last line and never observed the command return. Always
#                                paired with `route=trap`, and never `end=exited`: on this path `$?`
#                                is 0 for a signal outside the trapped set, and reporting that as a
#                                completed run would be #344 again by a narrower route. `status=` is
#                                128 when `$?` was 0 — terminated by a signal of unknown number
#   route=trap                   the END was written from the EXIT trap rather than from the end of
#                                the script
#
# Two cases leave no END at all, both of them honestly:
#
#   * a signal that arrives while a caller is still **queued**. No START means no window was opened,
#     so nothing later can look like it overlapped; and
#   * `kill -9`. SIGKILL cannot be trapped, so nothing runs. The log then shows a START with no END,
#     which is an unterminated window — unhelpful, but it does not claim that a measurement
#     completed, and it is the one case no script can prevent.
#
# Companion hazards. The lock does not handle any of these, and each has cost a re-run:
#
#   * `CARGO_TARGET_DIR` per invocation, inside the caller's own worktree. The shared default is
#     keyed by package and profile rather than by checkout, so two worktrees overwrite each other's
#     `libzeebra.rlib` and an example links against a library built from other source. The symptom
#     is a missing export that is plainly present.
#   * `RUSTC_WRAPPER=""`. With sccache in the wrapper slot a stale rlib is served from the cache,
#     which is the same failure by another route.
#   * A private scratch directory per caller. Two callers' `tee run1.txt` collide, and a clobbered
#     `tee` is a silently wrong figure rather than a crash.
#   * `timeout --signal=INT --kill-after=60s` on anything long, and a budget-killed run reported as
#     a resource-limited result rather than as a measurement. A run killed while holding the lock
#     still releases it; one left running past its budget blocks every other agent.
#   * Never `pgrep -f` to find the binary you are watching. A script created and run through a
#     heredoc inside `bash -c` has its entire text in the wrapper's `/proc/<pid>/cmdline`, so
#     `pgrep -f` matches the wrapper on its own payload: it returns `comm=bash` pids for a job that
#     has not started and does not return the measured binary at all. A monitor reading those pids
#     reports queued work as running, and an RSS guard reading them sees a ~4 MB high-water mark
#     and silently never fires. Use `tools/rss-guard.sh`, which matches `comm` and confirms the
#     identity from cmdline, or capture the pid from `$!` when the launcher and the guard are the
#     same script.
#   * **Launch under `setsid`, so the run survives its launcher.** A backgrounded shell takes its
#     whole process tree with it when something stops it — the lock, `timeout`, `taskset` and the
#     measured binary are all its descendants — and an agent harness stopping a background task is
#     enough to do it. That is how 53 minutes of a serialized mutex, with three other agents queued
#     behind it, were spent on a run that then reported success (#344).
#
#         setsid nohup bash run.sh > log 2>&1 < /dev/null &
#
#     Confirm it took by checking that the session id differs from the launching shell's:
#     `ps -o pid=,sid= -p "$!"`. The lock does **not** call `setsid` itself: a detached run that
#     nobody can cancel is its own hazard, and that trade is worse than the one it would fix. What
#     the lock does instead is notice, and record `launcher=gone`.
#   * `.cargo/config.toml` is not inherited by a crate built outside this worktree (#352). A harness
#     crate elsewhere that depends on `zeebra` by path gets neither `-C target-cpu=x86-64-v3` nor
#     this repository's `release` (thin LTO, 16 units) or `release-fat` (fat LTO, 1 unit) profile,
#     because cargo resolves config from the invocation directory upward and profiles come from
#     the crate being built. This hazard has **no trigger to avoid**: `RUSTFLAGS` need never be set
#     for it to happen, the build succeeds, the tests pass and the numbers are self-consistent. It
#     was worth 2.80x on an order-1 458 determinant. Copy `.cargo/config.toml` and both profiles
#     into the harness crate; see docs/guide/development.md, "An out-of-tree measurement harness".
#
# So a real invocation looks like
#
#   tools/benchlock.sh agentD env CARGO_TARGET_DIR="$PWD/target" RUSTC_WRAPPER="" \
#     timeout --signal=INT --kill-after=60s 1200 \
#     taskset --cpu-list 8 ./target/release/examples/univariate_scaling koalabear budget=1.0
#
# CCD-scoped runs (#848). With `ZEEBRA_BENCHLOCK_CPUS=<cpulist>` set, the lock is no longer
# machine-wide: the run takes `benchlock.lock` **shared** plus one exclusive `benchlock.ccd<N>.lock`
# per L3 domain the list touches. On the 5995WX each CCD has its own L3, so two runs on disjoint
# CCDs share no cache, and an unscoped run still takes `benchlock.lock` exclusively and so excludes
# every scoped one. START records `lock=ccd:<ids> cpus=<list>` or `lock=exclusive`, so two
# overlapping windows in the log are legitimate exactly when both are scoped and name disjoint
# CCDs. Scoping changes what is locked, not where the command runs: `tools/bench-reserve.sh run`
# is what pins it to a reserved CCD and keeps other work off it.
#
# Lanes (#1338). The list may offer alternatives, `8-23|24-39`: the run takes the first whose CCD
# locks are all free, waiting while none is. The command reads the list it was granted from
# `ZEEBRA_BENCHLOCK_GRANTED`, which a single list also sets and an unscoped run clears; START
# records the granted list alone.
#
# Test seams, used by `tools/test/benchlock-test.sh` and not meant for callers:
# `ZEEBRA_BENCHLOCK_PROC` relocates `/proc`, `ZEEBRA_BENCHLOCK_SYS` relocates
# `/sys/devices/system/cpu`.

# Deliberately not `set -e`: the file is sourced by its tests, and the executed path checks the
# commands whose failure matters by hand rather than relying on an option that interacts badly with
# both functions and traps.
set -uo pipefail

# shellcheck source=cpu-context.sh
. "$(dirname "${BASH_SOURCE[0]}")/cpu-context.sh"

# The L3 domains (CCDs) a CPU list touches, ascending and once each. rc 64 on a malformed list,
# rc 2 when a CPU's topology cannot be read: taking fewer locks than the list needs is the failure
# this guards, so an unknown CPU is never skipped.
bl_ccds() { # <cpulist>
  local cpus c id ids=()
  cpus="$(ctx_expand_cpulist "$1")" || return 64
  for c in $cpus; do
    read -r id 2>/dev/null <"${ZEEBRA_BENCHLOCK_SYS:-/sys/devices/system/cpu}/cpu$c/cache/index3/id" || return 2
    case "$id" in '' | *[!0-9]*) return 2 ;; esac
    ids+=("$id")
  done
  printf '%s\n' "${ids[@]}" | sort -nu | paste -sd' '
}

# Take every CCD lock in the list without waiting, or none of them: a lane half-held while its
# other half is awaited would block a neighbour for nothing.
bl_try_ccds() { # <state-dir> <ccd ids, space separated>  ->  rc 0 all held, 1 none held
  local id fd held=()
  for id in $2; do
    if exec {fd}>"$1/benchlock.ccd$id.lock" && flock -n "$fd"; then
      held+=("$fd")
    else
      [ -z "${fd:-}" ] || exec {fd}>&-
      for fd in "${held[@]}"; do exec {fd}>&-; done
      return 1
    fi
  done
}

# ---------------------------------------------------------------------------------------------
# The pure half: what an END line says, and why.
# ---------------------------------------------------------------------------------------------

# The one-minute load average, for the START and END lines.
#
# This lock serializes *benchmarks*. It does not serialize builds, and `cargo test --release` from
# another agent's worktree is a build: several of them can be resident on every core while a
# measurement under this lock believes itself alone. That is what #318 turned out to be — an
# order-162 determinant figure that would not reproduce in the binary that produced it, because
# what differed between the two sessions was the ambient load and nothing in the log said so.
# Recording it does not serialize anything; it makes a figure checkable against the load it was
# taken under, which is the whole claim this log exists to support.
#
# The path is a parameter so the tests can read a synthetic one, and an unreadable or malformed
# `/proc/loadavg` renders `unknown` rather than a number nobody measured.
# shellcheck disable=SC2120  # the path argument is passed only by the tests, which source this file
bl_load() { # [loadavg-path]
  local path="${1:-/proc/loadavg}" first
  # Readability is checked before the redirection rather than after: a failed `<` is reported by
  # the shell itself and `2>/dev/null` on the `read` does not suppress it, so the lock would print
  # to stderr on a host without /proc.
  [ -r "$path" ] || { printf 'unknown'; return 0; }
  read -r first _ <"$path" || { printf 'unknown'; return 0; }
  case "$first" in
    '' | *[!0-9.]*) printf 'unknown' ;;
    *) printf '%s' "$first" ;;
  esac
}

# Named rather than numbered in the log, because a reader of an audit trail is asking "was this
# killed", and 143 does not say so.
bl_signal_name() { # <signum>
  case "$1" in
    1) printf 'HUP' ;;
    2) printf 'INT' ;;
    3) printf 'QUIT' ;;
    9) printf 'KILL' ;;
    10) printf 'USR1' ;;
    12) printf 'USR2' ;;
    14) printf 'ALRM' ;;
    15) printf 'TERM' ;;
    *) printf 'signal %s' "$1" ;;
  esac
}

# Why the run ended. The only place the classification lives.
#
# A signal to the lock outranks everything the command reported: if this process was signalled then
# the run did not complete, whatever exit status reached it through the wrappers in between.
bl_end_cause() { # <child-status> <signalled-signum-or-empty> <launcher-state> [route]
  if [ -n "$2" ]; then
    printf 'launcher-signal(%s)' "$(bl_signal_name "$2")"
    return 0
  fi
  # An END written from the EXIT trap cannot be `exited`, whatever `$?` happened to hold: by
  # definition the script did not reach its own last line, so it never observed the command return.
  # A signal outside the trapped set gets here, and reporting `status=0 end=exited` for one would be
  # #344 again by a narrower route.
  if [ "${4:-normal}" = trap ]; then
    printf 'aborted'
    return 0
  fi
  if [ "$1" = 124 ]; then
    printf 'budget'
    return 0
  fi
  case "$1" in
    '' | *[!0-9]*) printf 'exited'; return 0 ;;
  esac
  if [ "$1" -gt 128 ] && [ "$1" -le 255 ]; then
    printf 'signalled-child(%s)' "$(bl_signal_name "$(($1 - 128))")"
    return 0
  fi
  printf 'exited'
}

# The status to record and to exit with.
#
# The whole of #344 in one rule: a run whose lock was signalled is never recorded as 0. 128+n is the
# conventional encoding, so a reader who knows nothing about this script still sees a kill.
bl_end_status() { # <child-status> <signalled-signum-or-empty> <launcher-state> [route]
  if [ -n "$2" ]; then
    printf '%s' "$((128 + $2))"
    return 0
  fi
  # Aborted, and `$?` was 0. 128 is "terminated by a signal whose number is not known", which is
  # what this is; the one status it must not be is 0.
  if [ "${4:-normal}" = trap ] && [ "$1" = 0 ]; then
    printf '128'
    return 0
  fi
  printf '%s' "$1"
}

# The fields an END line carries, in the order a reader greps for them.
bl_end_fields() { # <child-status> <signalled-signum-or-empty> <launcher-state> [route]
  printf 'status=%s end=%s' \
    "$(bl_end_status "$1" "$2" "$3" "${4:-normal}")" "$(bl_end_cause "$1" "$2" "$3" "${4:-normal}")"
  # The command's own status, kept when the override has displaced it so nothing is lost.
  if [ -n "$2" ]; then
    printf ' child=%s' "$1"
  fi
  # The run outlived its launcher. Not a failure: `setsid` causes this on purpose, and using it is
  # the recommended discipline.
  if [ "$3" = changed ]; then
    printf ' launcher=gone'
  fi
  return 0
}

# This process's parent, from `/proc`. Returns 2 on a failed read rather than a plausible number,
# so an unreadable `/proc` cannot be mistaken for a launcher that is still there.
bl_ppid() {
  local stat
  read -r stat <"${ZEEBRA_BENCHLOCK_PROC:-/proc}/$$/stat" 2>/dev/null || return 2
  # Field 2 of `stat` is the command in parentheses and may itself contain spaces and parentheses,
  # so the fields are counted from after the last `)`: state, then ppid.
  stat="${stat##*) }"
  # shellcheck disable=SC2086  # deliberate word splitting, to index the fields
  set -- $stat
  [ "$#" -ge 2 ] || return 2
  printf '%s' "$2"
}

# ---------------------------------------------------------------------------------------------
# The imperative half. State is global rather than local to `bl_main`, because the EXIT trap runs
# after `bl_main` has returned and a local would be gone by then — leaving the trap to write an END
# from variables that no longer exist.
# ---------------------------------------------------------------------------------------------

BL_OWNER=""
BL_COMMAND_LINE=""
BL_LOG_FILE=""
BL_STARTED_AT=0
BL_ENDED=0
BL_SIGNALLED=""
BL_LAUNCH_PPID=""

# One `printf` per line to a file opened `O_APPEND`, so concurrent writers cannot interleave a line.
# The writers are not all holding the lock — a queued caller logs before it has one.
bl_note() { # <record> <detail>
  printf '%s  %-7s  %-14s  pid=%-7d  %s\n' \
    "$(date --iso-8601=seconds)" "$1" "$BL_OWNER" "$$" "$2" >>"$BL_LOG_FILE"
}

# shellcheck disable=SC2329  # invoked from the signal traps in bl_main
bl_on_signal() { # <signum>
  BL_SIGNALLED="$1"
}

# Whether the process that launched this run is still its parent. `unknown` when it cannot be
# determined, which is not the same claim as `same`.
bl_launcher_state() {
  local now
  [ -n "$BL_LAUNCH_PPID" ] || { printf 'unknown'; return 0; }
  now="$(bl_ppid)" || { printf 'unknown'; return 0; }
  if [ "$now" = "$BL_LAUNCH_PPID" ]; then printf 'same'; else printf 'changed'; fi
}

# An invocation that dies holding the lock must still leave an END, or the log would show an
# unterminated window and every later record would look like it overlapped. `route=trap` marks that
# this END came from here rather than from the end of the script, so the two are not the same claim.
# shellcheck disable=SC2329  # invoked from the EXIT trap in bl_main
bl_on_exit() {
  local status=$?
  if [ "$BL_ENDED" -eq 0 ] && [ "$BL_STARTED_AT" -ne 0 ]; then
    bl_note END "$(bl_end_fields "$status" "$BL_SIGNALLED" "$(bl_launcher_state)" trap) route=trap elapsed=$(($(date +%s) - BL_STARTED_AT))s $BL_COMMAND_LINE"
  fi
  return "$status"
}

bl_usage() {
  cat >&2 <<'USAGE'
usage: tools/benchlock.sh <owner-tag> <command> [args...]

Runs <command> under an exclusive machine-wide benchmark lock (or, with ZEEBRA_BENCHLOCK_CPUS set,
a lock on just the CCDs that CPU list touches), logging QUEUED / START / END
against <owner-tag> and exiting with the command's status. The END line names why the run ended;
`end=exited` and not `status=0` is what says a measurement completed.
USAGE
}

bl_main() {
  if [ "$#" -lt 2 ]; then
    bl_usage
    return 64
  fi

  BL_OWNER="$1"
  shift
  BL_COMMAND_LINE="$*"

  local state_dir="${ZEEBRA_BENCHLOCK_DIR:-$HOME/.zeebra}"
  mkdir -p "$state_dir" || {
    printf 'benchlock: cannot create %s\n' "$state_dir" >&2
    return 2
  }
  BL_LOG_FILE="$state_dir/benchlock.log"
  local lock_file="$state_dir/benchlock.lock"

  # Trapped rather than fatal, so a signal to this process leaves an honest END instead of killing
  # the lock before it can write one. Bash defers a trap until the foreground child returns, so the
  # handler runs between the command finishing and the END line being composed — which is exactly
  # where the knowledge that this process was signalled is needed.
  trap 'bl_on_signal 1' HUP
  trap 'bl_on_signal 2' INT
  trap 'bl_on_signal 3' QUIT
  trap 'bl_on_signal 15' TERM
  # Named too, so these are attributed rather than falling through to `end=aborted`. `KILL` cannot
  # be trapped, which is why the header says a `kill -9` leaves no END at all.
  trap 'bl_on_signal 10' USR1
  trap 'bl_on_signal 12' USR2
  trap 'bl_on_signal 14' ALRM
  trap bl_on_exit EXIT

  # Resolved before QUEUED, so a bad scope is refused rather than queued.
  local scope="${ZEEBRA_BENCHLOCK_CPUS:-}" ccds="" lock_desc=exclusive rc=0 lane lanes=() lane_ccds=()
  unset ZEEBRA_BENCHLOCK_GRANTED
  if [ -n "$scope" ]; then
    IFS='|' read -ra lanes <<<"$scope"
    for lane in "${lanes[@]}"; do
      ccds="$(bl_ccds "$lane")" || rc=$?
      if [ "$rc" -ne 0 ]; then
        printf 'benchlock: ZEEBRA_BENCHLOCK_CPUS=%s does not resolve to CCDs (rc %s)\n' "$scope" "$rc" >&2
        trap - EXIT
        return "$rc"
      fi
      lane_ccds+=("$ccds")
    done
  else
    # A reservation (`tools/bench-reserve.sh`) takes CPUs out of every other session's cpuset, so
    # a `taskset` onto them fails with "Invalid argument" and the rest of the box is carrying the
    # displaced builds. Neither is visible from here unless it is said (#848; #194 hit it blind).
    local reserved_file reserved
    reserved_file="${ZEEBRA_BENCH_RESERVE_STATE:-${XDG_RUNTIME_DIR:-/run/user/$(id -u)}/zeebra-bench-reserve}"
    reserved="$(sed -n 's/^bench=//p' "$reserved_file" 2>/dev/null)"
    if [ -n "$reserved" ]; then
      lock_desc="exclusive reserved=$reserved"
      printf 'benchlock: CPUs %s are reserved for benchmarks (tools/bench-reserve.sh status); this\n' "$reserved" >&2
      printf 'benchlock: session cannot pin to them. Measure there with tools/bench-reserve.sh run.\n' >&2
    fi
  fi

  exec 9>"$lock_file" || {
    printf 'benchlock: cannot open %s\n' "$lock_file" >&2
    return 2
  }

  local queued_at
  queued_at=$(date +%s)
  bl_note QUEUED "$BL_COMMAND_LINE"
  # Machine lock first, then CCD locks ascending: one global order, so no two waiters deadlock.
  if [ -n "$scope" ]; then flock -s 9; else flock 9; fi || {
    printf 'benchlock: did not acquire the lock\n' >&2
    return 2
  }
  local id fd
  if [ "${#lanes[@]}" -eq 1 ]; then
    for id in ${lane_ccds[0]}; do
      exec {fd}>"$state_dir/benchlock.ccd$id.lock" && flock "$fd" || {
        printf 'benchlock: did not acquire the CCD %s lock\n' "$id" >&2
        return 2
      }
    done
    scope="${lanes[0]}" ccds="${lane_ccds[0]}"
  elif [ "${#lanes[@]}" -gt 1 ]; then
    # `flock` cannot wait on whichever of several locks frees first, so this polls. A signal while
    # still queued ends the wait with no START, as it does for a blocked single-lane waiter.
    local i granted=""
    while [ -z "$granted" ]; do
      for i in "${!lanes[@]}"; do
        if bl_try_ccds "$state_dir" "${lane_ccds[$i]}"; then granted="$i"; break; fi
      done
      [ -n "$granted" ] && break
      sleep "${ZEEBRA_BENCHLOCK_POLL:-2}"
      if [ -n "$BL_SIGNALLED" ]; then
        trap - EXIT
        return "$((128 + BL_SIGNALLED))"
      fi
    done
    scope="${lanes[$granted]}" ccds="${lane_ccds[$granted]}"
  fi
  if [ -n "$scope" ]; then
    lock_desc="ccd:${ccds// /,} cpus=$scope"
    export ZEEBRA_BENCHLOCK_GRANTED="$scope"
  fi

  BL_STARTED_AT=$(date +%s)
  # Captured at START and not before: `setsid nohup ... &` reparents the run to init immediately,
  # so a launcher read any earlier would be the one that was always going to go away.
  BL_LAUNCH_PPID="$(bl_ppid)" || BL_LAUNCH_PPID=""
  bl_note START "waited=$((BL_STARTED_AT - queued_at))s load=$(bl_load) lock=$lock_desc $BL_COMMAND_LINE"

  local child_status=0
  "$@" || child_status=$?

  BL_ENDED=1
  bl_note END "$(bl_end_fields "$child_status" "$BL_SIGNALLED" "$(bl_launcher_state)") elapsed=$(($(date +%s) - BL_STARTED_AT))s load=$(bl_load) $BL_COMMAND_LINE"
  return "$(bl_end_status "$child_status" "$BL_SIGNALLED" same)"
}

if [ "${BASH_SOURCE[0]}" = "${0}" ]; then
  bl_main "$@"
  exit $?
fi
