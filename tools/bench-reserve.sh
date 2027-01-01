#!/usr/bin/env bash
#
# Fence whole CCDs off for benchmarks, so measurements can run beside builds (#848).
#
#   tools/bench-reserve.sh setup                       print the one-time root step
#   tools/bench-reserve.sh reserve [CCDS]              default CCDS=1,2 (CPUs 8-23 + siblings)
#   tools/bench-reserve.sh reserve --whole-box         every CCD; only `bench-job` runs this (#1729)
#   tools/bench-reserve.sh status                      rc 0 reserved, 1 released, 2 failed/inconsistent
#   tools/bench-reserve.sh run <owner> <cpulist> <command> [args...]
#   tools/bench-reserve.sh lanes <cpulist>             the placements `run` may choose between
#   tools/bench-reserve.sh release [--force]
#   tools/bench-reserve.sh pause-runners | resume-runners
#
# Whole box (#1729). `reserve` with a CCD list refuses a plan that leaves nothing for anyone else,
# so taking every CCD is its own mode. `reserve --whole-box` gives the bench slice every CPU and
# parks the fenced slices on one hardware thread, the last online CPU unless
# ZEEBRA_BENCH_RESERVE_PARK names another: a cpuset cannot be empty, and a shell has to stay
# alive to end the session. Nothing can build there. `bench-job` sets the park from a manifest's
# `run.park`, a whole CCD for the 56-worker arm (#1795); the last CPU is the sibling of the last
# core, which is why every 64-worker attempt is flagged (#1762). `release` puts back the reservation the
# whole box replaced, if there was one. `tools/bench-job` is the only caller: it reserves inside a
# declared window and releases on every exit (docs/guide/benchmarking.md, *Whole-box sessions*).
#
# The 5995WX's L3 is per CCD (8 x 32 MB), so a reserved CCD shares no cache with the rest of the
# box. `reserve` restricts the user manager's app/background/session slices to the other CCDs, and
# every other unit directly under the user manager but init.scope, zbbench.slice, zbattempt.slice:
# the tmux-spawn-*.scope every agent session runs in is one (#2780). A unit started after `reserve`
# is fenced by the next `reserve`; `status` names it as `unfenced=`. `run` launches the command in
# `zbbench.slice` pinned to <cpulist>, under a CCD-scoped `tools/benchlock.sh`
# (ZEEBRA_BENCHLOCK_CPUS), so runs on disjoint reserved CCDs may overlap while an unscoped benchlock
# run still excludes them all.
#
# Lanes (#1338). With ZEEBRA_BENCH_RESERVE_LANES=1, `run` treats <cpulist> as a shape and not a
# place: it offers benchlock every lane of the list (`br_lanes`) and pins the command to whichever
# was free, which the command reads from ZEEBRA_BENCHLOCK_GRANTED. There is a second lane only when
# the reservation holds the CCDs for one: `reserve 1,2,3,4` gives 8-23 the lane 24-39, and
# `reserve` may add CCDs to a live reservation without a release. The default stays CCDs 1-2: two
# benchmarks side by side share DRAM bandwidth, and #1107 has not cleared that for any figure.
#
# What a reservation does NOT fence: DRAM bandwidth and the Infinity Fabric, the package power
# budget (boost clock, #827), system.slice (daemons and every Docker container), login sessions
# (`session-N.scope`, where an SSH shell and all it starts live), which belong to the system
# manager and which this unprivileged script cannot move (#2225), the user manager's own
# init.scope, and zbattempt.slice, where a capped attempt from outside the bench slice runs.
#
# Runners (#2225). Self-hosted Actions runners are user services in app.slice, so they are fenced,
# but a job's `container:` runs under docker.service and is not. So `reserve` also stops every idle
# `github-runner-*` user unit, and `release` starts them again. A runner in the middle of a job is
# left alone: stopping it would cancel another repository's CI. The publication gate waits out its
# Runner.Worker and containers, and `pause-runners` (which `bench-job` calls before each
# publication attempt) stops it once it is idle. Each unit is written to `<state>.runners` before it
# is stopped, and `release` starts what that file lists and keeps any unit that failed to start, so
# a crash between the two, or a reservation released by `bench-job window sweep`, loses no runner.
# Logout and reboot start them anyway: the units are enabled. ZEEBRA_BENCH_RESERVE_KEEP_RUNNERS=1
# leaves the runners running.
# Which subjects survive that is a calibration result — see docs/guide/benchmarking.md — not an
# assumption. Reserve the CCDs a measurement's placement is defined on: M29 pins w workers to
# CPUs 8..8+w-1, which is why the default is CCDs 1-2.
#
# A reservation is shared state: it takes the CPUs out of every other session's cpuset, so their
# `taskset` onto them fails with "Invalid argument" (#194 hit this during the calibration). Reserve
# for a measurement session and release when it ends. Everything is --runtime: a reboot or logout
# also releases it, along with the state file in $XDG_RUNTIME_DIR.
#
# Test seams (tools/test/bench-reserve-test.sh): ZEEBRA_BENCH_RESERVE_SYS relocates
# /sys/devices/system/cpu, ZEEBRA_BENCH_RESERVE_CGROUP the user manager's cgroup,
# ZEEBRA_BENCH_RESERVE_STATE the state file, ZEEBRA_BENCH_RESERVE_SYSTEMCTL replaces systemctl, and
# ZEEBRA_CPU_CONTEXT_PROC relocates /proc for the Runner.Worker check.

set -uo pipefail

# shellcheck source=cpu-context.sh
. "$(dirname "${BASH_SOURCE[0]}")/cpu-context.sh"

BR_FENCED_SLICES="app.slice background.slice session.slice"
BR_BENCH_SLICE="zbbench.slice"
BR_ATTEMPT_SLICE="zbattempt.slice"
BR_RUNNER_UNITS="github-runner-*"

br_sys() { printf '%s' "${ZEEBRA_BENCH_RESERVE_SYS:-/sys/devices/system/cpu}"; }
br_cgroup() {
  local uid
  uid="$(id -u)"
  printf '%s' "${ZEEBRA_BENCH_RESERVE_CGROUP:-/sys/fs/cgroup/user.slice/user-$uid.slice/user@$uid.service}"
}
br_systemctl() { "${ZEEBRA_BENCH_RESERVE_SYSTEMCTL:-systemctl}" "$@"; }
br_state() { printf '%s' "${ZEEBRA_BENCH_RESERVE_STATE:-${XDG_RUNTIME_DIR:-/run/user/$(id -u)}/zeebra-bench-reserve}"; }

# ---------------------------------------------------------------------------------------------
# The pure half.
# ---------------------------------------------------------------------------------------------

br_compress() { ctx_compress_ids "$@"; } # <id>...  ->  canonical cpulist

br_same_set() { # <cpulist> <cpulist>  ->  rc 0 when equal as sets
  local a b
  a="$(ctx_expand_cpulist "$1")" || return 1
  b="$(ctx_expand_cpulist "$2")" || return 1
  # shellcheck disable=SC2086  # deliberate splitting into ids
  [ "$(br_compress $a)" = "$(br_compress $b)" ]
}

# Which CPUs a reservation of CCDS fences, as `bench=` and `rest=` lines. A CCD's SMT siblings
# share its L3 and so come with it. rc 64 for a CCD that does not exist or a plan leaving no rest,
# rc 2 when the topology cannot be read.
br_plan() { # <ccds, comma or space separated>
  local online cpus c id want bench=() rest=() wanted=" ${1//,/ } "
  online="$(ctx_read "$(br_sys)/online")" || return 2
  cpus="$(ctx_expand_cpulist "$online")" || return 2
  for want in $wanted; do
    case "$want" in *[!0-9]*) return 64 ;; esac
  done
  local seen=" "
  for c in $cpus; do
    id="$(ctx_read "$(br_sys)/cpu$c/cache/index3/id")" || return 2
    case "$id" in *[!0-9]*) return 2 ;; esac
    seen+="$id "
    if [[ "$wanted" == *" $id "* ]]; then bench+=("$c"); else rest+=("$c"); fi
  done
  for want in $wanted; do
    [[ "$seen" == *" $want "* ]] || { printf 'bench-reserve: no CCD %s\n' "$want" >&2; return 64; }
  done
  [ "${#rest[@]}" -gt 0 ] || { printf 'bench-reserve: that leaves no CPUs for anything else\n' >&2; return 64; }
  printf 'bench=%s\nrest=%s\n' "$(br_compress "${bench[@]}")" "$(br_compress "${rest[@]}")"
}

# The whole-box plan (#1729): every online CPU to the bench, and the fenced slices parked on
# <park>, by default the last online CPU. rc 64 for a park that is empty, not online or everything;
# rc 2 when the topology cannot be read.
br_whole_box_plan() { # [park-cpulist]
  local online cpus park last
  online="$(ctx_read "$(br_sys)/online")" || return 2
  cpus="$(ctx_expand_cpulist "$online")" || return 2
  [ -n "$cpus" ] || return 2
  last="${cpus##* }"
  park="${1:-$last}"
  park="$(ctx_expand_cpulist "$park")" || return 64
  [ -n "$park" ] || return 64
  # shellcheck disable=SC2086  # deliberate splitting into ids
  park="$(br_compress $park)"
  br_subset "$park" "$online" || { printf 'bench-reserve: park %s is not online\n' "$park" >&2; return 64; }
  if br_same_set "$park" "$online"; then
    printf 'bench-reserve: parking everything on every CPU is no reservation\n' >&2
    return 64
  fi
  # shellcheck disable=SC2086
  printf 'bench=%s\nrest=%s\n' "$(br_compress $cpus)" "$park"
}

br_subset() { # <inner-cpulist> <outer-cpulist>  ->  rc 0 inside, 1 not, 64 malformed
  local inner outer c
  inner="$(ctx_expand_cpulist "$1")" || return 64
  outer=" $(ctx_expand_cpulist "$2") " || return 64
  for c in $inner; do [[ "$outer" == *" $c "* ]] || return 1; done
}

# The lanes of a CPU list inside a reservation, one per line, the list itself first (#1338). A lane
# is the list shifted by whole CCDs onto other reserved CCDs: every CPU lands inside <bench>, on a
# CCD the same distance from its own in the direction of the shift, and no two lanes share a CCD. So 8-23 with CCDs 1-4 reserved
# has the lanes 8-23 and 24-39, and 8 alone has 8, 16, 24 and 32. rc 64 for a malformed list, rc 2
# when the topology cannot be read.
br_lanes() { # <cpulist> <bench-cpulist>
  local list bench online c d k step lo hi first n=0 ok delta moved ccds used
  local -A l3=() inbench=()
  list="$(ctx_expand_cpulist "$1")" || return 64
  bench="$(ctx_expand_cpulist "$2")" || return 64
  [ -n "$list" ] || return 64
  online="$(ctx_read "$(br_sys)/online")" || return 2
  online="$(ctx_expand_cpulist "$online")" || return 2
  for c in $online; do
    l3[$c]="$(ctx_read "$(br_sys)/cpu$c/cache/index3/id")" || return 2
    case "${l3[$c]}" in '' | *[!0-9]*) return 2 ;; esac
    n=$((n + 1))
  done
  for c in $bench; do inbench[$c]=1; done
  first="${list%% *}"
  [ -n "${l3[$first]:-}" ] || return 2
  # The step is the run of consecutive CPU numbers sharing the first CPU's L3: one CCD's cores.
  lo="$first" hi="$first"
  while [ "${l3[$((lo - 1))]:-}" = "${l3[$first]}" ]; do lo=$((lo - 1)); done
  while [ "${l3[$((hi + 1))]:-}" = "${l3[$first]}" ]; do hi=$((hi + 1)); done
  step=$((hi - lo + 1))
  used=" "
  for c in $list; do
    [ -n "${l3[$c]:-}" ] || return 2
    used+="${l3[$c]} "
  done
  # shellcheck disable=SC2086  # deliberate splitting into ids
  br_compress $list
  echo
  for k in $(seq 1 $((n / step))) $(seq -1 -1 $((-n / step))); do
    d=$((k * step)) ok=1 delta="" moved=() ccds=" "
    for c in $list; do
      [ -n "${inbench[$((c + d))]:-}" ] || { ok=0; break; }
      [ -z "$delta" ] && delta=$((l3[$((c + d))] - l3[$c]))
      [ $((l3[$((c + d))] - l3[$c])) -eq "$delta" ] || { ok=0; break; }
      # Up in CPU number must be up in CCD: otherwise the shift has crossed from cores onto the
      # sibling threads of a lower CCD, which is a different placement, not a lane.
      [ $((d * delta)) -gt 0 ] || { ok=0; break; }
      [[ "$used" == *" ${l3[$((c + d))]} "* ]] && { ok=0; break; }
      moved+=("$((c + d))") ccds+="${l3[$((c + d))]} "
    done
    [ "$ok" -eq 1 ] || continue
    used+="${ccds# }"
    br_compress "${moved[@]}"
    echo
  done
}

# Whether a new plan may replace a live reservation without a release: only by adding CCDs, which
# leaves every run already inside it on CPUs that stay reserved.
br_may_replace() { # <current-bench> <new-bench>
  br_subset "$1" "$2"
}

# Whether the recorded reservation is what the kernel is actually enforcing. Only `reserved` lets
# `run` proceed: a state file over an unfenced cgroup is the case that would publish contaminated
# figures as clean ones.
br_classify() { # <state-rest-or-empty> <app.slice-effective> <online>
  if [ -n "$1" ]; then
    if br_same_set "$1" "$2"; then echo reserved; else echo inconsistent; fi
  elif br_same_set "$2" "$3"; then
    echo released
  else
    echo inconsistent
  fi
}

# Whether a runner unit is running a job: a Runner.Worker anywhere in its cgroup. A unit whose
# cgroup cannot be found is busy, so nothing is stopped on a guess.
br_runner_busy() { # <unit>  ->  rc 0 busy, 1 idle
  local d pid comm found=0
  for d in "$(br_cgroup)"/*.slice/"$1"; do
    [ -d "$d" ] || continue
    found=1
    for pid in $(cat "$d"/cgroup.procs "$d"/*/cgroup.procs "$d"/*/*/cgroup.procs 2>/dev/null); do
      comm="$(ctx_read "$(ctx_proc)/$pid/comm")" || continue
      [ "$comm" = Runner.Worker ] && return 0
    done
  done
  [ "$found" -eq 0 ]
}

br_delegated() { # <cgroup.controllers>  ->  rc 0 cpuset delegated, 1 not, 2 unreadable
  local line
  line="$(ctx_read "$1")" || return 2
  [[ " $line " == *" cpuset "* ]]
}

br_setup_text() {
  cat <<'SETUP'
One-time root step: delegate the cpuset controller to your user manager, so reservations and
pinned runs need no sudo afterwards.

  sudo mkdir -p /etc/systemd/system/user@.service.d
  printf '[Service]\nDelegate=cpu cpuset io memory pids\n' \
    | sudo tee /etc/systemd/system/user@.service.d/zeebra-cpuset.conf
  sudo systemctl daemon-reload
  systemctl --user daemon-reexec

If `cpuset` is still missing from the user manager's cgroup.controllers afterwards, log out and
back in. Undo by removing the drop-in and repeating the last two commands.
SETUP
}

# ---------------------------------------------------------------------------------------------
# The imperative half.
# ---------------------------------------------------------------------------------------------

br_state_get() { # <key>  ->  value from the state file; rc 1 when there is no state file
  local f
  f="$(br_state)"
  [ -e "$f" ] || return 1
  sed -n "s/^$1=//p" "$f"
}

br_paused_file() { printf '%s.runners' "$(br_state)"; }

br_runner_units() { # -> the active runner units, one per line
  br_systemctl --user list-units "$BR_RUNNER_UNITS" --state=active --plain --no-legend --no-pager |
    awk '$1 ~ /\.service$/ { print $1 }'
}

# Stop every idle runner, recording each before it is stopped. rc 0 when none is left running,
# 1 when a busy one is, 2 when the units cannot be listed or one would not stop.
br_pause_runners() {
  [ "${ZEEBRA_BENCH_RESERVE_KEEP_RUNNERS:-}" = 1 ] && return 0
  local units unit busy=() rc=0 file
  file="$(br_paused_file)"
  units="$(br_runner_units)" || { printf 'bench-reserve: cannot list the runner units\n' >&2; return 2; }
  for unit in $units; do
    if br_runner_busy "$unit"; then
      busy+=("$unit")
      continue
    fi
    grep -qxF "$unit" "$file" 2>/dev/null || printf '%s\n' "$unit" >>"$file" || return 2
    br_systemctl --user stop "$unit" || rc=2
  done
  if [ "${#busy[@]}" -gt 0 ]; then
    printf 'bench-reserve: %s runner(s) mid-job left running until idle: %s\n' "${#busy[@]}" "${busy[*]}" >&2
    [ "$rc" -eq 0 ] && rc=1
  fi
  return "$rc"
}

# Start every runner the reservation stopped. A unit that fails to start stays listed for the
# next `release`. rc 2 when one did.
br_resume_runners() {
  local file unit left=() rc=0
  file="$(br_paused_file)"
  [ -e "$file" ] || return 0
  while IFS= read -r unit; do
    [ -n "$unit" ] || continue
    br_systemctl --user start "$unit" || { left+=("$unit"); rc=2; }
  done <"$file"
  if [ "${#left[@]}" -gt 0 ]; then
    printf '%s\n' "${left[@]}" >"$file"
    printf 'bench-reserve: could not restart %s; `release` again to retry\n' "${left[*]}" >&2
  else
    rm -f "$file"
  fi
  return "$rc"
}

br_status() { # [--quiet]
  local quiet="${1:-}" cg rest bench eff online verdict
  cg="$(br_cgroup)"
  online="$(ctx_read "$(br_sys)/online")" || { echo "bench-reserve: cannot read online CPUs" >&2; return 2; }
  rest="$(br_state_get rest)" || rest=""
  bench="$(br_state_get bench)" || bench=""
  # Before cpuset is enabled for app.slice the file is absent, which means unrestricted.
  eff="$(ctx_read "$cg/app.slice/cpuset.cpus.effective")" || eff="$online"
  verdict="$(br_classify "$rest" "$eff" "$online")"
  if [ "$quiet" != --quiet ]; then
    local mode
    mode="$(br_state_get mode 2>/dev/null || true)"
    local paused
    paused="$(grep -c . "$(br_paused_file)" 2>/dev/null)" || paused=0
    # A unit started after `reserve` is not fenced until the next `reserve`. It is reported, not
    # judged: the verdict reads app.slice, so a new tmux server cannot void a live reservation.
    local u ueff unfenced=()
    if [ "$verdict" = reserved ]; then
      for u in $(br_sibling_units); do
        ueff="$(ctx_read "$cg/$u/cpuset.cpus.effective")" || ueff="$online"
        br_same_set "$ueff" "$rest" || unfenced+=("$u")
      done
    fi
    printf 'status=%s%s ccds=%s bench=%s rest=%s app.slice=%s%s%s\n' \
      "$verdict" "${mode:+ mode=$mode}" "$(br_state_get ccds 2>/dev/null || true)" "${bench:--}" "${rest:--}" "$eff" \
      "$([ "$paused" -gt 0 ] && printf ' runners_paused=%s' "$paused")" \
      "$([ "${#unfenced[@]}" -gt 0 ] && printf ' unfenced=%s' "$(IFS=,; echo "${unfenced[*]}")")"
  fi
  case "$verdict" in
    reserved) return 0 ;;
    released) return 1 ;;
    *) return 2 ;;
  esac
}

# The other units directly under the user manager, found afresh on every call (#2780): the
# tmux-spawn-*.scope that holds every agent session, rootless podman's user.slice, a slice some
# `systemd-run --user --slice=` made. Not init.scope (the manager itself), the bench slice, or
# zbattempt.slice, where tools/attempt_cgroup.py puts capped attempts.
br_sibling_units() { # -> one unit name per line
  local d u
  for d in "$(br_cgroup)"/*.scope "$(br_cgroup)"/*.slice "$(br_cgroup)"/*.service; do
    [ -d "$d" ] || continue
    u="${d##*/}"
    case " init.scope $BR_BENCH_SLICE $BR_ATTEMPT_SLICE $BR_FENCED_SLICES " in *" $u "*) continue ;; esac
    printf '%s\n' "$u"
  done
}

# Give every fenced unit AllowedCPUs=<cpulist>, an empty list clearing the fence. A sibling unit
# that is gone by the time it fails was a scope exiting mid-call, not a failed fence.
br_fence() { # <cpulist-or-empty>
  local s
  for s in $BR_FENCED_SLICES; do
    br_systemctl --user set-property --runtime "$s" AllowedCPUs="$1" || return 2
  done
  for s in $(br_sibling_units); do
    br_systemctl --user set-property --runtime "$s" AllowedCPUs="$1" 2>/dev/null ||
      [ ! -d "$(br_cgroup)/$s" ] || { printf 'bench-reserve: cannot set AllowedCPUs on %s\n' "$s" >&2; return 2; }
  done
}

br_apply() { # <bench> <rest>  -- the two cpusets of a plan
  br_systemctl --user set-property --runtime "$BR_BENCH_SLICE" AllowedCPUs="$1" || return 2
  br_fence "$2"
}

br_reserve_whole_box() {
  local cg plan bench rest prior="" rc=0
  cg="$(br_cgroup)"
  br_delegated "$cg/cgroup.controllers" || rc=$?
  if [ "$rc" -ne 0 ]; then
    printf 'bench-reserve: cpuset is not delegated to the user manager (%s)\n\n' "$cg" >&2
    br_setup_text >&2
    return 2
  fi
  if [ "$(br_state_get mode 2>/dev/null)" = whole-box ]; then
    br_status
    return $?
  fi
  plan="$(br_whole_box_plan "${ZEEBRA_BENCH_RESERVE_PARK:-}")" || return $?
  bench="$(sed -n 's/^bench=//p' <<<"$plan")"
  rest="$(sed -n 's/^rest=//p' <<<"$plan")"
  prior="$(br_state_get ccds 2>/dev/null)" || prior=""
  br_apply "$bench" "$rest" || return 2
  printf 'mode=whole-box\nccds=all\nbench=%s\nrest=%s\nprior=%s\nat=%s\n' "$bench" "$rest" "$prior" \
    "$(date --iso-8601=seconds)" >"$(br_state)" || return 2
  br_pause_runners
  br_status
}

br_reserve() { # [ccds | --whole-box]
  if [ "${1:-}" = --whole-box ]; then
    br_reserve_whole_box
    return $?
  fi
  local ccds="${1:-1,2}" cg plan bench rest rc=0
  cg="$(br_cgroup)"
  br_delegated "$cg/cgroup.controllers" || rc=$?
  if [ "$rc" -ne 0 ]; then
    printf 'bench-reserve: cpuset is not delegated to the user manager (%s)\n\n' "$cg" >&2
    br_setup_text >&2
    return 2
  fi
  plan="$(br_plan "$ccds")" || return $?
  bench="$(sed -n 's/^bench=//p' <<<"$plan")"
  rest="$(sed -n 's/^rest=//p' <<<"$plan")"
  local current
  if current="$(br_state_get bench)"; then
    # A wider reservation already covers this one: leave it standing, so a script's plain
    # `reserve` neither fails nor takes a second lane away from the runs on it.
    if [ "$current" != "$bench" ] && br_subset "$bench" "$current"; then
      br_pause_runners
      br_status
      return $?
    fi
    if ! br_may_replace "$current" "$bench"; then
      printf 'bench-reserve: already reserved %s, which %s does not contain; release first\n' "$current" "$bench" >&2
      return 1
    fi
  fi
  br_apply "$bench" "$rest" || return 2
  printf 'ccds=%s\nbench=%s\nrest=%s\nat=%s\n' "${ccds// /,}" "$bench" "$rest" \
    "$(date --iso-8601=seconds)" >"$(br_state)" || return 2
  br_pause_runners
  br_status
}

br_release() { # [--force]
  local cg procs prior plan
  cg="$(br_cgroup)"
  # Ending a whole-box session puts back the reservation it replaced; the runs that were on it are
  # on CPUs that stay reserved, so there is nothing to wait for.
  if [ "$(br_state_get mode 2>/dev/null)" = whole-box ] && prior="$(br_state_get prior)" && [ -n "$prior" ]; then
    plan="$(br_plan "$prior")" || return 2
    br_apply "$(sed -n 's/^bench=//p' <<<"$plan")" "$(sed -n 's/^rest=//p' <<<"$plan")" || return 2
    printf 'ccds=%s\nbench=%s\nrest=%s\nat=%s\n' "$prior" "$(sed -n 's/^bench=//p' <<<"$plan")" \
      "$(sed -n 's/^rest=//p' <<<"$plan")" "$(date --iso-8601=seconds)" >"$(br_state)" || return 2
    br_status
    return $?
  fi
  procs="$(cat "$cg/$BR_BENCH_SLICE"/*/cgroup.procs 2>/dev/null | wc -l)"
  if [ "$procs" -gt 0 ] && [ "${1:-}" != --force ]; then
    printf 'bench-reserve: %s process(es) still running in %s; wait, or --force\n' "$procs" "$BR_BENCH_SLICE" >&2
    return 1
  fi
  br_fence "" || return 2
  rm -f "$(br_state)"
  br_resume_runners || return 2
  br_status
  [ $? -eq 1 ]
}

br_run() { # <owner> <cpulist> <command> [args...]
  local owner="$1" cpus="$2" bench rc=0
  shift 2
  br_status --quiet || rc=$?
  if [ "$rc" -ne 0 ]; then
    printf 'bench-reserve: no verified reservation (status rc %s); see `%s status`\n' "$rc" "$0" >&2
    return 2
  fi
  bench="$(br_state_get bench)"
  br_subset "$cpus" "$bench" || rc=$?
  if [ "$rc" -ne 0 ]; then
    printf 'bench-reserve: %s is not inside the reservation %s\n' "$cpus" "$bench" >&2
    return 64
  fi
  # ZEEBRA_BENCH_RESERVE_EXCLUSIVE=1 (bench-job publication mode) takes the machine-wide lock instead.
  local scope="$cpus" lanes
  if [ "${ZEEBRA_BENCH_RESERVE_EXCLUSIVE:-}" = 1 ]; then
    scope=""
  elif [ "${ZEEBRA_BENCH_RESERVE_LANES:-}" = 1 ]; then
    lanes="$(br_lanes "$cpus" "$bench")" || return 2
    scope="$(paste -sd'|' <<<"$lanes")"
  fi
  if [[ "$scope" == *'|'* ]]; then
    # The pin has to wait for the grant, so it is a second entry into this script under the lock.
    ZEEBRA_BENCHLOCK_CPUS="$scope" exec bash "$(dirname "${BASH_SOURCE[0]}")/benchlock.sh" "$owner" \
      bash "${BASH_SOURCE[0]}" _pin "$@"
  fi
  ZEEBRA_BENCHLOCK_CPUS="$scope" exec bash "$(dirname "${BASH_SOURCE[0]}")/benchlock.sh" "$owner" \
    systemd-run --user --scope --quiet --collect --slice="$BR_BENCH_SLICE" -p AllowedCPUs="$cpus" -- \
    taskset --cpu-list "$cpus" "$@"
}

br_pin() { # <command> [args...]  -- under benchlock, on the lane it granted
  local cpus="${ZEEBRA_BENCHLOCK_GRANTED:-}"
  [ -n "$cpus" ] || { printf 'bench-reserve: _pin runs only under a lane-granting benchlock\n' >&2; return 64; }
  exec systemd-run --user --scope --quiet --collect --slice="$BR_BENCH_SLICE" -p AllowedCPUs="$cpus" -- \
    taskset --cpu-list "$cpus" "$@"
}

br_usage() {
  sed -n '3,12p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//' >&2
}

br_main() {
  local cmd="${1:-}"
  [ "$#" -gt 0 ] && shift
  case "$cmd" in
    setup) br_setup_text ;;
    reserve) br_reserve "$@" ;;
    release) br_release "$@" ;;
    status) br_status "$@" ;;
    pause-runners)
      # Only under a reservation: a pause with nothing to release it would outlive its purpose.
      br_status --quiet || { printf 'bench-reserve: no verified reservation\n' >&2; return 2; }
      br_pause_runners
      ;;
    resume-runners) br_resume_runners ;;
    run)
      [ "$#" -ge 3 ] || { br_usage; return 64; }
      br_run "$@"
      ;;
    lanes)
      [ "$#" -eq 1 ] || { br_usage; return 64; }
      br_status --quiet || { printf 'bench-reserve: no verified reservation\n' >&2; return 2; }
      br_lanes "$1" "$(br_state_get bench)"
      ;;
    _pin)
      [ "$#" -ge 1 ] || { br_usage; return 64; }
      br_pin "$@"
      ;;
    *) br_usage; return 64 ;;
  esac
}

if [ "${BASH_SOURCE[0]}" = "${0}" ]; then
  br_main "$@"
  exit $?
fi
