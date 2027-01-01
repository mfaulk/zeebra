# Benchmarking and measurement

The benchmark suites, the examples that report algorithmic counters, and the rules this repository
follows before publishing a number.

## Measuring on a busy machine

For the cached monomial degree and packed order-key experiments, see the
[stage gate and reproduction commands](../research/monomial-degree.md). Build
`monomial_degree_profile` for a single-fixture stage/RSS report with the full basis on stdout,
or `monomial_packing` for the comparison-loop experiment. The cache was rejected for production;
the retained patch reproduces the measured cached arm without changing the public representation.

`tools/benchlock.sh` runs one command at a time, machine-wide, and records that it did:

```sh
tools/benchlock.sh <owner-tag> <command> [args...]

tools/benchlock.sh agentD cargo run --release --example univariate_scaling -- koalabear
```

Two concurrent measurements on one box contend for shared cache and memory bandwidth, so a ratio
taken while something else ran is not a measurement of the change. The script takes an exclusive
`flock`, appends `QUEUED` / `START` / `END` lines with the owner tag and a timestamp to
`$HOME/.zeebra/benchlock.log` (override the directory with `ZEEBRA_BENCHLOCK_DIR`; it must be
outside every worktree), and exits with the command's status so a failing measurement fails the
caller. Two records whose `START`..`END` windows overlap were not taken under this protocol —
unless both carry `lock=ccd:` with disjoint CCDs (see *Reserved CCDs* below) — and the log is what
says so — which is what makes figures taken weeks apart, such as the pre- and
post-#161 revisions in [`docs/research/graeffe-root-finding-findings.md`](../research/graeffe-root-finding-findings.md)
§4.4, comparable with each other.

The lock handles contention and nothing else. Also needed, per invocation:

- `CARGO_TARGET_DIR` inside the caller's own worktree and `RUSTC_WRAPPER=""`. The default target directory is keyed by package and profile rather than
  by checkout, so two worktrees overwrite each other's `libzeebra.rlib` and an example links
  against a library built from other source; the symptom is a missing export that is plainly
  present.
- A private scratch directory. Two callers' `tee run1.txt` collide, and a clobbered `tee` is a
  silently wrong figure rather than a crash.
- `timeout --signal=INT --kill-after=60s` on anything long, with a budget-killed run reported as a
  resource-limited result rather than as a measurement. A run left past its budget holds the lock
  against everyone else.
- A memory ceiling enforced by `tools/rss-guard.sh`, not by a hand-rolled `pgrep -f` loop. See
  below.
- **`setsid`, so the run survives its launcher.** See *Why a run ended* below.
- A build whose ISA floor actually survived. `.cargo/config.toml` is not inherited by a harness
  crate built outside this worktree, which is a third route to losing `-C target-cpu=x86-64-v3`
  with no `RUSTFLAGS` mistake to avoid (#352); `tools/benchlock.sh` lists it among the hazards the
  lock does not handle.

### Reserved CCDs: measuring beside builds

The exclusive lock asks the whole 128-thread box to be quiet even for a one-thread subject.
`tools/bench-reserve.sh` (#848) instead fences whole CCDs off with a cgroup cpuset. On the 5995WX
each CCD (8 cores plus their SMT siblings) has its **own** 32 MB L3, so a reserved CCD shares no
cache, no core and no scheduler placement with the builds on the other six. It does not fence DRAM
bandwidth, the Infinity Fabric, the package power budget (the boost clock of #827) or `system.slice`
daemons; *Calibration* below records what that leaves.

One-time root step (prints the commands; it never runs `sudo` itself):

```sh
tools/bench-reserve.sh setup   # a user@.service drop-in delegating `cpuset` to your user manager
```

After that, nothing needs root:

```sh
tools/bench-reserve.sh reserve          # CCDs 1-2: CPUs 8-23 + siblings 72-87, the M29 placement
tools/bench-reserve.sh status           # rc 0 reserved, 1 released, 2 failed read or not enforced
tools/bench-reserve.sh run zb-848 8-23 env RUSTC_WRAPPER="" timeout --signal=INT --kill-after=60s 1200 \
  "$CARGO_TARGET_DIR/release/examples/m29_cost_model" ...
tools/bench-reserve.sh release          # refuses while a reserved run is in flight; --force overrides
                                        # also restarts the runners the reservation stopped
tools/bench-reserve.sh pause-runners    # stop the runners that have gone idle (bench-job does this)
tools/bench-reserve.sh resume-runners   # restart the stopped runners without releasing
```

`reserve` restricts the user manager's `app.slice`, `background.slice` and `session.slice` (where
terminals, editors and every agent's `cargo` run) to the other CCDs, together with every other unit
directly under the user manager except `init.scope`, `zbbench.slice` and `zbattempt.slice`. The
`tmux-spawn-*.scope` that holds the tmux server, and so every agent session started from it, is
one of those units (#2780); `release` clears the same set, found again. A unit started after
`reserve` stays unfenced until the next `reserve` with the same CCDs, and `status` lists it as
`unfenced=<units>`. `status` checks the kernel's `cpuset.cpus.effective` of `app.slice` against
the recorded plan rather than trusting the state file.
`run` refuses unless `status` is `reserved` and the CPU list lies inside the reservation, then runs
the command in `zbbench.slice`, pinned with `taskset`, under `benchlock` with
`ZEEBRA_BENCHLOCK_CPUS` set. In that mode `benchlock` takes `benchlock.lock` **shared** plus an
exclusive `benchlock.ccd<N>.lock` per CCD the list touches: two runs on disjoint reserved CCDs
proceed together, a run on a held CCD queues, and an ordinary unscoped `benchlock` run still
excludes all of them. A reservation is `--runtime` and dies with the login session.

**A reservation is a machine-wide act.** It takes the reserved CPUs out of every other session's
cpuset — every agent, every terminal — so their builds lose a quarter of the box and a `taskset`
onto those CPUs fails with `Invalid argument`. That is not hypothetical: the calibration below
broke a concurrent #194 measurement pinned to CPU 10, which saw its cpuset change mid-run with no
explanation. So: reserve for a measurement session and `release` when it ends, never as a standing
state; an unscoped `benchlock` run now warns and records `reserved=<cpus>` on START while one is
up; and when a pin fails with `Invalid argument`, run `tools/bench-reserve.sh status` before
anything else.

**What the fence covers** ([#1104 audit](../research/bench-isolation-audit.md)). It covers every
task in `app.slice`, `background.slice` and `session.slice`: terminals, agents, their `cargo`, and
the self-hosted GitHub runners, which are user services. Under a 17-minute build loop, those slices
put no time on a reserved CPU. Since #2780 it also covers the units beside them that exist when
`reserve` runs: tmux-spawned scopes, rootless podman (`user@.service/user.slice`), and a slice
made with `systemd-run --user --slice=<new slice>`. It does not cover `system.slice` (docker,
rootful containers), `systemd --user` itself (`init.scope`), `zbattempt.slice`, login
`session-*.scope`s, or a unit created after `reserve`, which gets all 128 CPUs without root.
Kernel threads, unbound workqueues and IRQs are not covered either. While reserved, a `taskset`
that straddles the fence succeeds silently with only the CPUs outside it. Check a live reservation
with

```sh
tools/bench-isolation-audit.sh inventory | jq '.escapes'   # user tasks that can still run on the bench
tools/bench-isolation-audit.sh policy 1 8 16               # CCDs a w-worker M29 placement needs
```

#### Runners, containers and login sessions (#2225)

Foreign work reached reserved CPUs during M44 Phase 0. What escaped, and what now handles it:

- **CI job containers.** The self-hosted Actions runners (every `github-runner-*` user unit; 24 on
  the bench host across three repositories) are fenced, but a job with `container:` runs under
  `docker.service` in `system.slice`, which stays on 0-127. Job `ccd38970b8aa` was void for busy
  siblings 96, 97 and 103 while speedwrench-ai's Playwright jobs ran in Docker. **This is a daily
  load:** the user timer `sw-ship-nightly.timer` (02:00 local, 07:00Z) starts an agent that pushes
  PRs, and their CI keeps the 16 speedwrench-ai runners and their containers busy from about 07:00
  to 08:30Z. Do not plan a publication session for that window.
- **Runners themselves.** `reserve` stops every idle `github-runner-*` unit and `release` starts
  them again. A runner mid-job is not stopped, since that would cancel another repository's CI:
  the publication gate waits out its `Runner.Worker`, and `bench-job` runs `pause-runners` before
  each publication attempt, which stops it once it is idle. `status` shows `runners_paused=N`.
  Each unit is recorded in `<state>.runners` before it is stopped, and `release` starts what that
  file lists, keeping any unit that fails to start for the next `release`. So a crashed drain or
  whole-box session loses no runner: its reservation stands until something releases it (`bench-job
  window sweep` for a whole box), and the runners come back with it. A plain `release` with nothing
  reserved still restarts them. `ZEEBRA_BENCH_RESERVE_KEEP_RUNNERS=1` leaves them running.
- **Containers.** `cpu-context.sh` counts populated container cgroups (`containers`: Docker or
  rootful podman, either cgroup driver), and in publication mode a running container refuses the
  start, as a `Runner.Worker` does, and flags an attempt that sees one.
- **SSH login sessions.** A shell started over SSH, and every agent it starts, lives in
  `user-1000.slice/session-N.scope`, which belongs to the system manager. `reserve` cannot fence it
  and nothing counts it. In job `a118ae55fdd6` (#1953), the python3 processes on siblings 96-103 of
  the 32-worker attempts were agents in such a session polling `bench-job quiet-needed`, which costs
  about 9 CPU-seconds a call, and `status` every 10-60 s. They were not the job's harness, which
  `bench-reserve.sh run` confines to `run.cpus`. `quiet-needed`, `status`, `report`, `scoreboard`
  and `window` now move themselves off the reserved CPUs, which any process may do. Anything else
  an SSH session runs is still unfenced, so start long-lived agents inside the user manager:
  `systemd-run --user --scope --slice=app.slice -- tmux` (or the agent itself), not a bare SSH
  shell.

Placement is part of a figure. A 16-worker run means 16 physical cores, CPUs 8-23 across CCDs 1-2
with their siblings idle — not one CCD's 16 hardware threads, which would pair every worker with
another on one core and measure something else.

#### Lanes: more than one dev job at a time (#1338)

A **lane** of a CPU list is that list moved by whole CCDs onto other reserved CCDs. Every CPU keeps
its position within its CCD, and no two lanes share a CCD:

```sh
tools/bench-reserve.sh reserve 1,2,3,4   # may be run over a live `reserve 1,2`: adding CCDs needs no release
tools/bench-reserve.sh lanes 8-23        # 8-23 and 24-39
tools/bench-reserve.sh lanes 8           # 8, 16, 24 and 32
```

`run` with `ZEEBRA_BENCH_RESERVE_LANES=1` offers `benchlock` every lane of its CPU list
(`ZEEBRA_BENCHLOCK_CPUS=8-23|24-39`). The run takes the first lane whose CCD locks are all free,
polls while none is, and is pinned to the one it gets. The command reads that list from
`ZEEBRA_BENCHLOCK_GRANTED`, and START records it as `lock=ccd:3,4 cpus=24-39`. `bench-job` does
this for every dev job (*Modes* below). A plain `run` is pinned to the list it names, as before.

- **How many lanes there are is set by the reservation and the list.** The default reservation,
  CCDs 1-2, gives a list spanning both (`8-23`, which every manifest so far names) one lane, so
  nothing runs side by side. A list inside one CCD (`8-15`) has two lanes there, and
  `reserve 1,2,3,4` gives `8-23` a second. That takes 16 more cores from every other session.
- **A second lane is not calibrated.** Two benchmarks on disjoint CCDs share no cache but do share
  DRAM bandwidth. [#1107](../research/concurrent-benchmark-calibration.md) found A/B effects keep
  their size, sign and rank under bandwidth load (H2 70/70, H3 7/7), but its preregistered verdict
  for concurrent dev A/B was no-go, and it never ran a benchmark beside a benchmark. Use a second
  lane for paired dev ratios only. Each attempt's `contamination.metrics.benchlock_owners` names
  the jobs that held a lock beside it, so a lane-shared attempt can be found afterwards.
- A plain `reserve` under a wider live reservation leaves the wider one standing and exits 0.
  Shrinking a reservation still takes a `release`.

#### Calibration

Measured at `faa015e6` (library source of `527a105e`), 2026-11-16/17; data, scripts and the full
tables are in [`research/bench-reserve/`](../../research/bench-reserve/README.md). Seven fresh
processes per cell, median wall against the reserved-and-idle arm A1:

| subject | builds, reserved | DRAM hogs, reserved | builds, **no fence** | idle again (A2) |
|---|---:|---:|---:|---:|
| MQ10, 1 worker (CPU 8) | 1.093x, spread 6% | 1.100x, 1% | 1.154x, 39% | 0.985x |
| MQ10, 16 workers (8-23) | 1.006x, 16% | 1.020x, 1% | 1.028x, 35% | 0.997x |
| Eco-12 wide, 16 workers | 1.056x, 19% | 1.114x, 4% | 1.095x, 48% | 1.000x |

(spread = (max − min) / median.) And an A/A test — the same binary twice back to back, nine pairs:

| subject | box | median wall ms | A/A ratio [min, max] |
|---|---|---:|---|
| MQ10, 1 worker | idle | 1074.7 | 0.997 [0.993, 1.025] |
| MQ10, 1 worker | builds on the other CCDs | 1197.1 | 0.998 [0.976, 1.007] |
| Eco-12 wide, 16 workers | idle | 3612.4 | 1.001 [0.994, 1.006] |
| Eco-12 wide, 16 workers | builds on the other CCDs | 3779.9 | 0.998 [0.987, 1.008] |

What that sets:

- **The fence is worth having.** Against no fence it cuts the run-to-run spread under builds from
  35–48% to 6–19%, and the median shift by 40–80%.
- **It does not make a reserved CCD a quiet box.** Absolute walls still move 1–11% with what the
  rest of the machine does, and DRAM traffic alone (arm D, load 13) costs as much as a full build
  load: the shared memory system, not cache or cores, is what is left. An **absolute figure for
  publication** — a baseline, a scoreboard row, a figure compared against one taken another day —
  still takes an unscoped `benchlock` on a quiet box.
- **Paired ratios survive.** An A/B with the arms interleaved pair by pair on a reserved CCD
  carries the same noise loaded as idle (worst A/A pair within 2.5% either way), because both arms
  share whatever the box was doing. That is the use reservation is for:
  deciding whether a change is faster while the rest of the machine keeps building. Quote the
  ratio, and label any absolute wall as taken beside builds.
- The ratio result does not call for a frequency cap. Cross-engine tables with serial comparands
  do, and *Fixed clock* below adds an opt-in one (#954). It is not yet qualified: its A/A
  validation is part of #968's calibration.

### Whole-box sessions: 32, 56 and 64 workers (#1729)

M41 reads 1, 8, 16, 32 and 64 workers, each on whole CCDs with the SMT siblings idle, and one arm
on all 128 threads. A 64-worker attempt needs all eight CCDs.

**The rule.** A whole-box session takes every CCD. While it runs, no other session can build, test
or push through the pre-push hook. It therefore runs only inside a window that has been declared
and announced on the tracker, and is never started from the queue without one. The owner declares
the window, or agrees to it.

```sh
tools/bench_placement.py plan --workers 1,8,16,32,64 --smt-workers 128   # the manifest's run keys
tools/campaign_manifest.py flags --tier selected                         # runner flags, then run.limits
tools/bench-job window declare --start 2026-12-08T02:00:00Z --end 2026-12-08T08:00:00Z --tracker 1738
tools/bench-job window show      # rc 0 inside the window, 1 outside it or with none, 2 unreadable
tools/bench-job submit manifest.json
tools/bench-job run <job-id>     # announces, reserves every CCD, runs, releases, announces
tools/bench-job window clear
```

- **The manifest asks for it.** `run.session: "whole-box"` makes the job a whole-box job. It must
  state a memory ceiling (`run.limits.rss_bytes` or `memory_max_bytes`), and a count above 32
  workers needs `run.workers_reason` (#1803, *Forced-route arms*).
  `bench_placement.py plan` prints `cpus`, `workers`, `smt_workers`, `placement` and `session` for
  the host's topology, with the mask of each worker count. On the bench host `run.cpus` is
  `0-127`: an attempt takes its first *w* CPUs, so 32 workers are CPUs 0-31 (CCDs 0-3) and 64 are
  0-63. A count listed in `run.smt_workers` takes both threads of each core instead.
- **Outside a window nothing starts.** `run`, `run --next`, `resume` and `drain` all refuse, and
  the job stays queued. An attempt that could outrun the window does not start either: the job
  stops as `window-closed`, and `resume` continues it in the next window.
- **Start and end are announced** as comments on the window's tracker issue. A start that cannot
  be announced reserves nothing.
- **The box is released however the runner ends**: its own exit, a refusal, a failure, or a signal
  to `bench-job`. The end announcement says whether the release worked. If `bench-job` itself is
  killed with SIGKILL the reservation is left standing; `tools/bench-job window sweep` releases a
  whole-box reservation that no session holds, and `drain` and `window show` run it too. By hand:
  `tools/bench-reserve.sh release --force`.
- **Free memory is checked against the ceiling** before the session reserves and before each
  attempt: `MemAvailable` must cover the ceiling plus 8 GiB (`run.limits.memory_headroom_bytes`).
  `/tmp` is a 252 G tmpfs backed by the same RAM, and `MemAvailable` already leaves its pages out.
  A short machine is the `memory-refused` stop, not an outcome of the row.
- **Placement is checked** at submit against the topology and at each attempt against the
  runner's own affinity. A 64-worker attempt launched inside two CCDs is the `placement-refused`
  stop: `taskset` would otherwise pin it to 32 CPUs without a word. Any job can ask for the check
  with `run.placement: "whole-ccd"`; a whole-box job always has it.
- **Each attempt records** `session.placement` (its mask, CCDs and whether siblings were idle),
  `session.window` and `session.memory` (the ceiling and what was available) in its exit metadata.
  `m34_matrix` records its own `affinity`, and with `--require-pinned` fails unless that mask
  holds exactly `--workers` CPUs.
- **`quiet-needed` lists an open window**, so a build that checks it first sees the session coming.

`tools/bench-reserve.sh reserve --whole-box` is the reservation underneath, and `bench-job` is its
only caller. A plain `reserve` that lists every CCD is still refused. A cpuset cannot be empty, so
the other slices are parked on one hardware thread, the last online CPU (127 on the bench host;
`ZEEBRA_BENCH_RESERVE_PARK` names another). Shells stay alive there and nothing can usefully build.
The 128-thread arm shares that one thread with them, and its contamination record shows it. A
64-worker attempt leaves the harness no free core, so its snapshots and sampler run on sibling
threads; the placement record names the mask the solver had.

The platform qualification of #1729 is recorded in
[`research/1729-platform-qualification/`](../../research/1729-platform-qualification/README.md).

#### The 56-worker arm: seven CCDs and a parked eighth (#1795)

No 64-worker attempt is clean (#1762), for two reasons that are both in how the verdict is read:

- **The default park is a sibling.** CPU 127 is the SMT sibling of core 63, which a 64-worker
  attempt uses, so the parked processes' time is judged by the sibling rule (over 5% on any
  sibling). All 27 attempts at 64 workers in jobs `66356ebdf533` and `450746361a4b` carry it.
- **Sixty-four workers leave no non-bench CPU.** `cpu-context.sh` then records `rest_stat` as
  `null`, and the publication rule falls back to machine-wide `load1`, which counts the attempt's
  own workers. All 27 carry the note `rest_load unavailable: using load1`, and 21 the rest-load
  reason.

The 56-worker arm changes the placement and no rule. It is still a whole-box session, so it runs
only inside a declared window, with one more manifest key:

- **`run.park`** names the CPUs the session leaves to every other process, in place of the last
  CPU. `bench-job submit` refuses a park on a CCD that any attempt uses, so parked work is never a
  sibling's and never shares an L3 with a worker. `bench-job` passes it to the reservation as
  `ZEEBRA_BENCH_RESERVE_PARK`, the start announcement names it, and each attempt records it as
  `session.park`.
- **`bench_placement.py plan --leave-ccds 1`** prints the keys: on the bench host `cpus`
  `0-63,120-127`, `park` `56-63,120-127` (CCD 7 with its siblings) and `session: "whole-box"`. A
  56-worker attempt is CPUs 0-55 on CCDs 0-6, and the runner's snapshots and sampler run on the
  park, not on a worker's sibling. `check --park LIST` applies the submit rule to one placement.
- **Other sessions keep one CCD.** They can build there, slowly. A compiler anywhere still flags
  a publication attempt, and four busy CPUs on the park still trip the rest-load rule, so
  qualification wants an otherwise idle box; `quiet-needed` shows them the window.
- **What a 56-worker attempt records.** The non-bench CPUs are exactly the park, so `rest_load`
  is the parked CCD's busy-CPU equivalents and `rest_load / 16` its busy share.

```sh
tools/bench_placement.py plan --workers 32,56 --leave-ccds 1      # cpus, park and the two masks
tools/campaign_manifest.py arms --row mq-full-14-s0@m31 --matrix /path/m34_matrix --commit SHA \
  --inputs DIR --bin DIR --agent "$(scripts/agent/zb-claim.sh id)" --issue 1795 --budget-s 14400 \
  --workers 32,56 --workers-reason '#1795: the 56-worker arm on seven CCDs' \
  --cpus 0-63,120-127 --park 56-63,120-127 > arms.json
jq '.mode = "publication" | .run.repetitions = 3 | .run.mode_wait_seconds = 3600
    | .arms |= map(select(.configuration == "dispatcher"))' arms.json > manifest.json
tools/bench-job window declare --start 2026-12-13T02:00:00Z --end 2026-12-13T04:00:00Z --tracker 1795 \
  --note 'X qualification: 56 workers on CCDs 0-6, CCD 7 left to other sessions'
tools/bench-job submit manifest.json
tools/bench-job window show       # rc 0 once the window is open
tools/bench-job run <job-id>      # announces on #1795, parks on CCD 7, runs, releases, announces
tools/bench-job report <job-id>
tools/bench-job window clear
```

**Qualifying it** (M43 plan §6). One panel row, three attempts at 32 and at 56 workers in one
publication-mode job, as above. The arm qualifies when no 56-worker attempt is flagged and the
spread of the three 56-worker walls is no wider than the 32-worker cell's. `report` lists the
contaminated attempts with their reasons; the note records each 56-worker attempt's `rest_load`.
`mode_wait_seconds` is for load beside the job. The job's own workers no longer hold its next
attempt: a `load1` that a 56-worker attempt left near 56 is read as the job's own, and the busy
CPUs are measured instead (*Modes*, #2063).

`tools/test/bench-park-test.py` holds the arm's flagging test: over a synthetic bench-host
topology, the fenced slices' work on the park leaves a 56-worker attempt clean, the same work on
CPU 127 flags a 64-worker one, and a foreign process on a reserved sibling, foreign time on the
bench CPUs or a build's load on the park is still flagged.

### Why a run ended

An `END` line names its cause, and **`end=exited` rather than `status=0` is what says a measurement
completed**. The distinction is not decorative. A 1.5-hour Anemoi run was killed at 3 177 s of a
5 400 s budget when the agent harness stopped the background shell that had launched it — taking
`benchlock`, `timeout`, `taskset` and the binary with it, since all four were its descendants — and
the log recorded:

```text
2026-11-06T20:01:47-05:00  END  zb-m25-anemoi  pid=2761621  status=0  elapsed=3177s  ...
```

`status=0`, a plausible `elapsed`, and no resource limit anywhere near being crossed. From the
lock's side the measurement had finished; the only clue otherwise was an output file holding eleven
header lines and no stage table. That consumed 53 minutes of a serialized mutex with three other
agents queued behind it *while reporting success*, and it made every historical `END status=0`
retroactively ambiguous — which matters because the resource policy authorizes bounded runs on the
grounds that a budget stop is observable and attributable, and it is not, if a budget stop and an
unrelated kill read the same (#344).

So the cause is now explicit:

| field | meaning |
|---|---|
| `end=exited` | the command ran and returned on its own; `status=` is its own status |
| `end=budget` | status 124, GNU `timeout`'s convention — a resource-attributed stop |
| `end=signalled-child(NAME)` | the command itself died of a signal; `status=` is 128+n |
| `end=launcher-signal(NAME)` | **the lock itself was signalled.** `status=` is forced to 128+n however the command exited, and `child=` keeps the command's own status visible |
| `launcher=gone` | the run outlived the process that launched it |
| `end=aborted`, `route=trap` | the `END` came from the `EXIT` trap, so the lock never reached its own last line and never observed the command return. Never `end=exited`, and `status=` is 128 rather than 0 |

`end=launcher-signal` is the one that closes the incident, and the override is the point: in that
run the child reported **0**, because an intermediate `bash run.sh` with no `set -e` exited on its
own last command after the binary beneath it had died. No exit status reaching the lock could have
been trusted, so a signal to the lock now outranks whatever the command said.

Two cases leave no `END` at all, both honestly. A signal arriving while a caller is still
**queued** leaves a `QUEUED` line and nothing else, which is right: no `START` means no window was
opened, so nothing later can look like it overlapped. And `kill -9` cannot be trapped, so it leaves
a `START` with no `END` — an unterminated window, unhelpful but not a claim that anything finished,
and the one case no script can prevent. Verified by process-group kill:

```text
kill -TERM  ->  status=143 end=launcher-signal(TERM) child=143
kill -HUP   ->  status=129 end=launcher-signal(HUP)  child=129
kill -USR1  ->  status=138 end=launcher-signal(USR1) child=138
kill -KILL  ->  (no END line)
```

`launcher=gone` is a note and not a failure, deliberately — `setsid` reparents a run to init on
purpose, so overriding the status on it would fail the very discipline being recommended:

```sh
setsid nohup bash run.sh > log 2>&1 < /dev/null &
ps -o pid=,sid= -p "$!"   # a session id that differs from this shell's is the confirmation
```

The lock does **not** call `setsid` itself. A detached run that nobody can cancel is its own
hazard, and that trade is worse than the one it would fix; so the lock records what happened rather
than preventing it.

`tools/test/benchlock-test.sh` covers the classification and reproduces the incident end to end —
benchlock in its own session, a measured command whose wrapper swallows the kill and exits 0, and a
signal to the whole process group — asserting that the resulting `END` is not `status=0`. It runs
in CI's `agent-scripts` job, in a throwaway `ZEEBRA_BENCHLOCK_DIR`, so it never takes the real lock
or appends to the real log.

### Enforcing a memory ceiling

```sh
tools/rss-guard.sh <comm> <id-substring> <ceiling-kb> [--poll <seconds>] [--once] [--wait <seconds>]
                   [--signal <name>] [--kill-pid <pid>] [--dry-run]

tools/rss-guard.sh anemoi_ladder anemoi17-cico-n6-fcico $((16 * 1024 * 1024)) --poll 10
```

`<comm>` is the binary's name as `/proc/<pid>/comm` spells it, truncated to 15 characters by the
kernel and by the script alike; `<id-substring>` is then confirmed against that pid's command line,
so a second concurrent run of the same binary on a different row is not watched. The mark read is
`VmHWM`, the high-water mark, so a peak that has already been released still counts.

**Do not find the process with `pgrep -f`.** A script created and run through a heredoc inside
`bash -c` — how agent sessions launch benchmark runs — has its entire text in the wrapper's
`/proc/<pid>/cmdline`, and `pgrep -f` matches the full command line, so it matches the wrapper on
its own payload. Observed live in #328 while one row was running and the next was still queued:
`pgrep -f` returned two `comm=bash` pids for the queued job and did not return the running binary
at all. The consequences were a monitor reporting queued work as running, and an RSS guard reading
a wrapper's ~4 MB high-water mark — which can never exceed a 16 GiB ceiling, so it silently never
fired and the run proceeded unsupervised while looking supervised.

Hence the exit statuses, which split three ways rather than two:

| status | meaning |
|---|---|
| 0 | watched to completion, the ceiling was never crossed |
| 3 | the ceiling was crossed and the signal was sent |
| 1 | **nothing matched — nothing was guarded.** Not a pass |
| 2 | a read of `/proc` failed |
| 64 | usage error, including a `<comm>` that names a wrapper (`bash`, `timeout`, `taskset`, …) |

Status 1 is the one worth the separate code: "watched and it was fine" and "watched nothing" are
the same output otherwise, and only the first is a guarded run. A guard started before its binary
waits `--wait` seconds (60 by default) for one to appear and then reports `NOT GUARDED` rather than
polling an empty process table forever.

When the launcher and the guard are in the same script, prefer neither form of matching: capture
the pid from `$!` and pass it with `--kill-pid`.

`tools/test/rss-guard-test.sh` covers the pure half against a synthetic `/proc` — including a case
where both wrappers' command lines contain the row id and only the binary is matched — and runs in
CI's `agent-scripts` job.

**One cgroup per attempt (#1729).** `rss-guard` watches one process. Two children that each
fit under the ceiling can exceed it together, and a verifier started by the solver is not watched at
all. With `run.limits.memory_max_bytes` in the manifest, `bench-job` runs each attempt in a
transient systemd scope (`tools/attempt_cgroup.py`), so the solver, every child and the verifier
are charged to one counter:

- The cap is enforced without a kernel OOM kill. `MemoryHigh` is the cap, a watcher reads
  `memory.current`, and when it is at the cap on two consecutive reads the watcher ends every
  process of the cgroup through `cgroup.kill`. `MemoryMax`, 1/16 above the cap, is the backstop.
- The attempt then ends `rss-limit` (campaign class `memory-stop`), and its metadata carries
  `cgroup`: `outcome` (`memory-cap` or `within-cap`), `stopped_by` (`watcher` or `kernel`), the
  memory at the stop, the peak, and `descendants_killed` and `descendants_left`.
- After every attempt, capped or not, whatever the leader left in the cgroup is killed and
  counted. `descendants_left` is 0 unless the kernel refused the kill.
- The scope goes in `zbbench.slice` inside a reservation and in `zbattempt.slice` outside one,
  never in `app.slice`.
- Use it with `rss_bytes`, not in its place. `tools/campaign_manifest.py flags --tier T` prints
  both: the guard at the tier's ceiling, the cap 1/16 above it. A single solver then gets the
  guard's SIGINT and a typed stop first.

**The desktop's "memory nearly full" notification.** A desktop session reports any kernel OOM kill
inside the user manager as if the machine were out of memory, and it is not: the kill is one
cgroup reaching its own cap. The watcher exists to avoid that kill. If the notification appears
while a capped attempt runs, the backstop fired (`stopped_by: kernel` in the attempt's record):
the attempt outran the watcher's 0.1 s poll by more than 1/16 of its cap. The machine's memory is
fine; check `free -g` if in doubt. `tools/test/attempt-cgroup-test.py` has one test that makes real
scopes. It is skipped unless `ZEEBRA_ATTEMPT_CGROUP_LIVE=1`, and it ends its cgroup through the
watcher, not through a kernel kill.

`tools/attempt_cgroup.py probe` exits 0 when a capped scope can be made, 1 when the memory
controller is not delegated to the user manager (`tools/bench-reserve.sh setup` prints the root
step), and 2 when it could not tell.

### Recording the CPU context of a multicore timing

A 16-worker burst holds the 5995WX at its all-core clock (about 3.99 GHz rather than 4.54) for
200–500 ms afterwards, and CCD placement moves serial-stage timings (#827). Both change a wall time
without changing the work. Since M29 (#834), a timing records its context beside the figure and is
**never** corrected for it. Process wall stays authoritative, and a clock-normalized figure is an
inference, not a measurement:

```sh
tools/cpu-context.sh 8-23   # one JSON line: load, each CPU's L3 domain/core/clock, governor, boost, compilers
```

Take a snapshot before and after each child, pin the child with `taskset` to the same list, and
publish the load, the number of L3 domains the list spans and the compiler count with the figure.
Compare a serial stage only between arms run in the same parallel context. The
M29 campaign ([`research/m29-baseline/costmodel.py`](../../research/m29-baseline/costmodel.py)) also
samples `scaling_cur_freq` every 25 ms during each child. `tools/test/cpu-context-test.sh` covers
the script against a synthetic `/sys` and `/proc`.

Fields added for M33 (#968). Fields are only added, never renamed or removed:

| field | meaning |
|---|---|
| `cpus[].min_khz`, `cpus[].max_khz` | `scaling_min_freq` / `scaling_max_freq` per listed CPU |
| `kernel` | `uname -r` (`/proc/sys/kernel/osrelease`) |
| `clock` | `boost`, `fixed@<MHz>` (boost off and one `scaling_max_freq` across the list), or `unknown` |
| `siblings` | SMT siblings of the listed CPUs that are not themselves listed |
| `stat[]` | raw `/proc/stat` jiffies `{cpu, role: bench\|sibling, busy, total}` for the list and its siblings |
| `rest_stat` | `{busy, total, cpus}` summed over every other online CPU |
| `rapl_uj`, `rapl_max_uj` | RAPL package energy and its wrap range; `null` when unreadable (energy is root-only by default) |
| `temp_mc` | `k10temp` Tctl, millidegrees C, or `null` |
| `runner_listeners`, `runner_workers` | counts of `Runner.Listener` / `Runner.Worker` (other repositories' self-hosted CI) |
| `containers` | populated container cgroups, Docker or rootful podman, under either cgroup driver: `system.slice`, so unfenced (#2225) |
| `benchlock_open[]` | `{owner, pid}` per `benchlock.log` START with no END whose process is still alive |
| `interval_busy_pct[]` | only with `--interval SECONDS`: busy % per listed CPU and sibling over the window |

`busy` is user + nice + system + irq + softirq + steal, and `total` adds idle and iowait. A busy
fraction is the difference between two snapshots, which is what `tools/bench_contamination.py`
computes.

Interference telemetry added by #1105 (`telemetry: 1`). These are **metrics, not rules**: no verdict
reads them, and the old fields are unchanged, so `dev` and `publication` verdicts on the same
snapshots are identical (`tools/test/bench-contamination-test.py` replays every retained M33
journal to check). Each field is a value, `null`, or `{"unavailable": "<reason>"}`, and a missing
source is never read as zero. None needs privilege beyond reading `/proc` and `/sys`. The fields
add about 0.18 CPU-s to each snapshot. They did not move timed walls: an A/A with telemetry on vs
off (`ZEEBRA_CPU_CONTEXT_TELEMETRY=0` omits them) gave off/on 1.004 on both MQ10 16w and Eco-12 1w,
with both CIs covering 1.0 ([`research/bench-telemetry-overhead/`](../../research/bench-telemetry-overhead/README.md)).

| field | source | meaning |
|---|---|---|
| `telemetry` | — | telemetry version; absent in older snapshots |
| `compilers_on_bench`, `compilers_elsewhere` | `/proc/<pid>/comm`, `/proc/<pid>/status` `Cpus_allowed_list` | the `compilers` count split by whether the process's affinity (which reflects its cpuset) admits a bench CPU or sibling; a process whose status cannot be read counts as on the bench |
| `runner_workers_on_bench` | the same | `Runner.Worker` processes that may run on a bench CPU or sibling |
| `psi` | `/proc/pressure/{cpu,memory,io}` | `{some_us, full_us}` stall totals per resource; `full_us` is `null` where the kernel has no `full` line |
| `psi_bench_slice` | `/sys/fs/cgroup/zbbench.slice/*.pressure` | the same for the slice `tools/bench-reserve.sh run` measures in; unavailable when the slice does not exist |
| `vmstat` | `/proc/vmstat` | `pswpin`, `pswpout`, `pgscan` and `pgsteal` (summed over `pgscan_*`/`pgsteal_*`), `pgmajfault` |
| `mbm_bytes` | `/sys/fs/resctrl/mon_data/mon_L3_*/mbm_total_bytes` | machine-wide memory bandwidth counter (AMD MBM, default group); unavailable unless the owner mounts resctrl |
| `ccd_stat[]` | `/proc/stat`, `cache/index3/shared_cpu_list` | `{l3, busy, total, cpus}` per L3 domain over every online CPU; `rest_stat` is kept |
| `bench_running[]` | `/proc/<pid>/stat` field 39 | runnable tasks (`R`) whose last CPU is a bench CPU or sibling, at most 16, without the snapshot's own descendants: names a foreign task at snapshot time only. Snapshots taken before the #1148 fix can list the snapshot's own `cat` and `awk` |

`bench-job` adds the child tree's `wait4` rusage to each attempt's exit metadata (`rusage`:
`nvcsw`, `nivcsw`, `majflt`, `minflt`, `inblock`, `oublock`). `attempt_metrics` turns the snapshot
pairs into `psi` stall fractions of the attempt's wall, `vmstat` deltas, `mbm_bytes_per_s`,
`ccd_load` (busy-CPU equivalents per domain) and the maximum placement counts, and `bench-job
report` prints them per attempt under *Interference*. The per-attempt overhead A/A (#1105's
±0.5% gate), per-CPU foreign time and the pre-attempt window snapshot are not done yet; see #1105.

### Measurement modes and contamination (#968)

Every M33 figure is taken in one of two modes (plan §11.2,
[`docs/MILESTONE-COMPETITIVE-BENCHMARKING.md`](../MILESTONE-COMPETITIVE-BENCHMARKING.md)):

- **dev**: decide whether a change is faster. CCDs 1-2 reserved, children pinned to physical CPUs
  8-23 with their siblings idle. Builds, tests and agents may run on the other CCDs. Quote paired
  Zeebra ÷ Zeebra ratios with an A/A control. A dev-mode absolute wall is never published as a
  competitive result.
- **publication**: Gate D and the competitive scoreboard. Same placement plus an exclusive
  `benchlock`, no compiler or linker process, no active `Runner.Worker`, no running container
  (#2225), and load under 4 on the
  non-bench CPUs. The clock is fixed if #954 qualifies, otherwise boost, recorded, and the same for
  every arm.

**Pinned beside other sessions** (#1856, owner decision 2026-12-12). Publication mode's start
conditions are machine-wide, so on a night when other agents build it never starts, though the
reserved CCDs are clean by the per-attempt rules. A dev-mode session may therefore be published
under this label, for **paired ratios only**:

- It ran on whole reserved CCDs, and the ratio's two arms ran in that one session, paired per row.
- Every attempt behind the ratio passed the three per-attempt rules in the table below (sibling,
  foreign time, clock), and the session is not void.
- The document says "pinned beside other sessions" beside the ratio, where it would say
  publication mode.

An absolute wall or memory figure from such a session stays a development figure, and one that is
published still needs publication mode. This is a label on a dev-mode session, not a third value
of a job's `mode`; `bench-job` and `bench_contamination.py` are unchanged.

The two modes are also built differently; see *Which profile a figure is built with* below.

`tools/bench_contamination.py` holds the rules, so every runner journals the same verdict:

| rule | dev | publication |
|---|---|---|
| any SMT sibling of a bench CPU > 5% busy over the attempt (all of it is foreign) | contaminated | contaminated |
| bench CPUs in aggregate > 5% foreign: (busy − child's own CPU time) / total | contaminated | contaminated |
| bench median clock > 3% off the median of its group (in `bench-job`, one arm of one cell: instance, worker count, arm; and, from #999, clock source) | contaminated | contaminated |
| busy-CPU equivalents on the non-bench CPUs ≥ 4 | — | contaminated |
| a compiler/linker, a `Runner.Worker`, a running container, or another `benchlock` owner in either snapshot | — | contaminated |
| more than 20% of a session's attempts contaminated | session void, rerun whole | same |

Contaminated attempts are kept, flagged and excluded from verdicts. The thresholds are the plan's
starting values. Calibration may tighten them, and loosening one takes an owner decision on #965.
Bench CPUs are judged in aggregate because `/proc/stat` cannot attribute a CPU's busy time to a
process. Without the child's CPU time, the bench rule is skipped and the verdict notes it.

The runner's interface, per attempt and per session:

```python
import bench_contamination as bc            # tools/ on sys.path
m = bc.attempt_metrics(before, after, own_cpu_s=ru.ru_utime + ru.ru_stime)  # snapshots as dicts; ru from os.wait4
v = bc.attempt_verdict(m, mode="dev", session_median_khz=None, owner="zb-968")
#   -> {"contaminated": bool, "reasons": [str], "notes": [str]}
s = bc.session_verdict([m, ...], mode="dev", groups=[workers, ...], owner="zb-968")
#   -> {"attempts": [verdict...], "contaminated": n, "total": n, "void": bool, "median_khz": {...}}
bc.publication_refusals(snapshot, owner="zb-968")   # [] when publication mode may start
```

The same functions are available from the command line:

```sh
tools/bench_contamination.py attempt before.json after.json --own-cpu-s 9.8 --mode publication
tools/bench_contamination.py session metrics.jsonl --mode dev   # lines {"metrics": ..., "group": 16}; rc 1 void
tools/bench_contamination.py check --mode publication --cpus 8-23 --owner zb-968 --wait 3600 --poll 60
```

`check` exits 0 when the mode may start, 1 when it is refused (the JSON names each reason), and 2
when the snapshot failed. Dev mode always passes `check`: it records the context and refuses
nothing. Publication mode re-polls every `--poll` seconds until `--wait` runs out. Before the
first attempt nothing of ours is running, so `check` uses machine-wide `load1`, which is the
stricter reading. `bench-job` reads the load between its own attempts differently (*Modes*).

Calibration is pending: an A/A and a 5% A/B on Eco-12 1 w and MQ10 16 w under idle, build,
memory-bandwidth and fixed-clock conditions, run as `bench-job` jobs (`research/m33-calibration/`). Until it
does, nobody has measured which conditions dev mode tolerates.

### Which profile a figure is built with (#1173)

`Cargo.toml` has two optimized profiles (`docs/guide/development.md`, *Build configuration*, has the
build times and the measured runtime gap). **Both modes build with `release`** since #1459: a
development or milestone build has to finish in about ten minutes, and the fat build does not.

| profile | build | used for |
|---|---|---|
| `release` (`lto = "thin"`, 16 codegen units) | `cargo build --release …` | every dev read, and publication reads from M37 on. A rebuild is about 80 s |
| `release-fat` (`lto = "fat"`, 1 codegen unit) | `cargo build --profile release-fat …` | the build every figure up to M36 was taken under. Still accepted for publication; build it only when the owner asks for a final read, because one example takes 13 to 80 minutes on one core |

Rules that follow:

- **Both arms of a ratio are one profile.** A thin-against-fat ratio measures the profile, which is
  #1171's subject and nobody else's. `tools/bench-job` refuses a publication job whose stamped arms
  differ.
- **A comparand head-to-head is one profile on both sides.** The provisioning scripts build the
  Rust comparand drivers with `--profile release-fat` by default
  (`docs/guide/external-engines.md`); a driver set beside a `release` Zeebra arm is rebuilt with
  `--release` first. A comparand that links no Zeebra code carries no stamp, so this one is the
  caller's to check.
- **A `release` figure is not comparable with a `release-fat` one in absolute terms.** M36 and
  earlier are `release-fat`. A document that sets the two side by side declares it
  (**Across profiles:**, `docs/research/external-comparison-protocol.md` §10.4).
- **`cargo bench` inherits `release`.**
- **Multi-limb field work loses 20–39% under `release`** in #1171's read (#1350 re-measures it). A
  figure on BN254, BLS12-381 or the 68-bit primes says which profile it is.
- **Binaries built before #1173 merged are fat-LTO builds**, whatever their path says: `release` was
  the fat profile then. A read in flight across the merge measures the binaries it already built
  and is unaffected; rebuild after rebasing over it and `target/release/` is the thin build.

The profile is read from the binary, not taken from the caller. Every artifact linking `zeebra`
embeds a `zeebra-build-profile: profile=…; opt-level=…; lto=…; codegen-units=…;
debug-assertions=…; incremental=…; rustflags=…` line (`src/util/build_profile.rs`), and
`tools/bench-job submit` reads it:

- A **publication** job is refused at submit unless every Zeebra arm's stamp reads `opt-level=3`
  with either `lto=thin; codegen-units=16` or `lto=fat; codegen-units=1`, and names the profile its
  manifest declares in `build.profile`. Any other build (no LTO, a lower `opt-level`, an override
  the stamp could not resolve) never produces a publication figure. The job is also refused when
  its stamped arms do not all carry the same settings (#1459). A pre-#1173 `release` stamp passes
  as the fat build it was.
- A **publication** job is also refused when a stamp ends with `; shape-set=m34-narrow`: a
  `m34_matrix` built with `--features m34-narrow-shapes`, which has only the kernel rows' shapes
  (#1574). Dev mode takes it and records the stamp.
- A Zeebra binary with **no stamp** — built at a commit before #1173, without having called
  `build_profile()` — cannot be verified and is refused too, unless the arm says why in
  `build.profile_unverified` (a sentence: the commit, and how it was built). A frozen baseline at an
  older commit is the intended use. The report then prints `unverified: <reason>` for that arm.
- A comparand arm (`build.comparand`) carries no Zeebra stamp and is accepted on its provenance; if
  it does embed one, the same settings rule applies.
- In **dev** mode none of the rules above refuses a job. In both modes the stamps are saved in the
  job directory as `builds.json`, `report` prints them in the provenance table as *built as*, and
  `scoreboard` writes the stamp, when there is exactly one, as the row's `environment.build`.

Check a binary by hand with `strings -a <binary> | grep zeebra-build-profile`.

#### Incremental compilation (#1629)

Build a measured binary with `CARGO_INCREMENTAL=0`, in an empty target directory. The development
workstation's shells export `CARGO_INCREMENTAL=1`, which overrides the profile and makes a
`--release` or `--profile release-fat` build incremental. Under `release` that binary read 5–18%
slower on rows of 9 to 11 variables, and a ratio against a non-incremental arm is not a measurement
of the commit ([`1626-main-vs-z0.md`](../research/1626-main-vs-z0.md)).

The stamp records it as `incremental=true` or `incremental=false`, resolved as cargo resolves it:
`CARGO_INCREMENTAL` when set (only `1` turns it on), else the profile's `incremental` key, which is
`false` under `release` and `true` under `dev`. `tools/bench-job submit` reads it in **both** modes,
because #1626's arms were a dev job:

- A job that sets an `incremental=true` arm beside an `incremental=false` one is refused.
- A **publication** job is refused on any `incremental=true` arm, alone or not.
- A **dev** job that reads the incremental build on purpose says why on that arm, in
  `build.incremental_deliberate` (a sentence). Publication mode has no such key.
- A stamp written before #1629 has no `incremental=` field, and that is read as *not recorded*,
  not as `false`. The arm is accepted, so a baseline frozen earlier still pairs with a new arm
  (M39's Z0, `6cf14a21`, is one). Beside an arm that does record the setting, `submit` prints a
  `note:` naming it and `report` prints `incremental compilation differs: …` under the provenance
  table. How that binary was built is then the caller's to check. `report --json` carries each
  arm's reading as `provenance.arms[].incremental`.

Two limits. A `build.incremental` set in a cargo config file is not visible to a build script, so
the stamp reads the profile's value there; nothing in this repository sets it. And for a binary
with no field, the symbols still tell: cargo hashes the profile into the crate hash, so an
incremental build's mangled names differ from a non-incremental build's of the same commit
(`nm <binary> | grep -m1 zeebra`, compared with a build whose setting is known;
[`1626-main-vs-z0.md`](../research/1626-main-vs-z0.md) §1).

### Fixed clock (#954)

A serial process boosts to about 4.5 GHz, while a 16-worker run sits at the all-core clock. So a
Zeebra-16 ÷ comparand-1 ratio carries a frequency term of about 1.14x that has nothing to do with
the algorithm. `tools/bench-clock.sh` is opt-in and root-gated:

```sh
tools/bench-clock.sh status              # rc 0 fixed, 1 not fixed, 2 inconsistent
sudo tools/bench-clock.sh fix 3900       # boost off, min = max = 3900 MHz on CPUs 8-23,72-87
sudo tools/bench-clock.sh restore        # boost and every CPU's own min/max back
```

It runs only when you name a subcommand. `fix` and `restore` refuse without root (rc 77). `fix`
records the prior state in `/run/zeebra-bench-clock` before it writes anything. It rolls back a
write that fails or that the kernel clamps, and it refuses a second `fix` until `restore`. A fixed
clock is shared machine state, like a CCD reservation, so restore it when the session ends. A
reboot also clears it. `cpu-context` records the result as `"clock":"fixed@3900"`. Pick a figure at
or below the 16-worker all-core clock (about 3.99 GHz, #827).

Optional root step, so that a session does not need an interactive `sudo`. It is separate from
the script and fully reversible:

```sh
sudo install -D -o root -g root -m 0755 -t /usr/local/libexec/zeebra tools/cpu-context.sh tools/bench-clock.sh
echo "$USER ALL=(root) NOPASSWD: /usr/local/libexec/zeebra/bench-clock.sh fix *, /usr/local/libexec/zeebra/bench-clock.sh restore" \
  | sudo tee /etc/sudoers.d/zeebra-bench-clock
sudo chmod 0440 /etc/sudoers.d/zeebra-bench-clock && sudo visudo -c
# undo: restore if fixed, then
sudo rm -r /etc/sudoers.d/zeebra-bench-clock /usr/local/libexec/zeebra
```

Install a root-owned copy. A sudoers entry that names the checkout's own file would let anyone who
can edit the checkout run code as root. No boot-time unit is installed: the fix is per session, by
design. Reading RAPL energy as a user needs a similar step (`chmod 0444` on
`/sys/class/powercap/intel-rapl:0/energy_uj`, undone by a reboot). Until someone takes it,
`rapl_uj` stays `null`.
### Catalog records for generated rows (#1442)

`m34_matrix` reads `corpus-instance-v1` records. Generated rows are turned into records by
`tools/campaign_record.py`:
- Katsura, Eco, Cyclic and Noon up to 16 variables;
- Reimer, from `m33_qualify`;
- the planted affine bilinear rows of #1034's census, as `bilinear-KxL-sS` (`K + L` equations at
  full support, the first `K` variables being the `x` block), up to 18 variables;
- the seeded MQ families, with dense planted MQ at any size `sig_f4_study --generate` builds.

**Which shapes `m34_matrix` runs (#1462).** The harness compiles one copy of every engine for each
(characteristic, variable count) it accepts, so it lists them, in `full_shapes!` in
`examples/m34_matrix.rs`:

| Field | Variables |
|---|---|
| each of the twelve fields | 2 to 16 |
| 2³¹ − 1 and 2⁶⁴ − 59 (the M34 corpora) | also 18, 20, 21, 22, 24, 25, 34 |
| GF(31) (dense planted MQ) | also 18, 20, 22, 24, 26 |
| 2⁶⁴ − 2³² + 1 and 2⁶⁴ − 353 | also 18 |

A record of any other shape is refused with `no instantiation for p = … with n variables`. To run
one, add its variable count to that field's bracket and rebuild; a shape costs about two seconds of the
release build. A test in the example fails if a record checked in under `research/` has a shape the
list lacks ([`build-time.md`](../research/build-time.md) §3).

**A narrow build for development reads (#1574).** `--features m34-narrow-shapes` compiles only the
shapes of M38's kernel rows (`docs/MILESTONE-SPARSE-LANE.md` §5) and of the nightly seed-agreement
set, listed in `kernel_shapes!`:

| Field | Variables | Rows |
|---|---|---|
| 2³¹ − 1, BabyBear, 2⁶⁴ − 59 | 9, 11, 12, 13 | Noon-9; dense MQ-11; Katsura-12, Chandrasekhar-H 12, dense MQ-12; Eco-13 |
| Goldilocks | 11, 12 | seed agreement's (`research/1334-seed-agreement`): Chandrasekhar-H 11, MQ-11, Eco-12 |

That is 14 shapes of 201. The scored 31-bit fields and the 64-bit guard are there; KoalaBear,
2⁶⁴ − 353 and the wider rungs (Katsura-13, Eco-12 and Eco-14, Chandrasekhar-H 11, 13 and 14,
Noon-10) are not, so a stage or kernel experiment reads its two families on the kernel rows and
takes the rest from a full build. With the 12 kernel shapes alone the build was about 4× faster in
CPU ([`narrow-shape-set.md`](../research/narrow-shape-set.md)).

```sh
cargo build --release --features research-sigf4,m34-narrow-shapes --example m34_matrix
```

- A record whose shape the full harness has but this build left out **fails the attempt**: the
  harness panics with `… is not compiled into this build: it was built with --features
  m34-narrow-shapes …`, so a campaign records a failure and never a typed refusal that would score
  as the engine declining the row. A shape neither set has is still the `no instantiation` refusal.
- Every reply carries `shape_set`, `full` or `m34-narrow-shapes`.
- The build stamp ends with `; shape-set=m34-narrow`, and `tools/bench-job` **refuses the binary in
  publication mode** (below). A milestone or publication read always comes from the full harness.
- Development reads only, and both arms of an A/B are built the same way: the narrow set changes how
  the example's functions fall into codegen units, the kind of change that moved figures by about
  1% in #1171.
- CI's seed-agreement set runs the narrow build; its other jobs build and test the full set. The
  example's full test module compiles only without the feature; with it, a small module checks the
  narrow set and the failure.

**Stage clocks above one worker (#1609).** (Read at 1, 4 and 8 workers against grobx in
[`m39-t-scaling-attribution.md`](../research/m39-t-scaling-attribution.md).) A forced `sig` attempt with `--stages` reports the
signature engine's four stage clocks (`bookkeeping_ns`, `symbolic_ns`, `elimination_ns`,
`interreduction_ns`) and splits elimination by who runs it:

| counter | runs on | what |
|---|---|---|
| `elimination_setup_ns` | the calling thread | a batch's rows, pivot map and lane block, before its passes |
| `claim_phase_a_ns` | the team | wall of the parallel cascade's pass against the reducer block; zero at one worker |
| `claim_cascade_ns` | the team | wall of its pass over earlier targets; `claim_announcement_waits` and `claim_final_waits` count its waits, `claim_head_pivots` its reductions by a row's head (#2457) |
| `elimination_prereduce_ns` | the team | wall of design 2's pass against the reducer block, on a batch redone after a promotion; zero at one worker |
| `elimination_settle_ns` | the calling thread | outcomes settled in signature order |

`elimination_ns` less the five is the serial pass: all of elimination's reduction at one worker,
and above one only the batches `claim_promotion_fallbacks` counts. Such a batch ran the cascade's
two passes, was abandoned at a promotion (#961), and is redone by design 2: a parallel pass, then
the serial pass in signature order.

**Reading the signature clocks (#1953).** Each stage clock measures elapsed time on
the calling thread, including time spent waiting for workers. Above one worker, three
other stages can also use the team. The switches below disable one kind of parallel
work at a time. Keep the row, route and worker count fixed when comparing them.

| Clock | Work the team can do | What stays on the caller | Control |
|---|---|---|---|
| `symbolic_ns` (#1652) | Read rows in wide rounds backed by monomial IDs | Search for reducers in order and build small rounds. Row reuse keeps the stage serial. | `--no-parallel-symbolic` |
| `bookkeeping_ns` (#1806, #1874) | Generate pairs and check them against the store at the start of a block | Select targets and settle pairs in order against changes within the block | `--no-pairs-team` |
| `interreduction_ns` (#1655) | Reduce independent tails against fixed rows in the final column-space sweep | Prepare the sweep | `--no-interreduction-team` |

For `--engine sig --stages`, check `counters.pairs_team_blocks` for the number of
parallel blocks and `counters.interreduction_team` for the sweep's thread count.
A zero here means no parallel sweep was recorded. Even when enabled, the sweep
uses at most as many workers as there are minimal elements. See [the signature
options](f4.md) for eligibility.

For the signature engine's final sweep, `--interreduction-lane` enables narrow arithmetic.
Add `--interreduction-min-column-entries 512` to require at least 512 nonzeros per column
on average before packing a small-prime matrix (#1949). The matching setting is
`SignatureTuning::interreduction_lane_min_column_entries` on both `sig` and `adaptive`.
Its default of zero preserves unconditional packing when enabled. This gate does not
affect 31-bit interreduction or elimination.

**Whole-call CPU accounting.** Divide `call_cpu_ns` by a positive `call_ns` to get
the mean number of CPUs occupied across the call. Spinning workers consume CPU too.
The process clock uses 10 ms ticks on Linux and `getrusage` on macOS. Skip the ratio
when the clock is unavailable (`null`). To separate busy work, waits and unused capacity, build the optional
instrument and request `--team-idle` on a grevlex basis call (#1953).
The flag supports `f4`, `cap16`, `sig` and `adaptive`. It can accompany
`--stages`. Route-only calls have no solve to measure.

```sh
cargo build --release --locked --features research-team-idle --example m34_matrix
"${CARGO_TARGET_DIR:-target}/release/examples/m34_matrix" --catalog "$CATALOG" --id "$ID" \
    --engine sig --workers 8 --team-idle > attempt.jsonl
python3 tools/bench_team.py attempt.jsonl
python3 tools/bench_team.py --check research/1806-team-idle/records.jsonl > stages.jsonl
```

The caller's timeline partitions the solve. Signature stages use the
[archived idle study](../research/m42-t-team-idle-count.md) names.
Conventional stages start with `f4_`, so adaptive retries can carry
both sets of stages. The conventional elimination stage includes any
fused forward and backward pass. Unmarked time goes to `other`.
Helper lifetimes and explicit waits are split at each stage boundary.
Busy time includes descheduling and unmarked waits, including mutex
contention. Spinning includes yields, which can overstate CPU usage
under load. See the [live accounting note](../research/live-team-accounting.md)
for examples and use the process CPU comparison below. Busy is wall-clock, so
under load a descheduled seat reads as busy: on unreserved CPUs at load 50–150
the shares drift up to 7 points toward busy and the CPU ratio reaches 1.35.
Read shares on reserved CCDs. The feature is kept as a diagnostics option;
keep `--team-idle` off for timing reads until a pinned paired read prices it.
Without the feature the stage and wait probes compile out.

Each output line retains the source line and attempt identity. In each stage,
`seats_ns` is team size times wall time. Busy, waiting and empty thread-nanoseconds
must sum to that capacity. A caller joining a full team shares the last seat
with a worker, so the overlapping join time drops out of waiting. Spinning
(announcement, final and helper waits) is part of waiting. Only busy time and
spinning enter the numerator of `cpu_ratio`, divided by whole-call process CPU.

The tool checks stage totals even without `--check`. That flag also returns
failure after reporting every attempt outside 0.98–1.02 or with unavailable
CPU (zero or null). For the [M42 count](../../research/1806-team-idle/README.md)
at `9b409cbc`, all 36 signature attempts pass. Running the same command on
`adaptive.jsonl` flags repetition 1 of MQ-14 BabyBear (1.027) and MQ-13
Goldilocks (1.033). Aggregating attempts first can hide these deviations.

**Team occupancy and paired overhead (#1953).** Compare busy, waiting and empty shares against the six M42 rows.
The reference is the forced signature run. Use the archived adaptive run to
exercise the check at 32 workers.

```sh
D=research/1806-team-idle
python3 tools/bench_team_compare.py "$D/records.jsonl" "$D/adaptive.jsonl" --workers 32
```

This example exits 1. All six rows agree within 1.12 percentage points, but
the two CPU failures above remain visible. Like the original tables, the tool
takes each row's lower median attempt by call duration at each worker count,
then divides its counts by measured stage wall times team size. It reports
signed changes in percentage points. A change above two points in either
direction fails. The CPU check runs on every instrumented candidate attempt.

For an overhead measurement, pair distinct arms of the same binary in one
job. Change only the counter switch. Once instrumented replies are available,
extract both arms with the job's actual arm names and compare them together.

```sh
python3 "$D/extract.py" "$JOB" --arm on > on.jsonl
python3 "$D/extract.py" "$JOB" --arm off --off > off.jsonl
python3 tools/bench_team_compare.py "$D/records.jsonl" on.jsonl --off off.jsonl
```

The tool pairs by row, team size and repetition, checking job, lane, build,
mode, engine and route. Each cell's median of paired on/off call time ratios
must be strictly below 1.005. The output includes every ratio in repetition
order. Omitting `--off` leaves overhead unmeasured. Missing cells, duplicate
repetitions, changed basis digests, flagged attempts and incomplete replies
invalidate the comparison (exit 2). Use `--workers 8` for an eight-worker
subset across all inputs. The archived counts alone cannot establish the
cost of a new instrument.

**Under `adaptive` and on the point task (#1680, #1803).** With `--stages`, an `adaptive` attempt
that took the signature route fills `stages` from the signature engine: `symbolic_ns`,
`elimination_ns` (row construction inside it), `interreduction_ns` and `total_ns`; the other
clocks there are conventional F4's and stay zero ([`f4.md`](f4.md) lists every field). A
`--task point` attempt adds `point_stages`: `basis_ns` (the grevlex call), `operators_ns`,
`sequence_ns`, `dependence_ns` (the conversion less its sequence), `extraction_ns` (the search)
and `check_ns` (the point substituted into the system).

**The remainder's stage split (#1907, #1935).** A `--stages` reply also carries
`remainder_stages`, the call outside its named stages, divided by stage. On the signature route,
`adaptive`'s or `sig`'s, the named stages are `symbolic_ns`, `elimination_ns` and
`interreduction_ns`. On conventional F4 they are all five of `stages` (`construction_ns` and
`extraction_ns` included). No research feature is needed.

| Key | What it clocks |
|---|---|
| `remainder_ns` | `total_ns` less the named stages: what the next seven keys add up to |
| `selection_ns` | sorting a degree's pending pairs and assembling its targets |
| `pairs_ns` | the pair loop of each new element: pair signatures, the product criterion, the queue |
| `criteria_ns` | the syzygy store's queries and inserts and the rewrite checks, at selection and in the pair loop |
| `extraction_ns` | turning a batch's surviving rows into elements and releasing its matrix |
| `update_ns` | ranking and enrolling new elements in the basis and its indexes |
| `setup_ns` | conventional F4 only: before the first batch, the generators normalized, the monic basis built with each element's term sort, and the pair queue seeded |
| `other_ns` | the rest: the run loop, the early stops, certification, reading the input |
| `pairs_team_ns` | the part of `pairs_ns + criteria_ns` that ran on more than one thread; zero at one worker and under `--no-pairs-team` |
| `elimination_setup_ns`, `elimination_settle_ns` | **inside `elimination_ns`**: a batch's rows, pivot map and lane block built, and its outcomes settled, on the calling thread at every worker count |
| `setup_sort_ns` | **inside `setup_ns`**, conventional F4 only: the monic basis's term sorts alone, the clock #1941's gate reads |

The issue's five terms are `selection_ns + pairs_ns` (pair generation and selection),
`criteria_ns`, `elimination_setup_ns` (matrix construction), `extraction_ns` with
`elimination_settle_ns` (row extraction) and `update_ns` (the basis update).

- **Every stage is a wall of the calling thread.** With the pair team enabled a block's first step runs
  on the team and is clocked once, from outside. That wall is divided between `pairs_ns` and
  `criteria_ns` in the ratio of the members' own clocks, summed, so the two still add up to it.
- **`criteria_ns` is read once per query**, so its clock exists only under `--stages`
  (`SigF4Options::measure_stages`, set from `F4Diagnostics::measure_stages`). Without it the pair
  loop tests one flag per pair and reads no clock, and the criteria's time is inside
  `selection` and `pairs` in `SigF4Statistics::remainder`. The other clocks are read once per
  batch or per element and are always on. A `--stages` attempt attributes time and is not a
  timing record.
- **`F4Statistics::signature_stages`** carries the same split to a library caller, filled under
  `measure_stages` and zero otherwise.
- **On conventional F4** the keys mean (#1935): `selection_ns`, `PairQueue::select_batch`;
  `criteria_ns`, `PairQueue::filter_batch` (the product and chain criteria at selection);
  `pairs_ns`, `PairQueue::push_pairs_from_leads` (Gebauer–Möller); `update_ns`, the monic insert
  and its term sort; and `setup_ns`. `extraction_ns` is zero because that route's extraction is a
  named stage, and so are the team and elimination parts. Each clock is read once per batch or
  per element. `counters` adds the pair update's always-on counts: `pair_updates`,
  `pairs_inserted`, `pair_lcms` (one per older element that is not coprime to the new one, #2201; the sparse
  update forms one per older element),
  `pair_divisibility_tests` (full tests after the prefilters), `pair_coprimality_tests` (zero
  for the sparse update) and `pair_prefiltered`, the divisibility tests a degree or support-mask comparison
  decided (`F4Statistics::pair_update`), with `pairs_considered` and `inserted_terms`, the terms
  sorted on insert.

**The stage heartbeat (#1907).** `--heartbeat FILE` has the attempt write its stage clocks to
FILE every `--heartbeat-s` seconds (default 10) while it runs, so an attempt killed at its wall
or its memory ceiling leaves its last split. M42's two selected-tier stops returned no reply at
all.

```sh
m34_matrix --catalog c.json --id ID --engine adaptive --workers 32 --stages \
  --heartbeat /path/beat.json --heartbeat-s 10
```

| Key | Meaning |
|---|---|
| `schema` | `zeebra-stage-heartbeat-v1` |
| `seq`, `pid`, `elapsed_ns` | the beat's number, the process, and the time since the heartbeat started |
| `engine` | `signature` or `f4`; `null` until an engine has published |
| `open_stage`, `open_stage_ns` | the stage running now (`selection`, `symbolic`, `elimination`, `pairs`, `interreduction`; `batch` on conventional F4) and how long it has run |
| `published_ns` | `elapsed_ns` when the engine last handed over its clocks |
| `counts` | `batches`, `degree`, `basis_elements`, `pending`, `targets` |
| `stages`, `remainder_stages` | the clocks so far, under the reply's keys; `remainder_stages` on the signature route only |

- **A beat is whole or absent.** Each one is written to `FILE.tmp` and renamed over FILE, so a
  kill between two writes leaves the earlier beat. A test kills a running attempt and parses what
  it left (`grobner::stage_heartbeat`).
- **The clocks are those of the last stage boundary**, and `open_stage_ns` is the time since it:
  a batch that outlasts many intervals still shows which stage it is in. The stage in flight is
  not in `stages` yet; add `open_stage_ns` to it.
- **Give `--stages` with it.** Without, the beat holds the always-on clocks and `criteria_ns`
  stays zero; conventional F4's stage clocks are all zero without it.
- **The harness's own stop carries it.** A `stopped_by: "harness"` reply (#1870) has no
  statistics; it now has the last beat as `heartbeat`.
- **Under `bench-job`** an arm names the file as `{heartbeat}` in its argv: one file per cell,
  `heartbeats/<arm>-<instance>-<workers>-<seed>-<rep>.json` in the job's directory. What the
  attempt left is copied into its exit metadata as `heartbeat`, whatever ended it.
  `campaign_manifest.py arms --stages --heartbeat` writes such arms.
- **Cost.** Without a heartbeat an engine pays one atomic load at each of a batch's four stage
  boundaries. With one it copies its clocks there, and a thread writes about 600 bytes an interval.
- A library caller starts one with `zeebra::grobner::stage_heartbeat::start(path, interval)`,
  once per process.

The tool reads the rows that `--input-only` prints, and writes a catalog that carries the
generator call, the commit, the seed and the lineage. It refuses a row whose generator text does
not match the row's contract digest. Its records give the same `normalized_input_digest` as
records built independently: the structural corpus's Katsura-9, Katsura-13 and Cyclic-7 at
2³¹ − 1, and #1334's Eco-12 at 2³¹ − 1 and 2⁶⁴ − 59.

```sh
sig_f4_study --generate --engine f4 --field gf31 --name mq-dense-26-s26 --input-only \
  | tools/campaign_record.py --tool sig_f4_study > catalog.json
m34_matrix --catalog catalog.json --id mq-dense-26-s26@gf31 --engine f4
```

`m34_matrix --engine adaptive --route-only` prints the route the dispatcher would take under the
arm's flags, with the features it read, and solves nothing: the way to ask which rows a dispatch
switch moves (`--sparse-cubic-linear`, `--no-bilinear-conventional`,
`--sparse-bilinear-conventional`, `--variable-count-rules`) before any is timed.
`research/1878-frontier-routes/census.py` runs it over a directory of cached records.

**Public gamba fixtures.** `--gamba` imports the text fixtures of
[gamba](https://github.com/gblanco92/gamba) instead. A record carries the gamba commit, the file's
SHA-256 and the parameters as the file name spells them, with no interpretation. A characteristic
that is not prime is refused, which leaves out the `-0` fixtures over the rationals.

```sh
R=f18c2db3a288f20f63f752b44e0171cf1cb86163
curl -fsSO https://raw.githubusercontent.com/gblanco92/gamba/$R/examples/reimer6-15.txt
tools/campaign_record.py --gamba reimer6-15.txt --revision $R --same-as zeebra.json > catalog.json
```

`--same-as` requires each fixture to have the equations of a record in that catalog, up to variable
names and generator order, and gives it that record's lineage, so one system is not counted as two
independent ones. At the commit above, all 32 classical fixtures tried match `m33_qualify`'s rows:
Reimer 5–9, Cyclic 7–10, Eco 10, 12, 13 and 15, and Katsura 10, 12 and 15, each at 32003 and
2³¹ − 1. The corpus is GPL-3.0, so do not commit its fixtures, or catalogs made from them, here.

### Signature rounds

With `--engine adaptive --stages`, `m34_matrix` adds `signature_attempt` whenever
the signature engine ran (#1947). It includes `wall_ns` for that attempt alone,
`peak_live_bytes` for the largest charged batch including a refused live-byte charge,
`stop` (the debug text of the budget error or null) and `batches`. The top-level
route still identifies a fallback. The conventional retry retains its own counters.
The forced `sig` research arm emits the same array as `signature_batches`.

Every item describes one queue round at `degree`. `entries` counts dequeued inputs
and pairs before filtering. `selected` counts targets after selection, including
inputs and excluding promoted reducers. A fully rejected round has no matrix,
so the array can be longer than the number of reduced batches. `rows`, `columns`,
`reducer_rows`, `matrix_entries`, `peak_live_bytes`, `zero_rows`, the five
`rejected_*` counters and the bookkeeping, symbolic and elimination clocks in
nanoseconds refer to that round alone. `pending` is the queue length afterwards.
`wall_ns` includes work outside these stages. A final `completed: false` record
contains only the counters reached before the error. A stop between rounds
creates no extra record. Live bytes exclude team scratch and process overhead.
Without stage measurement the adaptive engine collects no series.

### The challenge campaign's manifest and tiers (#1441, #1442)

`research/1442-campaign/manifest.json` names the campaign's rows and its tiers.

```sh
tools/campaign_manifest.py check
tools/campaign_manifest.py catalog --bin target/release/examples --gamba DIR > catalog.json
tools/campaign_manifest.py flags --tier discovery --engine adaptive   # m34_matrix flags, then job limits
```

`catalog` needs the `sig_f4_study` (with `--features research-sigf4`) and `m33_qualify` examples in
`--bin`. Without `--gamba` it skips the pinned gamba fixtures. Generated MinRank
pencils need neither binaries nor external files.

M41's rows (#1731) carry a `split`, `development` or `confirmation`, declared before any run. Its
permutation-model rows have the source kind `permutation` and need no binary: since #2532 the
equations are frozen data, one `corpus-instance-v1` record per row in
[`research/1442-campaign/catalog/`](../../research/1442-campaign/catalog/), written once by
`tools/campaign_manifest.py freeze-catalog`. `check` reads each record and refuses a row whose
digest is not the manifest's frozen identity; nothing rebuilds a row here, each record names the
commit of the generator that wrote it, and point verification of a frozen `T-PT1` row is
evaluation of the catalog's own equations at the point. The generators themselves moved out of
this repository with the model implementations (#2533).

### Planted MinRank pencils (#1789)

`tools/minrank_pencil.py` plants a linear-pencil MinRank instance from its name,
`m<m>-n<n>-k<K>-r<r>-s<seed>@<gf31|gf32003|m31>`: M(x) = M0 + x1 M1 + … + xK MK of size m × n
with rank M(x\*) = r at a recorded x\*. m and n stay below 15, under every MinRank-based
signature's matrix side. `tools/minrank_corpus.py` writes each pencil in three modellings as
`corpus-instance-v1` records, the row `minrank-<ks|minors|sm>-<pencil>`: Kipnis–Shamir, the
(r + 1)-minors, and support minors. Each states its convention in its record and in the tool's
docstring, and every modelling names x1..xK first.

```sh
tools/minrank_corpus.py catalog minrank-sm-m5-n5-k4-r2-s1@gf31 > catalog.json   # m34_matrix --catalog
tools/minrank_corpus.py ms minrank-sm-m5-n5-k4-r2-s1@gf31 > in.ms               # msolve input
tools/minrank_corpus.py planted minrank-sm-m5-n5-k4-r2-s1@gf31                  # the planted assignment
tools/minrank_pencil.py verify --pencil m5-n5-k4-r2-s1@gf31 --point X1,...,XK
```

`verify` checks rank M(x) ≤ r by elimination on the matrices, sharing no code with the equations;
it exits 0 for a point, 1 for any other and 2 for a request it cannot read. A point of any modelling is checked by its
first K coordinates. `research/1789-minrank/smoke.py` runs the small rungs against msolve and
Singular.

The [planted MinRank ladder](../research/minrank-modellings.md#discovery-ladder-1789)
uses the `minrank-pencil` source. The row id is the generator input. To rebuild a single
frozen basis row and check its identity, run

```sh
tools/campaign_manifest.py catalog --row minrank-ks-m5-n4-k6-r2-s1@gf31 > pencil.json
```

| Tier | Wall | RSS ceiling | Solver admission |
|---|---:|---:|---|
| `default` | 30 min | 64 GiB | the library's own limits |
| `discovery` | 30 min | 64 GiB | raised, below |
| `selected` | 4 h | 256 GiB | raised, below |
| `selected-384` | 4 h | 384 GiB | raised, below |

- **A default-options refusal is its own observation.** It is recorded under `default`, never mixed
  with a campaign-tier attempt.
- **The raised limits are set so that the wall or the RSS ceiling binds.** The live budget and the
  conversion budgets equal the RSS ceiling, the matrix side is 100,000,000, and the conversion
  dimension is 40,000, above Cyclic-10's 34,940.
- **The solver's wall is 1/30 inside the job's**, so a solver that reaches its check returns a typed
  stop before the harness kills it. A batch in progress can still overrun it.
- **The RSS ceiling goes to `run.limits.rss_bytes`.** The 16 GiB guard of earlier records is too low
  for either campaign tier.
- **`selected-384` is a separate tier, not a larger `selected`** (#1729). A rung that stopped on
  the 256 GiB ceiling alone may be re-attempted once under it. No row names it as its first tier,
  and a record made under it is labelled with its name.
- **`flags` prints `run.limits` with a cgroup cap**, `memory_max_bytes`, 1/16 above `rss_bytes`
  (*Enforcing a memory ceiling*, below the guard's table).
- **One ceiling, three readers.** An arm's argv may name the job's `rss_bytes` as `{rss_bytes}`, so
  `m34_matrix --memory-ceiling {rss_bytes}` (#1730) derives the solver's own limits from the
  ceiling the guard and the cgroup enforce. The tiers' explicit admission flags still stand where
  a tier states them.
- **These are budgets, not authorization.** A `selected` attempt needs the exclusive lock, `TMPDIR`
  off tmpfs and the owner's go-ahead for each run (#1441).

### Forced-route arms and the 32-worker presets (#1803, M42)

M42 reads the dispatcher against its own alternatives: on every panel row and at every count, the
dispatcher's call beside the fastest forced route (the plan's regret rule, packages R and W).
`arms` writes the `bench-job` manifest that holds every one of those arms for the rows named.

```sh
tools/campaign_manifest.py arms --row chandrasekhar-h-6@wide64 --row pt-feistel-mimc-r3@w59 \
  --matrix /path/m34_matrix --commit SHA --inputs DIR --agent "$(scripts/agent/zb-claim.sh id)" \
  --issue 1803 --budget-s 3600 > manifest.json        # rc 0 written, 2 refused or unreadable
```

| Arm | `m34_matrix` flags | Rows |
|---|---|---|
| `dispatcher` | `--engine adaptive` | every task |
| `graded-signature` | `--engine sig` | every task |
| `graded-conventional` | `--engine f4` | every task |
| `conversion-classical` | `--engine adaptive --conversion classical` | `T-GB-conv`, `T-PT1` |
| `conversion-wiedemann` | `--engine adaptive --conversion wiedemann` | `T-GB-conv`, `T-PT1` |

- **The graded routes are the two the dispatcher picks between.** `sig` is the signature engine and
  `f4` is conventional F4 with the caller's options, the dispatcher's `Shipping` route.
- **The conversion is forced separately from the graded route.** It starts from the same reduced
  basis whichever route made it, so the fastest pair is the fastest graded route plus the fastest
  conversion route. `--conversion adaptive|classical|wiedemann` sets
  `FglmOptions::conversion_strategy`; `adaptive`, the default, is the conversion's own choice, and
  it is refused on the `gb` task. `--conversion-team` adds `--wiedemann-workers {workers}` (#1779),
  so a binary without that flag cannot run it. For a direct `m34_matrix` lex or point run,
  the scalar Wiedemann team is reused at 25,000 cells a member (#1969, the default since M45);
  `--parked-products CELLS` sets the gate and `--no-parked-products` spawns a team per product.
  `--no-moment-certificate` certifies by forward evaluation, as before M45. The classical walk's
  dependence stage takes its team from the size rule (#2374, the default since M46;
  `--sized-dependence-team` spells it out) unless `--dependence-workers N` asks for a fixed team
  or `--no-dependence-team` for one thread; the last of the three given stands, and under `--stages` the lex task's
  `fglm.dependence_team` is the team asked for on a classical walk.
- **A conversion can be read with the basis outside the clock (#1963).**
  `m34_matrix --task gb --write-basis FILE` writes the reduced grevlex basis as a record's
  `equations`, monic and in the digest's order, so the bytes depend on the basis alone.
  `--task lex --frozen-basis` (or `point`) on a record whose generators are that basis runs no
  engine: `call_ns` is the conversion, and `frozen_basis_sha256` is the generators' digest, to hold
  against the digest the basis was frozen under, since FGLM trusts its input. Reading a large
  basis can set the process's peak RSS, so the reply carries `pre_call_peak_rss_bytes`.
  `research/1963-conversion-ladder/manifest.py freeze` wraps the file as a record and pins it.
- **Every arm states the tier's limits** (`--tier`, default `discovery`) and runs at every count of
  the preset. The binary is `m34_matrix` built with `--features research-sigf4`, which `sig` needs.
  `--stages` adds the stage clocks, so the job then attributes time and is not a timing record.
- **The preset is 1, 8, 16 and 32 workers** on whole CCDs with SMT siblings idle (`run.placement:
  "whole-ccd"`, `run.cpus` `8-39`, CCDs 1-4). No scored M42 read is whole-box: 32 workers take four
  CCDs and leave four to other agents.
- **More than 32 workers needs a reason.** `bench-job submit` refuses a manifest with a count in
  `run.workers` above 32 unless `run.workers_reason` states why; `arms --workers-reason TEXT`
  writes it. A whole-box session (above) still needs its window as well. `arms --park LIST`
  writes `run.session` and `run.park` for the 56-worker arm (*The 56-worker arm*, above).

### The 9-limb lane's switches (#1817)

`m34_matrix` sets the wide lane's two switches ([F4 guide](f4.md)), which are off at every preset
and do something only over a field the lane is offered, such as BN254 Fr or BLS12-381 Fr. They
follow the adoption-read switches below: a `--no-` form, and `true`, `false` or `null` in every
reply.

| Flag | Option | Arms it reaches | Reply field |
|---|---|---|---|
| `--wide-lane`, `--no-wide-lane` | `SignatureTuning::wide_lane` | `adaptive`'s signature route, `sig` | `wide_lane` |
| `--wide-lane-min-reuse N` | `SignatureTuning::wide_lane_min_reuse` (library default 4) | the same | `wide_lane_min_reuse`: `N`, or `null` without the flag |
| `--f4-wide-lane`, `--no-f4-wide-lane` | `F4Lanes::wide_lane` | conventional F4, serial pass | `f4_wide_lane` |

- **A read has three arms:** `--no-wide-lane`, `--wide-lane` (the reuse rule at 4) and
  `--wide-lane --wide-lane-min-reuse 0`, which forces the lane on every batch.
- **`sig` says whether the lane ran:** `lane_batches` beside `batches`. Forced, the two are
  equal; with `--no-wide-lane` over such a field `lane_batches` is 0. The `adaptive` arm and
  conventional F4 report no such count.
- **`--wide-lane-min-reuse` is its own flag.** `--lane-min-reuse` sets the 31- and 64-bit lanes'
  thresholds and not this one, as `--lane16-min-reuse` is the small lane's.
- **`--f4-wide-lane` runs under `F4Lanes::forward_lane_min_reuse`** at its preset value (40),
  which no flag sets, as `--f4-lane64` does.
- **Over a field with no wide lane the flags do nothing,** and none changes a basis: tests in
  `examples/m34_matrix.rs` hold the digest equal across the three arms at both pairing fields.
- **Peak memory** is `call_peak_rss_bytes` in the reply. The lane's working row is 72 bytes a
  column per worker against the field's 32.

### Adoption-read switches and the point routes (#2292, M45)

M45's adoption reads hold a switch to one binary: `on ÷ off` from two launches of the same
`m34_matrix`. Six switches of the frozen list
([`m45-a-baseline.md`](../research/m45-a-baseline.md) §3) had no flag there, and the point task
could not reach the first-point orchestrator or the projection.

| Flag, with its `--no-` form | Option | Arms it reaches | Reply field |
|---|---|---|---|
| `--coprime-stop` | `SignatureTuning::coprime_stop` (#1538) | `adaptive`'s signature route, `sig` | `coprime_stop` |
| `--shared-lane-reducers` | `SignatureTuning::shared_lane_reducers` (#1595) | `adaptive`'s signature route, `sig` | `shared_lane_reducers` |
| `--dense-quadratic-fewest-fl` | `F4Reduction::dense_quadratic_fewest_fl` (#997) | conventional F4 | `dense_quadratic_fewest_fl` |
| `--promote-first` | `F4Reduction::promote_first` (#1423) | conventional F4 | `promote_first` |
| `--uncounted-forward` | `F4Reduction::uncounted_forward` (#1818) | conventional F4, serial pass | `uncounted_forward` |
| `--f4-lane64` | `F4Lanes::prime64_lane` (#1409) | conventional F4, serial pass | `f4_lane64` |

- **M46's rules are a group** (#2459). `--no-m46-rules` clears the seven switches that
  milestone turned on (the four shape rules of [`f4.md`](f4.md), `uncounted_forward` and the
  two forward lanes), which is its read's `off` arm; each rule also has its own flag and
  `--no-` form, and a switch's own flag wins over the group's. The reply's `rules` names the
  flags given.
- **Each field is `true`, `false` or `null` in every reply.** `null` means neither form was given
  and the library default stands, so an `off` arm should pass the `--no-` form: its record then
  says `false` whatever the default becomes.
- **`--f4-lane64` is not `--lane64`.** `--lane64` sets the signature engine's 64-bit lane and
  `--f4-lane64` conventional F4's; `--lane31` sets both engines' 31-bit lanes. The conventional
  lanes run under `F4Lanes::forward_lane_min_reuse` at its preset value (40), which no flag sets.
- **`sig --stages` reports whether the coprime stop fired:** `counters.coprime_stop`,
  `coprime_stop_checks` and `coprime_stop_products`.
- **None of the six changes the basis,** and a test in `examples/m34_matrix.rs` holds the digest
  equal with each on and off.

`--point-route` picks the entry point `--task point` calls, on the `f4`, `cap16` and `adaptive`
arms. Every reply records it as `point_route`.

| `--point-route` | Calls | Returns a basis |
|---|---|---|
| `orchestrated`, the default on these arms since #2329 | `first_point::solve_with_control` (#1981): the propagation probe, then the complete route `solve_one` runs | no |
| `complete`, the default on every other arm | the arm's grevlex basis, FGLM, `solve_from_lex_basis` | yes: `basis_sha256` is the lex basis' |

The default follows the library's: `solve_one` opens with the probe since M45
([solving-systems.md](solving-systems.md#the-probe-before-the-complete-route)). A point row that
needs the lex basis' digest, or the harness's own stage clocks, asks for `--point-route complete`.
`--frozen-basis` has no engine to hand the library and stays on `complete`.

The `projected` and `orchestrated-unprojected` routes left with the fill-gated projection
(#2329, [`m45-s-point.md`](../research/m45-s-point.md) §3).

```sh
m34_matrix --catalog c.json --id poseidon2-air-chain-1@babybear --engine adaptive --workers 8 \
  --task point --point-route orchestrated
```

The `orchestrated` route replies with:

- **`point_outcome`**: `found`, `none` or `unknown`, and **`point_reason`**: null for a point, the
  certificate for `none` (`Inconsistent`, `NoBaseFieldPoint`), the stop for `unknown` (`Budget`,
  `BoundReached`, `Inapplicable`, `Rejected`). `point` keeps the complete route's words (`found`,
  `none`, `inconsistent`) and is null for `unknown`, so a reader of `point` never takes an
  unfinished attempt for an answer.
- **`point_returned_by`**: the route whose answer the reply carries: `propagation` or
  `complete`.
- **`coordinates`** and **`point_verified`**: the library checks a point against the original
  generators after lifting it, and the harness substitutes it again, outside the call's clock;
  `point_check_ns` is that substitution's time. A point that failed would be
  a `stopped` reply with a `PointRejected` error.
- **The clocks.** `call_ns`, `call_cpu_ns` and `call_peak_rss_bytes` cover the whole call.
  `orchestrated` adds `probe_limit_ns` (a fiftieth of `--wall-s`, the probe's wall limit),
  `point_attempts`, one object a route tried, in order: `route`, `outcome`, `reason`, `wall_ns`,
  and `point_probe`, the probe's `stop` (null when it returned the point), `work` and
  `work_limit` in term evaluations. Under `--stages` it adds `point_stages` from the library's
  own clocks: `probe_ns` and the complete route's six. There is no `grevlex_ns`, `fglm_ns` or
  `search_ns`.
- **`status`** is `complete` for `found` and `none`. An `unknown` is `stopped`, with a
  `TimeBudgetExceeded` error (`stop_class` `timeout`) when the budget stop came at the wall,
  the complete route's own error when it returned one, and `Unknown(REASON)` otherwise.
- **Options.** The arm's F4 options and the conversion flags (`--conversion`,
  `--wiedemann-workers`, `--memory-ceiling` and the rest) reach every route.
  `--no-moment-certificate` and the parked-products flags are `FglmControl` settings and
  reach both routes. `--wall-s` is the orchestrator's wall; the harness's own stop
  (`--wall-grace-s`) bounds the rest.

### Comparand arms under a tier (#1907, M43)

M43's comparand rule: a comparand runs the rung Zeebra attempted, under the same tier, whether
Zeebra completed it or not, and at the worker count it was fastest at on the rung below.
`comparand-arms` writes the `bench-job` manifest of those attempts.

```sh
. tools/external/env.sh
tools/campaign_manifest.py comparand-arms --row mq-full-16-s0@m31 \
  --comparand grobx=8 --comparand msolve=32 --tier selected \
  --runner /path/comparand_arm --commit SHA --inputs DIR \
  --agent "$(scripts/agent/zb-claim.sh id)" --issue 1910 --budget-s 30000 > manifest.json
```

`msolve` is msolve as it ships, which from 0.12.0 on is its signature-based F4;
`--comparand msolve-f4=32` is the same binary with `--signature-f4 0`, the classical F4 (#2256).

Each arm is `examples/comparand_arm` (built with `cargo build --release --example
comparand_arm`), which reads the `corpus-instance-v1` record `m34_matrix` reads and runs one
comparand on it:

| Arm | Runs | Limits it is given |
|---|---|---|
| `grobx-gb-<tier>` | `grobx-driver`, `order: grevlex`, `mode: raw`, `exact_reduction: true`, `digest_only: true`, `announce_solve: true` | `--workers`, and the wall and ceiling as its own deadline and budget |
| `msolve-gb-<tier>` | `msolve -g 2 -l 2 -t W` | `--workers`; msolve has no limit of its own |

- **The limits are the tier's**: `--wall-s` is its `solver_wall_seconds` (1,740 s at `discovery`,
  13,920 s at `selected`) and `--rss-bytes` its `rss_bytes` (64 GiB, 256 GiB). The runner's
  supervisor (`zeebra::grobner::external::Supervisor`) samples the comparand's own process and
  kills it at either, so both stops are typed and the runner still exits 0. The job's wall and
  cgroup cap (`run.limits`) bound the runner and the comparand together from outside.
  `bench-job`'s `rss-guard.sh` watches the runner, which is small; the comparand's ceiling is the
  supervisor's and the cgroup's.
- **The wall bounds the solve, and the output has its own declared grace (#2163).** At
  `--wall-s` the supervisor reads the comparand's log. A solve that has not returned is killed
  there. One that has returned, with its own clock inside the wall, gets `--output-grace-s` more
  to write its answer (grobx's digest of the basis, msolve's basis text) and is killed at the end
  of that. "Returned" is what the comparand wrote: grobx's driver announces
  `{"event":"solve_started"}` and `{"event":"solve_returned","solve_ns":N,"stopped":S}` on stderr
  when asked (`announce_solve`), and msolve prints its F4 `TIMINGS` block, unbuffered, when F4
  returns. The wall counts from the comparand's spawn, so its parse of the input is inside it.
  Zeebra's side is the same rule: the solver wall is the engine's own deadline on the call
  (`--wall-s`, a `TimeBudgetExceeded` stop), and the digest and teardown after the call
  (`post_call_ns`, below) run in the job wall's slack.
- **`comparand-arms` declares the grace.** By default it is the slack a Zeebra arm has, the
  tier's job wall past its solver wall, less a 30 s reserve for the runner (450 s at `selected`,
  30 s at `discovery`). `--output-grace-s G` states another, and a longer one raises the job's
  `run.limits.wall_seconds` to solver wall + G + 30, so the runner always ends the attempt and
  replies. A job-wall kill of the runner leaves no reply: `bench-job` types it `timeout`, and for
  a comparand arm that is an unattributed attempt to rerun, not a time stop.
- **`outcome` is one of six**, in the reply's one JSON line (`schema: comparand-arm-v3`):

  | `outcome` | Means | `limit` |
  |---|---|---|
  | `completed` | a basis inside the limits, written inside the wall or the grace | `null` |
  | `timeout` | the solve had not returned at the wall: the supervisor's kill there, or grobx's own deadline. `solve_returned` is `false` | `wall_seconds=N` |
  | `output-unfinished` | the solve returned inside the wall and the process was killed at the end of the grace, still writing. `engine_solve_ns` has the solve; there is no digest | `output_grace_seconds=N` |
  | `memory` | the supervisor's kill at the ceiling, or grobx's own budget | `rss_bytes=N` |
  | `refused` | the comparand does not take the rung; nothing is spawned | the bound: `characteristic<4611686018427387904` (msolve 0.12.0, 2^62), `characteristic<2^64`, `prime-field` |
  | `error` | an absent binary, a non-zero exit, an unreadable reply, or a grobx driver killed at the wall having announced no solve (a build before #2163); exit status 2 | `null` |

  `detail` says who stopped it. **Only `timeout` is a time stop.** An `output-unfinished`
  attempt finished its solve and is scored neither as a stop nor as a verified completion; an
  `error` is rerun. The reply also carries `limits` (with `output_grace_seconds`), `tier`, `workers`,
  `peak_rss_bytes` (the comparand's, not the runner's), `guarantee`, `version` and `command`.
- **Two clocks (#2027).** `process_wall_ns` is the comparand's process wall. On grobx it also
  holds the driver's `reduced-basis-v1` digest of the basis, computed on one thread after the
  solve ([`m43-a-z0.md`](../research/m43-a-z0.md) §1.1), so it is comparable with
  `m34_matrix`'s process wall and **not** with its `call_ns`. The figure beside Zeebra's
  `call_ns` is
  `engine_solve_ns`, the comparand's own clock, named by `engine_clock`: grobx's `solve_ns`,
  msolve's F4 `overall(elapsed)` (10 ms resolution). `engine_stages` keeps every figure the
  comparand printed under its own name (grobx's `parse_ns`, `solve_ns`, `basis_m33_ns`;
  msolve's `f4/<label>`). `engine_solve_ns` is `null` unless the solve returned.
  `comparand-arm-v1` records (M43 packages A, C, F and I) call the process wall `call_ns`; their
  readers take the engine clock from the log `--work-dir` kept (`research/1908-z0/tables.py`).
- **`solve_returned`** says, on any outcome, whether the solve had returned: `true` when the
  comparand reported a finished solve (msolve's F4 block is in the log, grobx replied or announced
  it without a stop), `false` when it reported its own stop or was killed at the wall inside its
  solve, `null` when nothing says (an `error`, a memory stop before any announcement).
- **Records before #2163.** In `comparand-arm-v1` and `-v2` records the wall bounded the whole
  process, digest included, and a killed grobx driver wrote nothing: read a grobx `timeout` with
  `solve_returned: null` there as unattributed, not as a solve past the wall.
- **A completion's digest.** grobx's reply gives `basis_sha256`, the `reduced-basis-v1` digest
  `m34_matrix` reports, so the two bases compare by one string. msolve's gives `basis_elements`
  from its header and no digest.
- **`bench-job` reads the same reply**: it carries `selection_outcome` (`complete`, `time-stop`,
  `output-unfinished`, `memory-refusal`, `unsupported`), and an `error` is a failed attempt. Read the frontier table's
  class from `outcome`; `selection-outcome-v1` has no word that tells a supervisor's memory stop
  from an engine's own refusal.
- **Scratch.** The comparand's input and output go to `$TMPDIR/comparand-arm-<pid>`, removed
  after the attempt. msolve writes its basis there as text, so at the `selected` tier name a
  directory on disk with `--work-dir DIR` (kept) or `TMPDIR`: `/tmp` on the bench host is RAM.
- **Only `T-GB` rows.** A converting row's comparand route is
  [`point_pipeline.py`](external-engines.md#a-comparands-whole-route-to-a-verified-point-t-pt1)'s.
- Outside `bench-job`, one attempt is
  `comparand_arm --catalog c.json --id ID --arm grobx --workers 8 --wall-s 1740 --output-grace-s 30 --rss-bytes 68719476736`.

### After the call: digest, teardown and the runner's peak (#2133, #2152)

`m34_matrix`'s `call_ns` stops when the library returns. What the runner does after that has
its own clocks in the reply:

| Field | What it covers |
|---|---|
| `call_ns`, `call_peak_rss_bytes` | the library call, and the process high-water mark when it returned |
| `digest_ns` | the `reduced-basis-v1` digest of the basis (`basis_sha256`) |
| `digest_peak_rss_bytes` | the high-water mark after the digest; above `call_peak_rss_bytes` only if the digest set a new peak |
| `digest_scratch_bytes` | under `--digest streamed`, the most key and text bytes the digest held; `null` when resident |
| `digest_order_renders` | under `--digest streamed`, the partial renders the ordering made, at least one per element (#2266); `null` when resident |
| `teardown_ns` | the drop of the basis |
| `post_call_ns` | the wall from the call's return to the reply, the three above included |
| `peak_rss_bytes`, `main_ns` | the process's peak and wall at the reply |

The default digest, `--digest streamed` (#2133), hashes the same bytes in the same order as
`--digest resident`, which renders every element's text, sorts the texts and hashes them. It
orders the elements by 256-byte windows of their text, deepening only where windows tie, and
then renders and hashes them in batches of `4 × --workers`, with rendering on `--workers`
threads overlapping the hash. Its scratch is the keys of one level plus two batches of text.
Tests in `examples/m34_matrix.rs` and `examples/support/streamed_digest.rs` hold it byte for
byte to the resident digest on generated, empty, deep-tie and large bases. On
`mq-full-16-s0@m31` at 32 workers the resident digest put the process 24.2 GiB above the call
and took 873 s; streamed set no new peak and took 178 s, with the same `basis_sha256`
([`post-call-digest-mq16.md`](../research/post-call-digest-mq16.md)). A record made before
#2133 with `digest: "resident"`, or with no `digest` field, has a `peak_rss_bytes` that can be
the digest's; cite `call_peak_rss_bytes` for the solver. The SHA-256 itself is one serial
stream either way.

A tied group's next window is not 256 bytes but the first level's key bytes shared among the
group, `256 × elements ÷ group size` (#2266). Every partial render sorts its element's terms
first, so a fixed window made two elements that agree for 30 kB cost over a hundred renders
each: on Noon-10 that was 100,258 ordering renders for 10,273 elements and a 16 s digest where
the resident one took 7 s. With the scaled window the same basis takes 16,646 renders in
the same scratch ([`post-call-digest-noon.md`](../research/post-call-digest-noon.md)). A basis
where most elements share one long prefix still deepens 256 bytes at a time.

## Submitting a benchmark job

`tools/bench-job` (#967) turns a campaign into a job an agent can submit, leave and read back
later. It keeps no service state: `drain`, below, only starts runners. The job is a directory, the result is its
[`StudyJournal`](../../tools/external/attempt_journal.py), and the runner is an ordinary process
under `bench-reserve run`. The manifest schema is in
[`docs/research/benchmark-schema.md`](../research/benchmark-schema.md) §7.

```sh
tools/bench-job submit manifest.json          # validates, copies binaries, queues; prints the job id
tools/bench-reserve.sh reserve                # the job runs inside a reservation
setsid nohup tools/bench-job run <job-id> > /buildcache/bench-jobs/<job-id>.log 2>&1 < /dev/null &
tools/bench-job status [<job-id>] [--json]     # queued, running, done, cancelled, refused, failed, interrupted
tools/bench-job cancel <job-id>               # stops within 10 s (SIGINT to the child)
tools/bench-job quiet-needed                  # rc 0 and the jobs when a build would hold a publication job
tools/bench-job build-lock -- cargo build ... # a build under the shared build lock (#1696)
tools/bench-job hours P=1970,2626 S=2627      # attempts' and builds' hours so far, by package (#2729)
tools/bench-job resume <job-id> [--force-uncancel]
tools/bench-job report <job-id> [--json] [--baseline ARM] [--bound 1.05] [--references refs.json]
tools/bench-job scoreboard <job-id> [--scored ARM] [--references refs.json] [--attempt-digests d.json] \
    [--append research/competitive/results/history.json]
tools/bench-reserve.sh release
```

**Reading a report.** `report` renders Markdown (`--json` gives the same data) from the journal
alone, through `tools/bench_stats.py` (*Statistics and verdicts* below):

- **Provenance:** job id, mode, manifest and journal SHA-256s, each arm's commit, binary SHA-256,
  declared build and the build stamp read out of the binary at submit (#1173), cpus, reservation (CCD-scoped in dev mode, exclusive in publication mode), clock governor
  the clock rule's grouping (`arm`, or `cell` for a verdict written before #996), how many attempts
  were clocked from each source (`perf-cycles`, `sampled`; from #999), and the session's median
  clock per group.
- **Attempts:** counts by status, the contaminated count (#968), session void, and whether the job
  stopped before completing.
- **Selection outcomes** (`selection-outcome-v1`, #1008): every attempt's selection-grade status,
  one of nine. It is derived from the harness status and the child's report:
  `docs/research/benchmark-schema.md` §8 gives the statuses, the child keys and the cost rules.
  - A child that exits 0 but reports a refusal or a stop is counted under that status, not timed.
  - A timeout is censored at the cap and has no completion time.
  - With `--references` (instance → digest, or the scoreboard's reference file), a matching digest
    marks an attempt verified and a different one marks it `incorrect-output`.
- **Wall and RSS, Stages, Scaling:** medians per instance, worker count and arm, over clean
  *completed* attempts only. Stages come from the child's `statistics.*_ns`. Scaling lists each arm's speedup
  over its fewest workers.
- **Ratios:** every arm ÷ the baseline arm (default: the first), paired per repetition, with a
  `regression_verdict` against `--bound`. Fewer than 9 pairs reads `stopped`.
- **Verification:** one basis digest per instance (`consistent`) or several (`DIVERGENT`), and
  every attempt that failed or was contaminated.

Contaminated attempts are listed and counted but never timed.

**Scoreboard.** `scoreboard` turns a publication-mode job into `CompetitiveRecord` rows. Each
instance needs a `competitive` block (`problem`, `problem_digest`, `family`, `task`, `field`,
`order`, `variable_count`), and each arm may name `library` and `library_version` (an arm without
`library` is a Zeebra arm). You get one row per instance, arm and worker count **that arm ran**: the
median of the clean attempts, or `failed` with no time. `--append` adds the rows to
`history.json`; then `cargo run --release --example competitive -- --write` re-renders
`COMPETITIVE.md`. Dev-mode jobs are refused.

- **Pairing.** The board pairs two rows only when `environment.commit` and `policy` are equal. Each
  competitor row therefore carries the commit of the **scored** Zeebra arm, and so does that arm's own
  row, and they share one policy. The scored arm is the job's only Zeebra arm, or the one named with
  `--scored`. Any other Zeebra arm's policy names the arm, so it never pairs by accident. A
  comparand's own version goes in `library_version`.
- **Invariants.** `--references refs.json` maps an instance to an independent reference:
  `{"basis_digest", "invariants", "checked_against"}`. A row is then timed only over the clean
  attempts whose basis digest equals the reference. It carries the reference's invariants and a
  `verification` block. If no attempt matches, the row is `failed`. An attempt's digest is the
  child's `basis_sha256`, or the entry for its id in `--attempt-digests digests.json` when the
  caller extracted the digest from output the child does not summarize (msolve, grobx). Without a
  reference, a row has no invariants: it renders but is never publishable.

**Nightly smoke.** `tools/bench-job-smoke.sh` runs submit → run → report → verify with 2 attempts
on katsura-4 in the nightly `Benchmarks run` job. Timing is ignored and no verdict is read.
GitHub CI has no performance gate. This repository has no self-hosted runner, and timings from
shared runners mean nothing. Performance campaigns stay local.

`run --next` takes the oldest queued job instead of a named one. Exit status: 0 the plan finished
(every attempt has an outcome, failures included), 3 refused (a binary, pinned file or input copy
missing or not matching its hash, *Pinned artifacts* below, or the journal's aggregate budget), 4 cancelled, 75 already running, 64 a usage or manifest error.

**`run.limits.aggregate_wall_seconds` is charged ahead, by the cap (#1856).** Before each attempt
the runner adds one attempt's cap (`wall_seconds` + `kill_after_seconds`, default 60) to the child
wall spent so far. If the sum passes the budget the job stops there as `failed` with
`stop=aggregate-wall`, and it cannot be resumed. So the budget is not "the wall the job may
spend": a 1,200 s budget with an 1,800 s attempt cap runs nothing. Size it as the wall you expect
plus one full cap; `submit` refuses a budget under a single cap. Left out, it is every attempt at
its cap.

**Draining the queue unattended (#1563).** `drain` runs queued jobs so that an agent can submit
one and leave:

```sh
tools/bench-job submit --unattended manifest.json   # or, later: tools/bench-job unattended <job-id>
tools/bench-job drain --once                        # run what can start now, then exit
systemd-run --user --unit zeebra-bench-drain --collect <checkout>/tools/bench-job drain
journalctl --user -u zeebra-bench-drain -f          # one line per job started, held or finished
```

- **Only jobs marked unattended are taken**, oldest submit first. The mark says the job needs no
  go-ahead of its own. A campaign job does (#1441), so it is submitted without the mark, and
  `unattended <job-id> --off` withdraws one.
- **It takes queued jobs and jobs stopped `mode-refused`**, which it resumes. A cancelled, failed
  or interrupted job is left for whoever reads its log.
- **A publication job starts only when its start conditions hold.** While they fail the job is
  logged as held: no reservation is taken and no `mode-refused` record is written.
- **A held job is tried again as soon as another job ends**, oldest first, before any job
  submitted later (#1623). The same goes for a job whose own run stopped `mode-refused`. So a
  held job waits for at most the one job that started while it was held, not for every job
  submitted during the pass. Jobs that are refused one after another are not restarted until the
  next pass.
- **A job's manifest decides the reservation (#2421).** When a job is about to start and nothing
  is reserved, the drain reserves the CCDs its `run.cpus` lie on (the lane it claimed, for a dev
  job being resumed): `8-23` is CCDs 1,2 and `8-39` is CCDs 1,2,3,4. A later job on other CCDs
  widens the drain's own reservation, and the drain releases it when no job is left to start. A
  reservation that already stood is used and left standing, and is never widened: a job outside
  it is held, and stays queued, until whoever took it releases it. A job that names every CCD
  without `run.session: "whole-box"` is held too. The drain never reserves the whole box, which
  only a session inside a declared window does.
- **A manifest the drain's code cannot run stays queued (#2421).** Before taking a job the drain
  expands the stored manifest with its own code, as the runner would. A manifest written for
  newer tooling (an argv field this checkout does not know, say) is logged as held with the
  reason and the checkout to update. The job is not started, so it is never left `interrupted`.
- **A pass ends when no job can start.** A job that ran to any end but `mode-refused` is not taken
  again in the pass, so one that fails to start cannot loop. Each job's output goes to
  `<jobs root>/<job-id>.log`. Without `--once` the drain sleeps `--poll` seconds (default 300)
  between passes. `--once` exits 0 when nothing is left to start and 1 when a job is still held.
- **The sleep ends early when there is work (#1698).** A `submit` or an `unattended` mark wakes the
  drain within a second. While a job waits on its start conditions (a busy machine, no window) the
  drain looks again every `--held-poll` seconds (default 30) and prints the reason once, not once
  per look. A job that its own run left `mode-refused` keeps the long poll.
- **One drain at a time** (`drain.lock` in the jobs root; a second exits 75). SIGTERM lets the job
  in flight finish and then exits; `cancel <job-id>` is what stops a job.

`<checkout>` should be one that stays on `main`: the unit runs that copy of the script, and every
runner it starts is that copy too. The checkout is what goes stale. A drain three weeks behind
`main` started jobs whose manifests named `{pinned[...]}` and left each `interrupted` at rc 64
(#2421). Keeping it current is one command, with no restart:

```sh
git -C <checkout> pull --ff-only     # the drain execs the new code before its next pass
journalctl --user -u zeebra-bench-drain -n 20 | grep -E 'started:|code on disk'
sha256sum <checkout>/tools/bench-job # its first 12 hex are the `code` of the last `started:` line
```

Between passes the drain compares the Python under `tools/` and `tools/external/` with what it
started from. Once a change has stood for two seconds (a pull writes file by file) and the new
script starts (`drain --help` exits 0), the drain execs it in place: the same process and unit,
with `drain.lock` held throughout, so no second drain can slip in. Code that does not start is
reported once and the drain keeps what it has. No job is in flight at that point, and a sleeping
drain gets there within `--poll` seconds. Each start prints `started: pid <pid> code <sha> <script>
at <HEAD>`. `systemctl --user restart zeebra-bench-drain` is still what a drain from before #2421
needs, once; a restart lets the job in flight finish first.

What code cannot see is a checkout nobody updates. The drain refuses a manifest it cannot expand,
but a newer manifest that an older script happens to read is run by the older script. Pull the
checkout when a change to `bench-job` or its modules merges, and before submitting a job that
depends on one.

**Run a build under the build lock (#1696).**

```sh
tools/bench-job build-lock -- cargo build --release --example m34_matrix
tools/bench-job quiet-needed    # rc 0: lists what a build would hold, do not start one; rc 1: none
```

`build-lock` waits for the shared build lock, runs the command and exits with its status. Any
number of builds hold the lock together. Every publication job takes it exclusive before it
starts and keeps it until it ends, however it is run: it waits for the builds already running,
and from the moment it asks no new build enters. Before the drain starts a publication job it
takes the lock itself, keeps it while the job waits on its start conditions, and passes it to
the runner; when the job ends it stands aside for two seconds so the builds that waited go
before the next job asks. An attended `run` or `resume` of a publication job takes the lock the
same way (#2492; before that, five builds started beside an attended job), and while it waits
`status` shows the job `waiting-for-lock`. A dev job takes no build lock. So a session can rely
on `build-lock` beside any publication job, drained or attended: a build waits for one job, not
for the queue, and a job waits for the builds in flight, not for every compiler that keeps
arriving (#1623; M39's one-worker session lost about 2.7 hours to those). A build started
without `build-lock` is not held by it; see `quiet-needed` below. The lock is two files in the
jobs root, `build.gate` and `build.lock`; killing a holder frees it.

`quiet-needed` lists every publication job that is running or waiting for the benchlock, and one
`build-lock` line once a publication job has asked for the lock. A job that is only queued is not
listed: with several submitters the queue is rarely empty, and listing it held builds for eight
hours on 2026-12-06. A build started without `build-lock` is still seen by the drain's load gate, which
holds the job until that compiler is gone; `quiet-needed` is the check for such a build. Any other
exit status is an error, not an answer. `scripts/preflight` asks `quiet-needed` before each of its
cargo steps and compiles nothing while it lists anything (`--wait` waits instead; #2442). A process
named `cargo`, `cargo-clippy`, `rustc`, `rustdoc`, `clippy-driver` or a C compiler or linker counts
as a compiler in an attempt's contamination record (`CTX_COMPILERS` in `tools/cpu-context.sh`).

**The hour model (#2729).** `hours` prints what a milestone has spent on the box, one row a
package, each named with its issues (`--json` for the same data):

```sh
tools/bench-job hours 0+A=2590,2624,2625 P=1970,2626 S=2627,2628
```

- **Attempts (h)** is the sum of `process_wall_ns` over every attempt of every job whose manifest
  names one of the issues: dev and publication, failed and contaminated attempts too. **This is
  the column a milestone budget counts**: a plan's hours and its ceiling are child wall.
- **Builds (h)** is the wall of those issues' builds under `build-lock`, without the wait for the
  lock. It is not in the budget. It is shown because the box is not free for a publication job
  while a build runs: the three links of a guard tree took about 45 minutes. Two builds side by
  side count both walls.

`build-lock` appends one record a build (`build-record-v1`: issue, command, directory, start,
wait, wall, exit status) to `builds.jsonl` in the jobs root. The issue is `build-lock --issue N`,
else the `zeebra-<issue>` directory `CARGO_TARGET_DIR` or the working directory lies in; a build
with neither is counted on a line of its own. A build run without `build-lock`, killed by a signal
it cannot catch together with its `build-lock`, or older than the first record is missing. Exit
status: 0 data, 1 nothing recorded for the issues, 2 a journal or a build record cannot be read,
which would otherwise undercount.

A drain started before the build lock existed never asks for it. `quiet-needed` can tell (a drain
that asks writes `build-lock` into `drain.lock`), and beside such a drain it lists the queued and
`mode-refused` unattended jobs as it did before, so nothing changes until the drain unit is
restarted.

**What submit refuses.** A binary whose SHA-256 differs from the manifest; a binary inside a git
checkout with uncommitted changes, or one at another commit; a build recipe that does not record
`git archive <commit>`; an argv template naming an unknown field. It copies each binary into the job
and re-hashes the copy before **every** attempt, and an attempt whose binary changed is refused with
a `binary-mismatch` stop record rather than run. A job never compiles.

**Comparands and per-solver inputs (#966).** An externally provisioned comparand (msolve's
tarball, a pinned grobx driver) records `build.comparand`, its provenance, in place of the
`git archive` recipe. An instance can carry one file per solver format in `inputs`, named in argv as
`{inputs[ms]}`, and an arm with its own `workers` list runs only at those counts, and one with an `instances` list only on those instances.
`research/m33-baseline/campaign.py manifest` writes both M33-0 baseline jobs this way.

**A repetition count per cell (#2728).** `run.repetitions` is the job's count. A row that needs
another one, a long row's single pair or a layout read's nine, goes in `run.cell_repetitions`, so
one job holds a check that used to take a job per count:

```json
"repetitions": 3,
"cell_repetitions": [{"instances": ["bilinear-8x8"], "repetitions": 1},
                     {"instances": ["katsura-13"], "workers": [8, 32], "repetitions": 9}]
```

An entry names `instances`, `workers` or both. It applies to every arm of the cells it covers:
the arms are what a ratio pairs, so an entry cannot name one. Repetition *r* of every row that has
one runs in the same pass, arms rotated as before, and a row past its count drops out of the later
passes. `status` counts against the whole plan, and the default `aggregate_wall_seconds` covers it.
`campaign_manifest.py arms` and `comparand-arms` write the key from `--repetitions N` and
`--cell-repetitions ROW[:WORKERS,...]=N`. A `bench-job` from before #2728 ignores the key and runs
every cell `run.repetitions` times: pull the drain's checkout before the first such job.

**Where jobs live.** `$ZEEBRA_BENCH_JOBS`, default `/buildcache/bench-jobs`. A root under `$HOME`
or this repository is refused (CLAUDE.md §1). `/buildcache` is root-owned, so the default needs a
one-time `sudo install -d -o "$USER" /buildcache/bench-jobs`.

```text
/buildcache/bench-jobs/
  queue                     "<iso-time> <job-id>" per submit, oldest first
  <job-id>/                 job id = first 12 hex of the canonical manifest's SHA-256
    manifest.json           canonical and immutable
    bin/<arm>/<binary>      the copies that run, mode 0555
    inputs/<instance>/...   copied instance files (`path`, and `inputs/<instance>/<key>/` per named input)
    journal/                StudyJournal: header.json (plan, limits), journal.jsonl, blobs/
    started                 pid and time of the first run; its absence means queued
    lane                    the CPU list a dev job was granted on its first run (#1338)
    run.lock                flock held by the live runner
    current.json            the attempt in flight, with its start time
    cancel                  a cancel request for the live runner
    unattended              `drain` may run this job
  <job-id>.log              the runner's output, when `drain` started it
  drain.lock                flock held by the live drain
```

**Attempts.** The plan is instances × workers × seeds in turn with the arms rotated one place per
repetition (`tools/bench_campaign.py` `plan`, the rotation M31-M32 used). Attempt *k* of plan index
*i* is `<job-id>:<i>:<k>`. Each runs as `taskset -c <first w CPUs of run.cpus> timeout --signal=INT`
under `rss-guard.sh` when `rss_bytes` is set, with a `cpu-context.sh` snapshot before and after.
The binary itself runs under GNU time (`/usr/bin/time -f %M`, or `$ZEEBRA_BENCH_TIME`), whose
`wait4` of the binary alone is `solver_peak_rss_bytes`, the peak the report and scoreboard use. The
runner's own `wait4` figure stays in `observed_peak_rss_bytes`. It is only a bound: the wrapper tree
is forked from the Python runner, and exec carries the forked image's high-water mark, so it never
reads below the runner's own RSS (about 31 MiB, #990). A journal without the solver figure, or a host
without GNU time, falls back to the tree's: the report marks it `≤` and the scoreboard labels its
basis an upper bound.

**Cycle counts (#999).** Where `perf` can count this user's processes (`perf_event_paranoid` 2 or
lower, and `perf stat -e cycles,task-clock -- true` gives a count), each attempt's exit metadata
carries `perf: {pid, rc, events, cycles, task_clock_ms, cycles_event, effective_khz}`, where
`effective_khz = cycles / task-clock ms`. perf is **not** wrapped around the child. Its startup,
about 21 ms here, would fall inside `process_wall_ns`, and it would stand between `timeout` and the
solver. Instead it runs as `perf stat -p <solver pid>`, a sibling of the measured tree on the
harness CPUs, and is stopped with SIGINT once the child is reaped. The solver pid is the first
descendant of the runner's child whose comm is not a wrapper's (`taskset`, `timeout`, GNU time).
The measured tree, the pid `rss-guard.sh` watches and what `timeout --signal=INT` reaches are the
same with counting as without it. Three costs follow:

- The solver's first ~25 ms are not counted. An attempt shorter than that gets `perf.pid: null`,
  and its clock falls back to the sampled median.
- At paranoid 2 the events are user-only (`cycles:u`), while task-clock also counts kernel time.
  A solver with a large system-time share therefore reads low, by the same amount on every
  repetition.
- perf's CPU time is harness time, counted as the child's own when no CPU is spare.

`$ZEEBRA_BENCH_PERF` names another perf, and set empty it turns counting off. On a host where perf
cannot count, `run` says so once on stderr and every clock is sampled.

The exit, raw stdout and stderr are journaled before the verdict (`ok`, `failed`, `timeout`,
`rss-limit` or `cancelled`), so nothing is parsed before it is durable.

**Resume.** An index with a recorded exit is never re-run: a SIGKILLed runner loses only the attempt
in flight, whose exit never became durable, and its child dies with it (`PR_SET_PDEATHSIG`). A
failed try is retried immediately while `run.retries` lasts, and every try is kept. A cancelled try
is re-run on `resume --force-uncancel`, which journals a `resume` record after the `stop` rather
than rewriting it. A job stopped `mode-refused` (status `refused`, *Modes* below) continues on a plain
`resume`: the refusal was the machine's state, and the start conditions are checked again before
the next attempt. Its `resume` record names that attempt, and the remaining attempts land in the
same journal. Any other stop (`binary-mismatch`, `input-mismatch`) is a verdict on the job and is
not lifted. `report` lists each lifted stop under *Provenance* (`provenance.resumed` in `--json`)
with the stop and resume times. It does not mark the attempts taken afterwards: each attempt's own
`mode_wait` and contamination record already say what the machine was doing when it ran.

**Modes.** `mode` is `dev` or `publication` and is recorded in the manifest and journal header.
A dev job runs under the CCD-scoped lock, on whichever lane of `run.cpus` is free (*Lanes* above):
`run.cpus` is then a shape, and the job's `lane` file is where it ran. The lane is chosen once. A
`resume` asks for that lane and waits for it, so paired repetitions never straddle two placements,
and `report` prints the lane as `cpus`. A publication job is never moved: it takes the exclusive, machine-wide
lock (`bench-reserve run` with `ZEEBRA_BENCH_RESERVE_EXCLUSIVE=1`). Before every attempt, not
only the first, it checks `bench_contamination.publication_refusals` and re-checks every 60 s
while they stand. A compiler that starts mid-job therefore holds the next attempt until it exits,
where it would otherwise contaminate it (#1090).

The load condition is load *outside the job* (#2063). `load1` is a one-minute average, so after a
multi-worker attempt it still holds the job's own workers; job `8c96db1c8280` stopped
`mode-refused` at attempt 21 of 36 on an otherwise idle machine. The rule, with `own` the widest
worker count the run has finished (0 before its first attempt, and again after a `resume`):

| `load1` | Reading |
|---|---|
| under 4 | may start |
| 4 + `own` or more | refused on `load1`: the job's workers cannot account for it |
| between | the job's own attempts may explain it, so the machine is measured: `/proc/stat` busy time over 5 s on every CPU, with the job running nothing. 4 busy CPUs or more refuses (`N busy CPUs outside the job`); a window that cannot be read refuses too |

Before the first attempt the middle row is empty, and the check is the plain `load1` one that
`bench_contamination.py check` and the drain use. A one-worker job has a band one wide, `[4, 5)`.
A probe is recorded in the attempt's `mode_wait.load_probe` as `{load1, own_load, busy, seconds}`
and its 5 s are not taken off the wait budget. A build beside the job is still caught twice over:
by its compiler processes, and by the CPUs it keeps busy during the window. What the window
cannot see is load that stopped before it opened, which `load1` would have remembered for a
minute; the per-attempt contamination record is the backstop for anything that returns.

`run.mode_wait_seconds` (default 0) is one budget
of waiting for the whole run, shared by every attempt's wait (a `resume` starts a fresh one). Only
seconds spent held count against it: the time attempts take to run does not (#1623; before that it
was a deadline from the start of the run, so a job an hour in was refused by its first busy
minute). A wait that would outrun what remains of it journals a `mode-refused` stop, naming the
attempt, its `waited_seconds`, the `budget_seconds` that were left and the refusals, and
exits 3; `resume` continues the job once the machine is quiet. Each attempt's exit metadata records its wait as `mode_wait: {waited_seconds, refusals}`.
A cancel ends a wait at the next poll. Contamination flagging (below) stays as the backstop for
whatever starts during an attempt.

Every attempt's exit metadata carries `contamination`, which holds `{mode, metrics, clock_source,
verdict}`. The metrics come from the before/after `cpu-context` snapshots, with the child's `wait4`
CPU time as `own_cpu_s`. The attempt's clock is `perf.effective_khz` where cycles were counted
(`clock_source: "perf-cycles"`), and otherwise the median of the 25 ms `scaling_cur_freq` samples
(`"sampled"`). With neither, it is the snapshots' clocks (`"snapshot"`). Snapshots that cannot be
read give `verdict: null` plus an `error`, never a clean verdict. The `complete` stop carries the
session verdict: `{version, grouping, contaminated, total, void, median_khz, clock_sources, flagged}`.
That is where the clock
rule is applied, against the median of each arm within a cell (instance, worker count and arm;
`median_khz` is keyed `<instance>@<w>w/<arm>`). Solvers sample different clocks inside one cell:
grobx reads about 2.67 GHz beside Zeebra's 3.99 and groebner-rs's 4.54, while hardware cycle counts
put grobx at 4.09–4.16 GHz (#992). A cell-wide median therefore voided every mixed-solver M33
session on clock alone, with foreign load at 1.7% or less (#996). Version 2 groups per arm; a
verdict without `version` is version 1, grouped per cell (instance and worker count), and `report`
still reads it. The foreign and sibling rules are unchanged. The M33 sessions re-judged under
version 2 are in [`research/m33-clock-rule/`](../../research/m33-clock-rule/README.md).

Version 3 (#999) also splits each arm's group by clock source. A cycle-count attempt is judged
against the arm's other cycle-count attempts, keyed `<instance>@<w>w/<arm>/perf-cycles`. A sampled
straggler, too short for perf to attach, is judged against the arm's sampled attempts under the
version 2 key. The two readings differ by up to 2.9x on the same attempt (#992), so one median
across both would flag them all. `clock_sources` counts the attempts of each source. A journal
written before #999 has no source, so version 3 judges it exactly as version 2 does.

A `cpu-context` snapshot costs about 0.5 CPU-s, and part of that cost falls inside the window its
`/proc/stat` reads bound. So the runner moves its harness (snapshots and frequency sampler) onto
the CPUs of `run.cpus` that the attempt does not use. When none are free, as at 16 workers on
8-23, it counts the harness's CPU time as the child's own (`harness_cpu_seconds` in the
metadata). That can hide at most that much foreign time.

Worked example: the M32 `walls` cell `wide64/katsura-9` on the dispatch entry point at one worker
(`research/m32-baseline/campaign.py`, arm `en:1`), from a `git archive` build:

```sh
C=31e334bda226d896686c64495867729119e52b0f
S=/buildcache/cargo-target/zeebra-967/src-${C:0:8}; mkdir -p "$S"
git archive -o "$S.tar" "$C"; tar -xf "$S.tar" -C "$S"
(cd "$S" && CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-967/target RUSTC_WRAPPER="" \
  cargo build --release --features research-sigf4 --example sig_f4_study -j24)
B=/buildcache/cargo-target/zeebra-967/target/release/examples/sig_f4_study
cat > /buildcache/cargo-target/zeebra-967/katsura-9.json <<JSON
{"schema": "bench-job-manifest-v1", "mode": "dev",
 "context": {"issue": 967, "agent": "$(scripts/agent/zb-claim.sh id)"},
 "arms": [{"name": "en", "commit": "$C", "binary": "$B", "sha256": "$(sha256sum "$B" | cut -c1-64)",
           "build": {"profile": "release", "flags": ".cargo/config.toml (x86-64-v3)",
                     "recipe": "git archive $C | tar -x; cargo build --release --features research-sigf4 --example sig_f4_study"},
           "argv": ["--field", "{field}", "--name", "{name}", "--engine", "entry",
                    "--workers", "{workers}", "--wall-s", "180"]}],
 "instances": [{"name": "wide64/katsura-9", "params": {"field": "wide64", "name": "katsura-9"}}],
 "run": {"workers": [1], "cpus": "8-23", "repetitions": 9, "interleave": "rotate", "seeds": [0],
         "retries": 0, "limits": {"wall_seconds": 210, "kill_after_seconds": 60,
                                  "rss_bytes": 8589934592, "live_bytes": null}}}
JSON
tools/bench-job submit /buildcache/cargo-target/zeebra-967/katsura-9.json
```

A publication job differs only in `"mode": "publication"`: the same `--release` build, recipe and
`"profile": "release"`. A `release-fat` job names that profile in all three and takes its binary
from `target/release-fat/examples/`.

**The harness bounds its own wall (#1870).** `--wall-s` is the engine's budget. Forced conventional
F4 on dense MQ-20 at 2³¹ − 1 under `--wall-s 20` once returned at 174 s, one long batch past it;
both engines now read the wall inside a batch (#2600, #2603) and that run returns within 0.1 s of it
([`2603-f4-wall-inside-batches.md`](../research/2603-f4-wall-inside-batches.md)), but matrix
construction and the stretches between final interreduction's stop points still run to their end.
`m34_matrix` therefore still stops itself `--wall-grace-s` seconds past the wall (default 10): it prints `status` "stopped" with a
`TimeBudgetExceeded` error and `stopped_by` "harness", and exits 0, which `bench-job` classifies
as a time stop like the engine's own. Such a reply carries no statistics. Set the job's
`wall_seconds` above `--wall-s` plus the grace, so the typed stop arrives before the kill.

`tools/test/bench-job-test.sh` covers submit refusals (the publication build rule among them), plan determinism, SIGKILL and resume,
cancel, timeouts, retries, binary tampering and the start check with synthetic children and a fake
reservation; `tools/test/pinned-store-test.py` covers the store.

### Pinned artifacts: the store and the start check (#2272)

A binary, a comparand's driver or an input that a later job must run again does not stay in a
cargo target directory. Two host timers delete under `/buildcache/cargo-target` by age:

| Timer | Rule | Honours `.sweep-keep` | Logs what it removes |
|---|---|---|---|
| `buildcache-sweep.timer` (user, 04:30), `~/bin/buildcache-sweep.sh` | a directory idle 2 days | yes | yes |
| `buildcache-cleanup.timer` (system, 00:00), `/usr/local/bin/buildcache-cleanup.sh` | a directory whose newest file is 3 days old, except `mfaulk-*` and `interactive-*` | **no** | no |

The second is what emptied M44's `.sweep-keep` directories on 2026-12-22: the marker holds a
directory past the first timer's two days, and so into the second timer's three. A marker is
therefore not a pin on this host.

**The store.** `tools/pinned_store.py` keeps a file under its SHA-256, at `$ZEEBRA_PINNED_STORE`
(default `/buildcache/bench-jobs/pinned`): on the build volume, outside every path those timers
and `cargo clean` touch. It refuses a root inside a `cargo-target` or `target` directory, `$HOME`
or the checkout. An object is `sha256/<digest>/<name>`, read-only in a read-only directory, so an
`rm -rf` by its owner fails on it; no command removes one.

```sh
tools/pinned_store.py put "$CARGO_TARGET_DIR/release/examples/comparand_arm" --note 'Z0 at <commit>, #NNNN'
tools/pinned_store.py get 58ac8f0976b1          # the object's path: a digest, or 8+ leading digits
tools/pinned_store.py get <sha256> --to ./comparand_arm
tools/pinned_store.py verify [<sha256> ...]     # re-hash every object, or the ones named
tools/pinned_store.py list [--json]
```

| Command | 0 | 1 | 2 |
|---|---|---|---|
| `get`, `list` | the path, or the listing | no such object, or none at all | the read failed: no store there, a malformed one, an ambiguous prefix, an object that no longer matches its digest |
| `verify` | every object checked matches | a `MISMATCH`, `MISSING` or `ABSENT` line, or nothing to check | it could not run |
| `put` | stored (or already there; a damaged object is replaced) | | refused |

A store that is not there is status 2, not 1: that is what a deleted store looks like.

**In a manifest.** Name the store's path (`get` prints it) as `arms[].binary` and as an input's
`path`, so the manifest outlives the build directory. If a named path is gone at `submit`, the
file is taken from the store by its `sha256` and a note says so. A file an arm runs beside its
binary goes under `arms[].pinned` and into argv as `{pinned[<key>]}`:

```json
{"name": "grobx-gb-selected", "binary": "/buildcache/bench-jobs/pinned/sha256/58ac…/comparand_arm",
 "sha256": "58ac…", "pinned": {"grobx": {"path": "/buildcache/bench-jobs/pinned/sha256/9d23…/grobx-driver",
                                           "sha256": "9d23…"}},
 "argv": ["--catalog", "{inputs[record]}", "--binary", "{pinned[grobx]}"]}
```

`submit` copies a pinned file into the job (`bin/<arm>/pinned/<key>/`) and re-hashes it, as it
does the binary. `campaign_manifest.py comparand-arms` writes this for the comparand's binary.
`submit` refuses an argv word that names a file under the swept cache
(`$ZEEBRA_SWEPT_ROOT`, default `/buildcache/cargo-target`): the job would not hold a copy of it.
A dynamically linked comparand (msolve) is copied alone; its libraries stay in the provisioned
prefix, which no timer touches.

**The start check.** Before the first attempt of every `run` and `resume`, the runner re-hashes
every binary, pinned file and input copy the manifest names, and each attempt re-hashes its own.
The first one that is gone or changed stops the job, exit status 3, with a typed journal stop:

| `stop.reason` | The job's copy of |
|---|---|
| `binary-missing`, `binary-mismatch` | an arm's binary (`stop.arm`) |
| `pinned-missing`, `pinned-mismatch` | an arm's pinned file (`stop.arm`, `stop.pinned`) |
| `input-missing`, `input-mismatch` | an instance's input (`stop.instance`, `stop.input`) |

The stop carries `path`, `expected` and `actual`, and `boundary: before-first-attempt` when no
attempt of that run had started. None of them resumes: a job is its manifest's bytes, so restore
the file under the same hash from the store and submit the remaining cells as a new job.

### Matching a rebuild to a measured binary by hash (#1021)

A rebuild of a measured arm can be identified by its SHA-256 only if two `git archive` builds of
one commit are byte-identical when built in different directories. Before #1021 they were not:
`sig_f4_study`, `m33_qualify` and the two cost-model examples read the frozen wide catalog from
`concat!(env!("CARGO_MANIFEST_DIR"), …)` at run time, so each binary held its own source
directory. `--remap-path-prefix` does not rewrite that string, because it is a value, not a source
location. The examples now compile the catalog in with `include_str!`, which also puts the
catalog the binary reads under the binary's hash.

To check a commit and artifact before relying on a hash match:

```sh
tools/check-archive-reproducible.sh --workdir /buildcache/cargo-target/zeebra-<issue>/repro \
  <commit> release/examples/sig_f4_study \
  -- --release --locked --features research-sigf4 --example sig_f4_study
```

It extracts the commit into two source and target directories of different names and depths,
builds both at once, and compares the artifacts. rc 0 means the hashes are equal. rc 1 means they
differ, and it lists every string in either binary that names its build directory. rc 2 means a
build failed. Panic locations of this crate are already relative (`src/…`), dependencies' locations
name `$CARGO_HOME`, which is the same for both builds, and the release profile has no debug
info, so a listed string is almost always a runtime path like the catalog's.

On macOS the check still reports rc 1 with no strings listed. Apple's linker writes a per-build
`LC_UUID`, and the ad-hoc code signature hashes the page that contains it. Those 48 bytes are the
only difference in `sig_f4_study` once the catalog is compiled in. Use the check's verdict on the measurement host
itself.

## Statistics and verdicts

New M33 campaigns read their ratios and verdicts through [`tools/bench_stats.py`](../../tools/bench_stats.py)
(standard library only) instead of copying an `interval()` into their `summarize.py`. Older
`summarize.py` files stay as published: they are evidence. Which gates a candidate faces, and
against which comparator, is in [`development.md`](development.md), *Gating a performance
candidate*.

```python
import bench_stats as bs                       # sys.path.insert(0, 'tools') first
ci = bs.paired_ratio(bs.paired_ratios(cand_by_rep, base_by_rep), seed=f'{row} cand base')
bs.regression_verdict(ci, 1.05)                # Verdict(outcome, extend, reason)
ci = bs.independent_ratio(zeebra_ms, msolve_ms, seed=f'{row} msolve {w}')
bs.win_verdict(ci, anomaly=bs.msolve_anomaly(msolve_by_workers, w))
```

- **Paired** (Zeebra ÷ Zeebra): median of per-repetition ratios. **Independent** (Zeebra ÷
  competitor): median ÷ median, each side resampled on its own. Both are 95% percentile bootstraps,
  20,000 draws. An `int` seed is used as given and a `str` seed is its CRC-32. The same seed always
  gives the same interval.
- **Precision rule** (`precise`): the half-width, relative to the median, is at most half the
  distance from the threshold to 1.0. `relative=False` is the ratio-unit variant used by
  `research/m32-gate-s`.
- **Verdicts.** `win`: median < 1 and upper < 1. `loss`: lower > 1. `regression` /
  `no-regression`: upper vs the bound. `inconclusive`: the interval spans 1 or is imprecise.
  `stopped`: n < 9. `anomaly`: a win at a worker count where msolve's median exceeds 1.10× its own
  best. `extend=True` asks for the single predeclared extension (n = 9 → 12 more, pooled to 21). Pass
  `extended=True` on the pooled read so the verdict is final. A row under 300 ms (`small=True`)
  never wins.
- **Contamination.** `partition_contaminated` splits attempts on their `contaminated` flag. Report
  both counts. `session_void` applies the more-than-20% rule.

`tools/test/bench-stats-test.py` reprints published cells from `research/m32-qualification/` and
`research/m31-final/` through the module. Its replays must match to the printed digit.

### The guard gate: layout variants and the floor (#2590)

A guard cell is decided by [`tools/guard_protocol.py`](../../tools/guard_protocol.py) under
[the protocol's section 7.6](../research/external-comparison-protocol.md#76-a-guard-cell-a-layout-move-is-not-an-engine-regression-2590),
which separates a move of the binary's layout from a regression of the engine. The rule and its
constants are fixed there; this is how a read runs it.

**Build each tree in three layouts.** One compile, three links, checked and pinned:

```sh
R=research/<issue>-<slug>; mkdir -p $R/jobs; G="python3 tools/guard_protocol.py"; ID=$(scripts/agent/zb-claim.sh id)
tools/bench-job quiet-needed     # exit 1: nothing needs the box quiet
$G build v0.12.0 --tree z0 --dir /buildcache/cargo-target/zeebra-<issue>/layout-z0 \
  --out $R/build-z0.json --expect-sha256 <the pinned Z0's SHA-256>
```

`build` extracts the commit into the empty `--dir`, builds `m34_matrix` with the study recipe
(`l0`), then relinks the example with `-C link-arg=-Wl,--shuffle-sections=.text*=N` for `l1` and
`l2`, each under `bench-job build-lock`. Each relink recompiles the example crate, not the
library: about 14 minutes at `-j24`, so a tree takes about 45. It stops on a variant whose function
symbols differ from `l0`'s in name or size, or sit in `l0`'s order. It puts the three binaries in
the pinned store and writes `{"tree", "commit", "sha256", "layouts": {"l0", "l1", "l2"}, "recipe"}`,
where `sha256` is `l0`'s. `--expect-sha256` records whether `l0` reproduces a binary pinned
earlier (`reproduces_expected`); a mismatch is recorded and is not an error. It exits 2 on any
refusal, and when `quiet-needed` lists a job.

**Write each job with `manifest`.** Rows, command line, limits and placement are M46's guard
job's (`research/2460-integration/jobs/guards-67392ef6aeac.json`); only the arms differ. An arm is
`<group>-<tree>[.l<N>]`, the group starts with `guard`, and an arm with no suffix is `l0`.

| Stage | Arms | Rows | Repetitions |
|---|---|---|--:|
| `floor` (one `--build`) | `guard-z0.l0`, `.l1`, `.l2` | the 24 at `--workers` | 3 |
| `screen` (two) | `guard-z0`, `guard-final` | the 24 at `--workers` | 3 |
| `layout` (two) | `guard<W>-<tree>.l<N>`, six a worker count | `--rows ROW:WORKERS,...` | 9 |

`--mode dev` puts a job of 16 workers or fewer on the `8-23` lane shape. The aggregate wall is 1.5
times M46's attempt walls on the same cells (`research/2460-integration/records-s1.jsonl.gz`) plus
one attempt cap. It exits 2 on an unreadable build file, a binary missing from the pinned store, or
a row outside the 24.

**Read in this order,** every job through `bench-job`:

```sh
T="python3 research/2460-integration/tables.py"    # `extract` cuts one record an attempt from a job's journal
$G manifest floor --build $R/build-z0.json --agent "$ID" --issue <issue> > $R/jobs/floor.json
FLOOR=$(tools/bench-job submit $R/jobs/floor.json) && tools/bench-job run "$FLOOR"   # submit prints the id
$T extract /buildcache/bench-jobs/$FLOOR --out $R/floor-records.jsonl.gz
$G floor $R/floor-records.jsonl.gz --tree z0 --out $R/floor.json
$G manifest screen --build $R/build-z0.json --build $R/build-final.json --agent "$ID" --issue <issue> > $R/jobs/screen.json
SCREEN=$(tools/bench-job submit $R/jobs/screen.json) && tools/bench-job run "$SCREEN"   # submit prints the id
$T extract /buildcache/bench-jobs/$SCREEN --out $R/records.jsonl.gz
$G due $R/records.jsonl.gz --num final --den z0                     # ROW:WORKERS,... ; rc 1: none
$G manifest layout --build $R/build-z0.json --build $R/build-final.json --rows "<due's line>" \
  --agent "$ID" --issue <issue> > $R/jobs/layout.json
LAYOUT=$(tools/bench-job submit $R/jobs/layout.json) && tools/bench-job run "$LAYOUT"   # submit prints the id
$T extract /buildcache/bench-jobs/$SCREEN /buildcache/bench-jobs/$LAYOUT --out $R/records.jsonl.gz
$G gate $R/records.jsonl.gz --num final --den z0 --floor $R/floor.json
```

- `floor` exits 0 and writes one floor a worker count, or 2 when a row lacks three repetitions
  holding all three layouts. The floor is measured once a baseline and committed with the study.
- `due` exits 0 with the cells owed a layout read, 1 when none is, 2 when it could not read.
- `gate` prints one line a cell and one a worker count. It exits 0 when every cell and set
  passes, 1 when one fails, and 2 while a cell is `due`, `short` (fewer than three clean pairs) or
  `read` (a layout read with no floor), or the floor file lacks a worker count a layout read
  needs. Several record files pool; a pair is always inside one job. A flagged or incomplete
  attempt is left out, and a cell that falls under nine full repetitions because of one stays
  `due` until its one re-read.
- Outcomes: `pass`, `layout-move` and `inside-floor` pass; `fail` and `digest` fail.

A cell can be declared straight into a layout read, as `katsura-13@babybear` at 8 workers against
`v0.11.0` is in M48. Build `v0.11.0` as tree `m46` (`--expect-sha256 13aef68b…`, the pinned M46
Z0), then:

```sh
$G manifest layout --build $R/build-m46.json --build $R/build-z0.json --rows babybear/katsura-13:8 \
  --agent "$ID" --issue <issue> > $R/jobs/k13.json
K13=$(tools/bench-job submit $R/jobs/k13.json) && tools/bench-job run "$K13"   # submit prints the id
$T extract /buildcache/bench-jobs/$K13 --out $R/k13-records.jsonl.gz
$G gate $R/k13-records.jsonl.gz --num z0 --den m46 --floor $R/floor.json
```

## Which commit a figure came from

A measurement published under `docs/` states the commit it was taken at. The field has always
existed — `Environment::commit` (`grobner::record`), filled from `git rev-parse` — and the
gap was the prose, which recorded the machine, the pinning, the build flags and the lock and never
the commit (#335). The cost was concrete: #318 found a figure on record 1.2x faster than the same
measurement taken later, and "re-measure at the old commit" could not be *set up* from what was
written down.

So every document under `docs/research/` and `docs/MILESTONE-*.md` that contains a timing or memory
figure in a table carries a declaration in its header:

```text
**Measured at:** `93bb1c2`                    the commit the figures were taken at
**Measured at:** publication bound `x`…`y`    retrospective: at or before the commits that published them
**Measured at:** not measured here — <why>    every figure is quoted from a cited source
**Measured at:** unrecorded — <why>           genuinely unrecoverable, and said so
```

```sh
tools/check-measurement-provenance.sh            # all of docs/; rc 1 = a document with no era
tools/check-measurement-provenance.sh docs/research/f4-resource-scaling.md
```

The checker runs in CI's `agent-scripts` job. It exists rather than a convention because the M27
reproducibility checklist already asked for the commit and the documents still did not carry one.

A figure already published without its commit can usually be dated from git, which is where the
existing `publication bound` declarations came from:

```sh
git log -S "37 634.3" --format='%h %ad' --date=short -- docs/research/resultant-elimination-findings.md | tail -1
```

That is an upper bound, not the measured tree, and it is labelled as one — never written into
`Environment::commit`, whose contract is the commit the run actually used. A commit is also not by
itself reproducibility: §6.5's figure does not reproduce at its own commit, because the session and
the ambient load moved it more than any code did, which is why `tools/benchlock.sh` records `load=`.
`docs/research/external-comparison-protocol.md` §10 is the authority on all of this.

## Benchmarks

Criterion benchmarks cover field arithmetic, sparse polynomial operations, dense and sparse linear
algebra, and Gröbner basis computation:

```sh
cargo bench                              # everything
cargo bench --bench grobner              # one suite
cargo bench --bench sparse_linear_algebra
cargo bench --bench f4_stages
cargo bench --bench f4_matrix_corpus     # elimination, one pinned real Macaulay matrix at a time
cargo bench --bench fglm                 # order conversion: stages, pipeline, strategies,
                                         # dependence, the shipped configuration, verification
cargo bench --bench polynomial_solving   # one solution against all of them, both routes
cargo bench --bench sparse_polynomial    # multivariate arithmetic, four arities
cargo bench --bench monomial_order       # MonomialOrder::cmp, three arms, two tie regimes
cargo bench --bench pow_strategy         # FiniteField::pow's body, five arms, six exponent widths
```

`monomial_order` is #317's gate rather than a coverage benchmark, and it has **three** arms where an
A/B would have two. It prices one change — storing a monomial's total degree instead of summing
`[u32; N]` on every graded comparison — and a two-arm first cut reported `lex` at 3.32x, on an order
that never reads the degree. So `production` is `MonomialOrder::cmp` on the real `Monomial<N>`,
`summed` is a bench-local transcription of it, and `stored` is that transcription with the degree in
a field; `summed` against `production` is the fidelity check, and the `lex` rows of `summed` against
`stored` are the control. See `docs/research/interreduction-cost.md` §3f.

`pow_strategy` is #181's gate, and the same shape for the same reason: `production` is
`FiniteField::pow` as shipped and the other four arms are bench-local transcriptions of the bodies
it could have — the recursive one it had, and three loops. It needs that many because the obvious
two-arm A/B gives the wrong answer. Making the default iterative is **1.9x** at the exponent widths
`PowerPermutation::invert` uses and a **9x to 40x regression** at `pow(1)` over a field whose
multiply is expensive, in the same change, because the loop seeds its accumulator with one and so
pays a multiplication the recursion does not. So `pow_limbs` walks the exponent downward below
`NARROW_EXPONENT_BITS` and upward above it, and `production` tracking whichever arm the threshold
selects is the fidelity check. `e8` and `e16` are in no call site and exist only to bracket the
threshold's crossover, which turns out to be field-dependent. Four arms also caught a candidate
that should have won on operation count and did not — `seeded` — which is the reason the arm
exists. See `docs/MILESTONE-LARGE-PRIME-FIELDS.md` §4.1.2.

The `small_exponent/.*/eval/` cells compare actual `Monomial::eval` with those same routes.
Production evaluation uses fixed addition chains through exponent five, retaining `pow` above
that range. The [evaluation study](../research/monomial-evaluation.md) records the before/after
gate and the rejected `#[inline]` hint; a local transcription's timing alone does not price a
production change.

`sparse_polynomial`'s `mul_dense` arm is separate from `mul` because they are different shapes, not
just different sizes. `mul` draws monomials independently, which is sparse in the total-degree sense
at every size; `mul_dense` builds the dense total-degree simplex, which is what the symbolic
resultant build actually produces and what selects the specialised bivariate multiplication route.
An arm of only the first kind cannot catch a wrong dispatch predicate.

`sparse_linear_algebra` has three groups, and the differences between them matter. `sparse_linalg`
times sparse row echelon beside dense *reduced* row echelon, which performs a back-substitution
pass the sparse side never does; it is indicative of nothing about storage and is kept only for
continuity. `matched_echelon` runs the identical algorithm under each `linalg::echelon` backend on
identical matrices, and times densification and sparsification in their own benchmark, so the
comparison measures representation rather than algorithm or conversion. `sparse_rref` times
`linalg::sparse::reduced_row_echelon`, whose back-substitution pass neither of the others covers,
on two shapes that answer different questions: a random square matrix, which at low density fills
in until it is near-dense and leaves the pass nothing to skip, and a banded matrix, which stays
sparse throughout and is where skipping is worth anything.

`f4_stages` times F4's stages separately — symbolic preprocessing, matrix construction,
elimination under each backend, representation conversion, and a whole batch — replaying the
batches a real computation produced rather than synthetic ones. `grobner` says whether something
got faster; `f4_stages` says whether a change removed cost or moved it from one stage to another.

`f4_matrix_corpus` is the per-matrix complement to it. `f4_stages` sums elimination over every batch
of four instances over one field under `F4Options::baseline()`, which is the right unit for "did the
stage get faster" and the wrong one for "which kernel is faster on which matrix": the shapes are
summed over, the field is fixed, and `baseline()` builds matrices the shipping default never builds.
This benchmark times **one named matrix at a time**, across six field types spanning five field
widths and three scaffolding regimes under both presets, with Criterion's throughput set from the matrix's nonzero count. Each
matrix is captured out of a live run through the `BatchObserver::matrix` hook — it is the object F4
handed to elimination, not a reconstruction — and is pinned by digest, so a benchmark here cannot
report a figure about a matrix that moved. See
[`docs/research/f4-matrix-corpus.md`](../research/f4-matrix-corpus.md).

Large matrices are explicit opt-in: `f4_matrix_corpus -- list-large` prints their pinned
metadata and budgets, `check-large` verifies their captures, and `check-all` verifies both sets. `BatchSelector::Prefix(k)`
runs through construction of batch `k`, then stops before its elimination; it does not compute a
complete basis. `CapturedMatrix::completed` distinguishes this from a full capture. Earlier
resource errors still fail the capture. To benchmark only the large set, use
`ZEEBRA_F4_LARGE_CORPUS=1 cargo bench --bench f4_matrix_corpus`. This skips the dense backend and
holds at most one setup clone per iteration; sparse/adaptive arms that exceed the entry allowance
are reported as refusals. Capture success does not promise that elimination fits the same budget. The ordinary `walk_corpus` and CI benchmark smoke exclude
these entries. Use the benchmark lock, a process memory guard and a timeout when capturing them.

Wall-clock time alone does not say *why* a Gröbner computation got faster. For the algorithmic
counters — pairs considered, pairs eliminated by Buchberger's first criterion, reductions, zero
reductions, basis size:

```sh
cargo run --release --example grobner_statistics   # Buchberger
cargo run --release --example f4_statistics        # F4, beside Buchberger
cargo run --release --example f4_profile           # F4, cost attributed per stage
cargo run --release --example f4_profile -- list   # the configurations available
cargo run --release --example f4_profile -- shipped  # the same, under F4Options::recommended() (#614)
cargo run --release --example f4_memory            # F4, memory attributed per structure
cargo run --release --example interreduce_working_set -- katsura-11 --arm unbounded
cargo run --release --example f4_degrees           # F4, work and useful work per degree
cargo run --release --example f4_schedule          # critical-pair order, and batch size, apart
cargo run --release --example f4_schedule -- list  # the instances available
cargo run --release --example hilbert_study         # the semiregular model against the measurement
cargo run --release --example hilbert_driven        # a predicted cap against a cap chosen without one
cargo run --release --example hilbert_driven -- list
cargo run --release --example m22_ablation          # every M22 strategy, one table per instance
cargo run --release --example m22_ablation -- list
cargo run --release --example f4_blocks            # F4, row arrangements of the Macaulay matrix
cargo run --release --example f4_matrix_corpus -- list     # the pinned matrix corpus
cargo run --release --example f4_matrix_corpus -- check    # capture it and verify every digest
cargo run --release --example f4_matrix_corpus -- pin      # re-derive the pinned table
cargo run --release --example f4_matrix_corpus -- predict  # does the corpus rank kernels as a run
cargo run --release --example f4_selection         # reducer selection and the reducer cache
cargo run --release --example elimination_density  # how dense an F4 matrix really is
cargo run --release --example block_density        # dense 64x64 tiles in the corpus, and in D - C A^-1 B
tools/benchlock.sh zb-803 taskset -c 8 target/release/examples/block_density split mq-random-10  # timed phase split
cargo run --release --example accumulator_span     # whether a vectorizable inner loop is available
cargo run --release --example accumulator_span -- list
cargo run --release --example boolean_density      # what a GF(2) entry costs, at two field widths
cargo run --release --example boolean_density -- 6 8
cargo run --release --example gf2_packed_elimination -- f4 5      # bit-packed GF(2) vs generic, F4 matrices
cargo run --release --example gf2_packed_elimination -- square 5  # Four Russians crossover
cargo run --release --example gf2_f4_dispatch -- batches 5        # packed vs generic F4 batches
cargo run --release --example gf2_f4_dispatch -- sweep 5          # same, MQ n=12..16 x density grid
cargo run --release --example gf2_f4_dispatch -- solve 7          # packed vs generic F4 solves
cargo run --release --example sat_algebra -- clauses             # ANF->CNF clause blow-up (#220)
cargo run --release --example sat_algebra -- replay 3            # GF(2) F4 matrices vs CryptoMiniSat Gauss
cargo run --release --example sat_algebra -- preprocess 3        # kissat with and without affine elimination
cargo run --release --example pair_criteria        # what each pair criterion discards, F4
cargo run --release --example pair_criteria -- buchberger
cargo run --release --example certification_criteria  # what they discard from a certification pass
cargo run --release --example certification_criteria -- list
cargo run --release --example f4_ablation          # every configuration, one table
cargo run --release --example f4_milestone         # both engines, at matched and default criteria
cargo run --release --example fglm_baseline        # which systems are zero-dimensional, and what
                                                   # a lex basis costs against a grevlex one
cargo run --release --example fglm_baseline -- cyclic-6   # one system per process
cargo run --release --example fglm_operators      # how sparse the multiplication operators are
cargo run --release --example fglm_conversion      # the FGLM pipeline against direct lex F4
cargo run --release --example fglm_profile         # where a conversion's time and memory go
cargo run --release --example fglm_profile -- katsura-7   # one system per process
cargo run --release --example fglm_border          # what deduplicating the border is worth
cargo run --release --example fglm_parallel -- per-batch   # is the border reduction worth
cargo run --release --example fglm_parallel -- sweep       # parallelizing? one table each
cargo run --release --example fglm_storage         # operator representations, stored and applied
cargo run --release --example wiedemann_conversion # certified scalar route versus classical
cargo run --release --example sparse_matvec_throughput -- --quick # matvec per field, width, threads
cargo run --release --example fglm_shape           # shape position, and what that route would save
cargo run --release --example fglm_ablation        # every strategy combination, one table
cargo run --release --example fglm_ablation -- list
cargo run --release --example solve_one            # systems in, verified solutions out, both routes
cargo run --release --example solve_baseline       # both routes with resources and outcome class
cargo run --release --example solve_auto           # four policies against an offline best-of-two
cargo run --release --example strategy_selection   # #273: every route per instance, time and memory winners
cargo run --release --example specialize_slices    # seeded slices of an underdetermined system
cargo run --release --example field_width          # what a 4-byte field element is worth, per
cargo run --release --example field_width -- axpy  # arm: the kernel, a dense echelon, F4
cargo run --release --example field_reduction      # #270: every reduction per field width, one
cargo run --release --example field_reduction -- 64  #   build, oracle-checked first (32, 64, 256)
cargo run --release --example univariate_scaling   # univariate cost and memory against degree
cargo run --release --example univariate_scaling -- list
cargo run --release --example ntt_access           # #591: is the NTT access-bound or
                                                   #   arithmetic-bound? Needs a quiet box
cargo run --release --example ntt_access -- goldilocks budget=30
cargo run --release --example ntt_access -- list
cargo run --release --example univariate_scaling -- points=250,500,1000,2000   # lagrange only, exact counts
cargo run --release --example karatsuba_crossover  # Karatsuba against schoolbook, per field width
cargo run --release --example karatsuba_crossover -- bn254
cargo run --release --example division_crossover   # Newton inversion against long division, per field width
cargo run --release --example division_crossover -- bn254
cargo run --release --example division_crossover -- all max_log=13
cargo run --release --example frobenius_power      # #1205: x^q mod f on two PowModRoutes (a=, b=)
cargo run --release --example frobenius_power -- all stage=roots min_log=12 max_log=14 reps=5
cargo run --release --example subproduct_crossover  # the subproduct tree against the quadratic forms
cargo run --release --example subproduct_crossover -- bn254
cargo run --release --example subproduct_crossover -- koalabear every=20..300  # #2583: every size, the routes the dispatch takes
cargo run --release --example transform_tree_ab -- all   # #606: transform-kernel subproduct tree vs its Karatsuba control
cargo run --release --example transform_tree_ab -- koalabear sizes=13123,16384 thresholds=256,1024 reps=5
cargo run --release --example transform_tree_ab -- goldilocks mode=dispatch sizes=129,384,4096  # #2595: dispatched routes vs the flat tree
cargo run --release --example transform_tree_ab -- bn254 mode=dispatch sizes=129,336,4096  # #2598: also bls12-381, pallas
cargo run --release --example multiplication_dispatch  # schoolbook vs Karatsuba vs transform, and the crossings
cargo run --release --example multiplication_dispatch -- koalabear max_log=17
cargo run --release --example multimodular_crossover -- max_log=17  # #1226: Karatsuba vs the CRT product, low-two-adicity fields
cargo run --release --example multivariate_mul     # multivariate multiply: time and live heap per route
cargo run --release --example multivariate_mul -- chunk         # block size sensitivity
cargo run --release --example multivariate_mul -- max_degree=90 # stop short of the six-round size
cargo run --release --example graeffe_root         # Graeffe root finding, stage by stage, against `roots`
cargo run --release --example graeffe_root -- deflate   # all roots by deflation, #351
cargo run --release --example graeffe_root -- list
cargo run --release --example graeffe_root -- goldilocks degrees=256,1024,4096   # where the method does not pay
cargo run --release --example batch_inversion      # batch inversion: routine, integration,
cargo run --release --example batch_inversion -- f4   # and the F4 headroom left alone
cargo run --release --example competitive          # render research/competitive/ from its history
cargo run --release --example competitive -- --write   # and update COMPETITIVE.md in place
cargo run --release --example competitive_sweep -- --list   # corpus x engines x tasks, exploratory
cargo run --release --example zeebra_driver -- REQUEST.json   # one fresh-process Zeebra solve from a
                                                   #   comparand request (#820); F4 capped at `workers`
. tools/external/env.sh                            # REQUIRED FIRST, or the sweep sees one engine
tools/benchlock.sh runner cargo run --release --example competitive_sweep -- \
    --row katsura-6 --task reduced-grobner-basis --measure --write   # one measured row
tools/benchlock.sh runner cargo run --release --example competitive_sweep -- \
    --characteristic 32003 --row katsura-6 --task reduced-grobner-basis --measure --write
                                                   # the same rung at the corpus's other identity;
                                                   #   only a PUBLISHED characteristic is accepted
tools/benchlock.sh runner cargo run --release --example competitive_sweep -- \
    --row mq-random-10 --task reduced-grobner-basis \
    --interreduction matrix --measure --write      # a row under a non-default F4 route; the route
                                                   #   lands in the row's library_version, because
                                                   #   the commit does not determine it (#507)
cargo run --release --example interreduction_routes            # both interreduction routes per
                                                   #   ladder rung, interleaved in one process,
                                                   #   with the matrix route's own verdict
cargo run --release --example interreduction_routes -- --orders --wall 60 katsura-6
                                                   # the same rung under grevlex, grlex and lex —
                                                   #   where the two routes disagree (#507 §3e.2)
cargo run --release --example interreduction_repeats           # the division route's repeat rate:
                                                   #   reduction steps whose work an earlier
                                                   #   element's reduction already did (#569).
                                                   #   Counts, not durations — load-independent
cargo run --release --example interreduction_repeats -- katsura-6 --order lex
                                                   # the same on the one path the division route
                                                   #   still ships on under the default
cargo run --release --example heap_division     # DivisionRoute::Heap against the merge route,
                                                   #   interleaved, on FGLM border reduction, lex
                                                   #   interreduction and mq-random-10 (#562 §3j)
tools/benchlock.sh agentD cargo bench              # anything measured, under the exclusive lock
cargo run --release --example determinant_sweep    # the Sylvester determinant cost law,
                                                   #   five matrix orders, fitted with residuals
cargo run --release --example determinant_sweep -- --cost-only   # what the sweep would cost
cargo run --release --example determinant_sweep -- --kernel euclidean   # the O(n^2) kernel
cargo run --release --example determinant_width    # the width sweep 1..32 and the kernel split,
                                                   #   every arm in one process (#412)
cargo run --release --example determinant_width -- --count-allocations   # calls per determinant
cargo run --release --example determinant_width -- --compare-kernels --order 162 --width 32
                                                   # dense and Euclidean, same samples and width
cargo run --release --example f4_profile -- mq     # the competitive MQ instance, per stage
cargo run --release --example f4_profile -- mq-instance   # that instance as canonical text
cargo run --release --example f4_profile -- divmask       # #331: the divisor-mask counters
cargo run --release --example f4_profile -- symbolic-split  # #585: what share of symbolic
                                                   #   preprocessing the divisor search is
cargo run --release --example f4_profile -- mq-rows      # #477: reduced row echelon per batch
cargo run --release --example f4_profile -- scatter       # #582: the row scatter, split four ways
cargo run --release --example f4_profile -- handles       # #621: handles against the hash read
cargo run --release --example column_sort_routes   # #583: the column sort, stable against unstable
timeout 900 cargo run --release --example buchberger_reach -- katsura-6 lex all
```

`solve_baseline` is M21-0's baseline: both routes on every corpus system, reporting what each
*cost* and which of the mathematically distinct outcomes it reached — a verified point, no
base-field point, an inconsistent ideal, a positive-dimensional ideal, or a crossed budget. It
takes about 30 seconds, nearly all of it katsura-7's direct-lex attempt failing. See
[`docs/research/resource-aware-solving-findings.md`](research/resource-aware-solving-findings.md)
§4 for the table and what it decided.

`f4_statistics` prints matrix dimensions, how many reductions each matrix absorbed, how much of
each matrix was reduction scaffolding, and how much elimination filled it in. It asserts that the
two engines agree wherever both can run. It pins itself to `F4Options::baseline()`, because its
columns are the ones `docs/MILESTONE-F4.md` §7.1 records and comparing against them needs that
configuration.

`f4_profile` prints where the time went: symbolic preprocessing, construction, elimination,
candidate extraction, and the final interreduction, with the remainder shown as `other` so an
unattributed cost cannot hide. It takes the name of a configuration — `baseline` by default,
`recommended` for what `F4Options::default()` is — so the effect of one optimization can be read
off against another's. The timing comes from
`F4Diagnostics::measure_stages`, which reads a clock four times per batch and is off by default. Three
modes take no configuration: `mq` is the digest-pinned `mq-random-10` stage split (#349),
`mq-instance` prints that instance's canonical text — field, order, variables and generators, the
bytes the identity digest is taken over — so an external engine's own counters can be taken on the
same ideal and compared against these columns, and `construction` splits the construction stage
four ways (#330): the distinct-monomial set, the column sort, the monomial-to-column map, and the
row scatter, then measures the current route against the one it replaced in one process on one
build. `docs/research/groebner-jl-gap.md` is what the `mq-instance` comparison produced;
`docs/research/msolve-implementation.md` §4.1 is what the `construction` split settled.

`scatter` goes one level further in (#582), because the `construction` split left the scatter at
89% of the stage and no counter had ever been inside it. Two of its four parts are clocked —
`scatter_rows`, the per-row loop, and `scatter_assemble`, `SparseMatrix::new` plus the
row-provenance copy. The other two, the multiplier shift and the per-term column lookup, are per
*term*, where `Instant::now()` costs more than the work it would time; they come from
`ScatterPrefix`, a **nested ablation** whose arms are prefixes of the real loop and whose adjacent
differences are one step's cost. The full arm is that loop verbatim, so the table prints it
beside the clocked `scatter_rows` as a control: if those two disagree, nothing beside them means
anything. Each arm carries a checksum that an emptied arm cannot produce
(`test_the_scatter_ablation_arms_do_the_scatters_work` pins each one to a quantity derived from the
built matrix), the arm order rotates per repetition, and each arm is min-reduced over its own runs.

Since #621 the loop those arms describe is **not** the shipping one, so the mode clocks
`MacaulayMatrix::build_hashed_scatter_for_benchmark` rather than `build_measured` and keeps
reporting what #582 reported. `handles` is the A/B between the two. Symbolic preprocessing interns
every shifted row monomial to deduplicate its own work queue, so it now assigns each a handle — an
index into a first-appearance arena — and `Preprocessed` carries the handle of every row term in one
flat vector. Construction inverts the column sort's permutation into an array keyed by handle, and
the scatter reads a column by indexed load: no monomial is formed and no hash is probed. Both arms
read the same `Preprocessed`, built once per batch outside the timing, and every pair of matrices is
asserted equal. The table's `entries/col` column is the ratio #621's kill criterion rested on,
because the per-entry lookup can be removed at most once per entry.

`column_sort_routes` is the smallest of these questions and the last of #583's: whether
construction's column sort should be stable. It replays a `recommended` trace, snapshots the column
vector each batch hands the sort — `preprocessed.monomials`, which is what construction itself
collects — and sorts the same snapshot both ways, interleaved with the arm order
rotated and each arm min-reduced. The arms assert **equal output** as well as timing it, because
stability can only matter where the comparator reports a tie and a figure for two different column
orders would mean nothing. `sort_unstable_by` wins on every instance tried, so it is what
`build_measured` now calls; `docs/research/msolve-implementation.md` §4.1 has the table and what it
decided about the rest of #583.

A third configuration-free mode answers a question rather than reporting a cost. `f4_profile --
divmask` is #331's counter-only experiment: `F4Diagnostics::measure_divmask` builds a 32-bit divisor
mask with thresholds calibrated from the input's own exponent range and replays every divisibility
test in symbolic preprocessing against it **after** the real answer is known, so nothing a mask
could get wrong can reach the basis — asserted element for element by
`test_the_probe_does_not_change_the_divisor_selected`. It reports the tests performed, how many
answered negative, and how many of those a mask would have settled without an exponent comparison,
which is 94%–97% on every instance tried. The run pays a second walk of the basis per divisor
lookup, so **its durations are not quotable**; the counters are exact and machine-independent,
which is the trade `count_interreduction` already makes. See
`docs/research/msolve-implementation.md` §4 H2 for the result and what it does and does not bound.
The same replay counts what a support mask would decide (#1937): `support_decided` for an exact
mask of one bit per variable and `support_folded_decided` for one folded onto 128 bits, which have
bits at every width where the calibrated mask has none above 32 variables. `m34_matrix --divmask`
prints all three, and `--no-reducer-support-mask` turns off the shipped folded mask
(`F4Reduction::reducer_support_mask`) for a paired read. `--no-sparse-pair-leads` turns off
`F4Pairs::sparse_leads` (#1939) for the same kind of read of the pair update, and
`--no-ordered-row-insert`, `--no-indexed-term-sort` and `--no-sparse-symbolic` turn off
`F4Reduction::ordered_row_insert` (#2177), `F4Reduction::indexed_term_sort` (#1941) and
`F4Reduction::sparse_symbolic` (#1939) for theirs; all four are on by default since #2244.
`--no-support-term-sort` turns off `F4Reduction::support_term_sort` (#2262), on by default since
#2277.

`f4_profile -- symbolic-split` is the other half of that question, and the half that settled it.
`divmask` counts the tests a mask would answer; `symbolic-split` prices them, by multiplying
`divisor_scan_steps` — exact, and free, because the shipped scan increments it once per
divisibility test — by a per-step cost taken from timing `MonicBasis::find_divisor_with` over a
real basis and dividing by the steps that same scan reports. It prints a **range**, because a
negative answer exits early and a positive one compares every variable, and it labels its own
output a projection rather than a measurement. The answer is a null result: the divisor search is
2.5%–4.7% of `symbolic` on three of four instances and 24%–30% on the fourth, which bounds even a
*free* mask at under 6% of one run and under 1% of the other three. §4 H2 has the table and why
#585's stage 2 was closed rather than built.

`f4_memory` is the same question for bytes rather than for time, and it exists because the answer
turned out not to be the matrix. It runs a tracking `#[global_allocator]` beside the solver's own
counters, measures each batch's symbolic preprocessing and matrix construction on the batches F4
really selected — including the batch that is **refused**, which no `F4Statistics` field describes —
and prints each named structure's share against the measured peak, on katsura-6, katsura-7 and
cyclic-6. After symbolic preprocessing succeeds, a construction refusal also prints the exact
row, column and entry demand, the entry allowance and its excess. These are construction counts;
they do not predict elimination fill-in or the process's peak RSS.

`interreduce_working_set` is that question for the *final interreduction*, which `f4_memory`'s
per-batch probe does not reach. It runs **one rung and one arm per process**, because peak resident
size is a per-process reading: `--arm unbounded` lifts the live-entry allowance so the matrix pass
runs to completion and reports its elimination's own high-water mark, `--arm default` is the shipped
allowance where that pass refuses and falls back, and `--arm division` is the comparand the memory
ratio is against. It is the instrument [#536](https://github.com/mfaulk/zeebra/issues/536) was
settled with; `docs/research/f4-resource-scaling.md` §12 has the table it produced.
`--echelon-batches` turns `reduce_batch_rows` off, the regime #536 was measured in. Each row prints
a `basis digest`, so arms run in separate processes can be checked for agreement;
`docs/research/interreduction-cost.md` §3k has the A/B of the tail-only arm, which left with its
option in M45 (#2277).

`interreduction_repeats` asks a third question about the same stage, and it is a **count** rather
than a measurement: how much of the division route's work is work an earlier basis element's
reduction already did. It replays the basis entering the stage — the last traced batch's basis plus
that batch's candidates — and reports, per reduction step, whether the
`(quotient monomial, reducer leading monomial)` pair recurred and whether the reducer's tail was
unchanged, which is the only case a cache could have served. Two input arms per rung, with
`reduce_batch_rows` the only difference, because the input decides the stage. Because the output is
operation counts and not durations it is **exact, deterministic and load-independent**, so it needs
no interleaving and no quiet machine — it runs under `tools/benchlock.sh` out of politeness rather
than for validity. It settled [#569](https://github.com/mfaulk/zeebra/issues/569), the last
unadjudicated candidate mechanism from #436: the repeat rate is **98.57%** and the verdict is still
not to build the cache, for the reasons in `docs/research/interreduction-cost.md` §3i.

`f4_degrees` is M22-0's baseline: one table per system giving, for each lcm degree, the pairs
selected and discarded, the split of matrix rows into reducer scaffolding and pair halves, **the
rank the pair rows added on top of the reducer block**, the pair rows that added nothing, the
largest matrix, the elements extracted, and how many of those came out below the degree that found
them. It covers katsura-5 for calibration, then katsura-6, cyclic-5, cyclic-6 and a planted
eight-variable system.

`m22_ablation` is M22-I's: the whole M22 strategy matrix on one table per instance, over the
corpus of §11.2 — katsura-5/6/7, cyclic-5/6, a planted system, a nonradical ideal, a
positive-dimensional one. Every row's basis is **asserted** equal to the baseline's and certified, since a differing
basis is a defect and a column reporting one would bury it. `total ms` is solve plus certification,
which is the only figure a default decision may use. Variable order is held fixed at the generated
layout throughout — M22-E measured it at 1.6x–1.7x, which would otherwise be attributed to whichever
F4 strategy varied alongside it. There is no mutant row, because M22-D added no mutant mode; `D = A`
is printed to make the gap explicit. See
[`docs/MILESTONE-DEGREE-AWARE-F4.md`](../MILESTONE-DEGREE-AWARE-F4.md).

`hilbert_study` is M22-B's measurement: the exact Hilbert function of each computed basis's
leading-term ideal against the semiregular prediction, degree by degree, with the first
disagreement and its sign reported. It covers textbook regular sequences, random homogeneous
quadratics, deliberate counterexamples, the Fukuoka type III top forms *and* the published
inhomogeneous instances, and reduced-round Poseidon. See
[`docs/research/hilbert-functions.md`](../research/hilbert-functions.md) for the tables.

`f4_schedule` is M22-A's measurement: every compiled critical-pair order on one table per
instance, with the computed basis asserted equal to the baseline's on every row. Ordering and batch
sizing get a table each, deliberately — a sort and a cap varied together cannot be attributed —
plus a cross product on one instance to check whether the two interact. `-- list` names the
instances and `-- <name>` runs one per process.

`f4_blocks` replays the batches a computation really built and eliminates each one four ways —
rows as preprocessing produced them, reducer rows first, reducer rows taken as established pivots,
and the same with the reducer block interreduced — reporting row operations, peak live nonzeros,
final nonzeros, and time on the identical matrices. Holding the matrix fixed is the point: a
change of row arrangement changes which candidates come out, hence every later batch, so the
whole-computation effect and the per-elimination effect are different measurements.

`elimination_density` reports the density a representation policy would have to read: the
distribution of row densities as built and at each row's own peak during its reduction, the density
of the densest 64x64 blocks, and the three backends' elimination times with representation
conversion in its own column. A global density of a fraction of a percent says nothing about
either. A last table divides each backend's time by the `row_operations` it reported, which is the
per-operation cost a change inside a row operation has to move, and states the pivot index's
storage at the instance's widest matrix. `-- list` names the instances; the largest are excluded by
default, because a dense representation of katsura-7 grevlex is 374 MB for a matrix holding 112k
entries.

`block_density` asks the GPU-tile question of the pinned matrix corpus rather than of a fixed
instance list (#225; `docs/research/gpu-f4.md`). For each entry it tiles two matrices into 64x64
cells: the matrix as built in the structured `[A B; C D]` arrangement, and the pair-row residual
`D' = D - C A^-1 B` on the columns no reducer leads — the block a Faugère–Lachartre split would hand
a dense kernel — before and after that residual's own echelon. It reports the fullest tile and the
share of nonzeros lying in tiles at least half full. Nothing is timed, so every figure is exact and
needs no benchmark lock; `-- large` walks the explicit large captures instead.

`block_density -- split <label substring>` (and `split-large`) is its one timed mode (#803;
`docs/research/residual-split.md`), so run it under the benchmark lock on a pinned core. Per entry
it interleaves six arms: the production batch (echelon, then the candidate-only backward pass), the
full-RREF route, the forward pass alone, the reference sweep producing `D'`, the echelon of `D'`,
and the Faugère–Lachartre order (sweep, then reduce `D'` only), and it asserts that the last arm's
candidate rows equal production's coefficient for coefficient. With `--features research-work` it
also prices the sweep at the forward pass's own ns per coefficient product; take times from a stock
build, since those hooks sit in the hot loop. An entry whose elimination crosses its own capture
budget is reported as refused and then timed unbounded.

`block_density -- residual-work <label substring>` (and `residual-work-large`; #86, needs
`--features research-work`) is untimed. It counts the shipped backend's coefficient products and
dense-row cell traffic on the echelon and back-substitution of `D'` alone, beside the sweep's exact
count and the dense model's, so it needs no benchmark lock.

`gpu_kernel_census` is #86's instrument (`docs/research/gpu-kernel-classification.md`). Its
`ceilings` mode times the shipped elimination step `acc[c] -= v * factor` per field, with the pivot
entries resident in L2, L3 and DRAM, against a contiguous L1 loop and one core's streaming read.
That separates arithmetic-, index- and bandwidth-bound fields. `f4 --system S --field F --workers W`
runs one public system (Katsura, Cyclic, seeded MQ) over GF(2^31-1), Goldilocks, BN254 Fr or
`Gf256Mq` with stage clocks. Add `--work` (with `--features research-work`) for the entry census
that gives logical bytes per product. `research/gpu-kernels/run.sh` drives both, timing under the
benchmark lock, and `research/gpu-kernels/analyze.py` prints the tables.

```bash
cargo run --release --example gpu_kernel_census -- ceilings --reps 5
cargo run --release --features research-work --example gpu_kernel_census -- \
  f4 --system katsura-9 --field bn254 --workers 1 --work
```

`accumulator_span` answers whether the shipped elimination backend has a loop a SIMD kernel could
go in. `Backend::Adaptive`'s inner operation walks the *pivot's* sparse entries and indexes a dense
buffer, which is a gather and a scatter; the only contiguous alternative updates the pivot's whole
span `[leading_column, trailing_column]`, and `span / support` is the extra cell updates that would
cost. The harness reports that multiplier weighted by row operations, the share of row operations
whose span is too short to fill a vector, the occupancy of the pivot within its span by decile, and
an accounting of all three of the accumulator's loops so the two that are *already* contiguous can
be sized. Everything is reported for **both reduction strategies**, which matters more than it
sounds: the two do not see the same matrices, and the multiplier is 4.04x under the baseline
against **9.81x** under the one `F4Options::default()` runs. It is a property of the matrices rather
than a timing, so it reproduces exactly and needs no exclusive lock — and it is self-checking: for
every matrix it also runs the real backend, split form included, and asserts its replay applied the
same pivots, by `row_operations` and `pivot_inversions`. The answer, measured, is **no** — see
[`docs/MILESTONE-SIMD-PARALLELISM.md`](../MILESTONE-SIMD-PARALLELISM.md) §10.

`boolean_density` answers what a `GF(2)` coefficient costs to store, which is #218's last open
question. A sparse entry is `(usize, F)` and the index's alignment pads it to **16 bytes at any
field width**, so over `GF(2)` it is 16 bytes carrying one bit — a factor of 128, and a
representation cost rather than an arithmetic one. The harness eliminates the *same* structural
system at two field widths — random quadratics with `x_i^2 - x_i` adjoined, which over `GF(2)` are
the field equations and are asserted to be — and reports entries, peak live entries, row operations
and per-backend times for each. The counts are exact and reproduce bit-for-bit; the measured
surprise is that `GF(2)` needs about **half** the entries and half the row operations of the wide
field on the same system, because `a + a = 0` makes cancellation far more frequent. So `GF(2)` is
already cheaper in memory — by entry count, not entry size. It also runs all three elimination
backends over characteristic-two matrices and asserts they agree, which
[`docs/research/boolean-solving.md`](../research/boolean-solving.md) §15 explains had never been
checked.

`gf2_packed_elimination` is #272's instrument: it collects every matrix F4 eliminates for
characteristic-two systems and times the generic sparse `reduced_row_echelon` over `Zp2` against
`linalg::gf2`'s bit-packed Gauss-Jordan and Four Russians kernels, asserting every packed RREF equal
to the generic one, and projects the end-to-end effect from F4's measured elimination stage.
`square` sweeps dense square matrices for the Four Russians crossover. Results and the decision are in
[`docs/research/characteristic-two-linear-algebra.md`](../research/characteristic-two-linear-algebra.md).

`gf2_f4_dispatch` is #777's instrument for the packed route wired into F4: `batches` replays
every batch of the #272 families under `Gf2Elimination::Generic` and `Packed` and prints each
batch's shape, density and both elimination-stage times (what `Auto`'s thresholds were read from);
`sweep` does the same over random MQ at n = 12..16, square and overdetermined, at five
quadratic-monomial densities on a held-out seed (#794); `solve` times whole solves under `Generic`, `Auto` and `Packed`. Candidates and bases are asserted
equal to the generic route's in every repetition. Results are in
[`docs/research/characteristic-two-linear-algebra.md`](../research/characteristic-two-linear-algebra.md) §7.

`sat_algebra` is #220's instrument for the SAT decision record. `clauses` counts the CNF an
ANF→CNF conversion emits (Tseitin ANDs, XORs cut at 3–6) for planted random MQ systems and for the
Macaulay rows a real `GF(2)` F4 run builds. `replay` eliminates every one of those matrices with
`Dense`, `Sparse`, `Adaptive` and the bit-packed kernel, exports each as XOR constraints, and has
CryptoMiniSat solve them; rank and solution-space dimension are asserted equal to CMS's before any
time is printed. `preprocess` times kissat on a planted system with an affine layer, alone and after
`transform::eliminate_affine`, and checks every model against the original equations. The solvers
are external oracles from `tools/external/provision-sat.sh`, found through `$ZEEBRA_EXT_PREFIX`;
without them the solver columns print `not run`. `ZEEBRA_SAT_SKIP_F4=1` drops the F4 columns from
`preprocess`. Results and the decision are in
[`docs/research/sat-and-algebra.md`](../research/sat-and-algebra.md).

`f4_selection` compares every reducer-selection policy and the cache against one common baseline,
on one line each: the closure size, the largest matrix, the peak live entries, the row operations,
the share of reducer multiples that had been needed before, and the stage times. The policies come
from `ReducerSelection::ALL`, so one added to the enum is measured without the program being
edited, and every row's basis is asserted equal to the first row's.
`f4_profile`'s configurations bundle several options together, so neither effect can be attributed
from it alone.

`f4_ablation` runs twelve configurations over the corpus and asserts every one returns the
baseline's basis, which is what establishes that the optimizations compose rather than conflict.
`f4_milestone` is the headline comparison: both engines on identical inputs in one process, with
the bases asserted equal wherever both can run. It reports **two** ratios, because the pair
criteria are shared machinery and the two functions' defaults do not match — see "Choosing a
strategy" below. `buchberger_reach` runs the classical engine on one hard instance per invocation
so an external timeout can bound it, which is how a dash in that table is shown to mean "does not
finish" rather than "was not tried".

`fglm_baseline` classifies each benchmark system as unit, zero-dimensional, or
positive-dimensional from the leading monomials of its grevlex basis, reports the dimension `D` of
`R/I` as a vector space, and times a lex basis against a grevlex one under both engines. It is the
baseline for the order-conversion work; **cyclic-4 is positive-dimensional**, so FGLM does not
apply to it, and that is measured rather than assumed.

`fglm_profile` attributes a conversion's cost. One table is the shape of the border — how many of
the `N * D` operator columns leave the standard monomials, and how many *distinct* monomials those
are, whose gap bounds what deduplicating them could remove. The other is the stage breakdown
(standard-monomial enumeration, border classification, scalar normal forms, a batch's symbolic
closure, coordinate assembly, the lex walk) beside what the representations hold. Scalar reduction
and batched reduction are the same stage under two strategies, so one column is zero whenever the
other is not and the reported share is of their sum. It profiles the shipped strategies, or M17's
with `-- baseline`. It sets `FglmOptions::measure_stages`, which is off by
default because the operator loop runs `N * D` times and a clock read inside it is not free. The
byte figures are estimates of this crate's own representations;
`zeebra::util::peak_resident_bytes` is the separate, process-wide measurement, and the two are not
interchangeable.

`fglm_border` prices the three `OperatorConstruction` strategies against each other on the same
prepared source basis, having first asserted that they build identical operators, and varies the
batch size — which is the trade that decides the recommended default rather than being left to a
guess. It also answers,
with its own measurement rather than by inference, whether the one-term polynomial built per border
reduction is worth avoiding: 0.07% to 0.38% of the reduction it precedes on the families where
reduction dominates, so no. `cargo bench --bench fglm -- fglm_operator_construction` is the same
comparison under Criterion.

`fglm_parallel` is why one border batch's target loop is **not** parallelized, measured rather than
argued, and it is the entry point for anyone who wants to re-open that. Its target loop is the one
loop in the project whose iterations are genuinely independent — the reducer pivots are fixed before
any border monomial is touched — and that is not enough. Four tables, selected by name because they
want different machine conditions: `per-batch` splits a batch's clock between the symbolic closure
and the target loop (two single-threaded tables, one pinned core); `floor` prices one
`std::thread::scope` dispatch on this machine; `carry` prices the `dirty_from` carry a split gives
up, sequentially, so it is separated from the dispatch cost; and `sweep` runs the reduction on up to
128 scoped threads with every row's remainders asserted bit-identical to the one-worker row's. At
the recommended batch of 64 a batch's target loop is 8 to 210 µs against 21 µs per worker, so one
worker is the fastest row on every system in the corpus. §6.8 of
[`docs/MILESTONE-FGLM-SCALABILITY.md`](../MILESTONE-FGLM-SCALABILITY.md) has the figures and the
decision; `BorderReduction::Grouped` is the decomposition without the threads, kept because the
carry's cost is a measurement.

That refutation is about splitting *one batch's* target loop. Sharing *whole batches* across
threads is a different decomposition: each worker builds a closure and reduces it, so there is no
carry to give up and one dispatch covers a batch's closure as well as its reduction. #826 ships it as
`BorderBatch::workers`. `fglm_operator_probe` is its A/B. It builds one source basis per system,
times `QuotientAlgebra` construction at each worker count given (fastest of `REPS`, default 7), and
asserts that every count's operators equal the first count's:

```bash
cargo run --release --features external-runners --example fglm_operator_probe -- 1 16
```

`wiedemann_conversion` alternates classical and adaptive conversion on identical prepared bases,
asserts exact basis equality, and prints the chosen route, projection attempts, fallback reason,
operator-construction time, dependence time and output digest. Its process peak spans all repeats;
use separate `--route classical` and `--route adaptive` processes for per-route memory.
`--msolve PATH` checks the eliminant through the existing bounded adapter. See the
[conversion guide](grobner-bases.md#certified-scalar-wiedemann) for input format and limits.

`sparse_matvec_throughput` times dependent Krylov steps of the real `wiedemann_conversion` operators
and of density-matched and cache-level synthetic matrices, per field (GF(2), GF(2^8), BabyBear,
Goldilocks, BN254), storage format, block width and thread count, with an L1 multiply-add rate and a
streaming-read bandwidth measured beside every repetition. Run the full sweep under
`tools/benchlock.sh` and `taskset -c 0-63`; `--quick` is a seconds-long smoke test. Results and the
#731 conclusion are in [`docs/research/sparse-matvec-throughput.md`](../research/sparse-matvec-throughput.md).

`block_krylov_study` splits a forced scalar Wiedemann conversion into operator construction,
sequence, reconstruction and certificate (`--mode stages`, one route per process for attributable
RSS). It also times serial, batched, threaded and block-shaped Krylov sequences at widths 2/4/8 on
the real operator (`--mode sequence`). Families: `cyclic`, `dense`, `powers` (non-shape) and
`nonradical`. Fields: `zp65537`, `babybear`, `goldilocks`. Campaign scripts, raw output and the
#731 reject/defer decision are in
[`docs/research/block-krylov-conversion.md`](../research/block-krylov-conversion.md).

`fglm_shape` is M18-4's dense research spike, measured. `grobner::fglm::shape` detects **shape
position** — whether a single variable's powers `1, t, ..., t^{D-1}` are a basis of `R/I` — and
where the last variable qualifies it produces the lex basis `p(t), x_0 - h_0(t), ...` from that
variable's Krylov sequence, with no monomial walk and without retaining the accepted quotient
vectors. The whole katsura family qualifies and nothing else in the corpus does; 76 of 120
zero-dimensional differential fixtures do, and the route is checked against Singular on every one.

Detection is **algebraic, not a count of solutions**: `<x - 1, (y - 1)^2>` has one point, dimension
two, and is in shape position, while `<x^2, y^2>` has one point, dimension four, and is not. The
output is verified before it is returned — every polynomial's class in `R/I` must be zero, which
with the leading monomials proves it is the reduced lex basis — so nothing probabilistic is
exposed. It is public and tested but not a `FglmOptions` strategy; `docs/MILESTONE-FGLM-SCALABILITY.md`
§8.5 is the **no-go** on a full sparse-FGLM milestone and the measurements behind it.
[`docs/research/wiedemann-krylov.md`](../research/wiedemann-krylov.md) is the decision record for
Wiedemann and Krylov methods in both places this crate eliminates — **won't-do** for F4's
echelonization, and a deferral for order conversion that M25's competitive baseline has since
reopened as staged work. Read it before proposing either.
[`docs/research/order-conversion.md`](../research/order-conversion.md) is the survey of what else
there is: eight alternatives to the classical conversion, each with a verdict and the measured figure
that settles it, and the reaffirmed-but-narrowed §8.5 no-go. Its §4 records shape position measured on a cipher-derived family — machine-independent,
because a minimal-polynomial degree is not a timing.

`grobner::shape_position_hypotheses` is the cheap syntactic half of the same question, from Campa and
Roy's Theorem 8 (eprint 2025/814): zero-dimensionality, a pure-power leader for every variable, and a
finite `deg_≺`-top-form quotient, each decided from the basis for the price of a Hilbert series
rather than a quotient algebra. It is **not** called a certificate of shape position, because those
hypotheses do not imply it — `test_the_published_hypotheses_are_not_sufficient` exhibits an ideal
that discharges every one of them and is not in shape position. The full reading, including the
hypothesis Theorem 8's proof invokes and its statement omits, is in `docs/research/anemoi.md`
§10.5, which moved out with the cryptanalysis research in #668 and is preserved at commit
`9532a9a2`. The missing condition is exactly
`shape_report`'s `minimal_polynomial_degree == dimension`, so the two together are what settles a
family and the module's docs say which half is a deduction and which a computation.

`fglm_storage` reports the operator representations three ways: bytes under each strategy, which are
exact; operator *application*, on a unit input and a dense one, because the sparse path skips a zero
input coordinate and the dense path does not; and the whole conversion, where the difference turns
out to be under 1%. `cargo bench --bench fglm -- fglm_operator_application` is the application half
under Criterion.

`fglm_ablation` runs every construction × storage combination on one source basis per system, with
the lex basis and the operators' nonzero count asserted equal to the baseline's on every row, and
reports time and memory side by side. **It is where the defaults came from.** The shipped
configuration is at least as fast as M17's on every system in the corpus — 14.0x on katsura-7, 1.17x
on planted-10 — and never stores more. Two changes cannot be ablated and the example says so: the
compact sparse column and the span's two triangular blocks are not strategies, so they are in every
row including the baseline. `cargo bench --bench fglm -- fglm_recommended` is the same comparison
under Criterion, and `fglm_profile` shows what that left behind: border reduction was 95% of
katsura-7's conversion and is 52%, while planted-10's lex walk is the majority of its own —
M18 did not touch it, and two follow-ups did: offsetting each echelon row's coordinates by its
pivot, and reducing into registers the span owns rather than allocating a residue per candidate.
Together, on one pinned and interleaved protocol, they take planted-10's lex walk from 23.2 ms to
11.1 ms — 2.09x — and the conversion's dense blocks from 20,484 kB to 16,392 kB, which is a fifth
of them and not a quarter.

Recorded baselines, before/after measurements, and the reasoning behind each optimization are in
[`docs/MILESTONE-ALGEBRA-FOUNDATION.md`](../MILESTONE-ALGEBRA-FOUNDATION.md),
[`docs/MILESTONE-F4.md`](../MILESTONE-F4.md),
[`docs/MILESTONE-F4-OPTIMIZATION.md`](../MILESTONE-F4-OPTIMIZATION.md),
[`docs/MILESTONE-FGLM-SOLVING.md`](../MILESTONE-FGLM-SOLVING.md),
[`docs/MILESTONE-FGLM-SCALABILITY.md`](../MILESTONE-FGLM-SCALABILITY.md),
[`docs/MILESTONE-SIMD-PARALLELISM.md`](../MILESTONE-SIMD-PARALLELISM.md),
[`docs/MILESTONE-LARGE-PRIME-FIELDS.md`](../MILESTONE-LARGE-PRIME-FIELDS.md),
[`docs/research/resource-aware-solving-findings.md`](research/resource-aware-solving-findings.md),
[`docs/MILESTONE-DEGREE-AWARE-F4.md`](../MILESTONE-DEGREE-AWARE-F4.md),
and
[`docs/MILESTONE-COMPETITIVE-ALGEBRA.md`](../MILESTONE-COMPETITIVE-ALGEBRA.md).
[`docs/MILESTONE-ALGORITHMIC-ELIMINATION.md`](../MILESTONE-ALGORITHMIC-ELIMINATION.md) is the
current plan rather than a record of measurements taken, and
[`docs/MILESTONE-COMPETITIVE-MQ-SOLVING.md`](../MILESTONE-COMPETITIVE-MQ-SOLVING.md) is the next
one. That plan opens by recording that the one before it is unfinished, because its own scope
depends on measurements M26 has not yet reported.

M25 calibrated Zeebra against external solvers on identical problems; where a published conversion wall was checked it **did not reproduce**: 46 s here against 6.13 h reported, and a within-run conversion/basis ratio of 1.71 against 2 367.

That milestone's §10.1 is worth reading on its own. It scores the plan's own predictions and finds
that every one about a stage already measured held, while three of four about quantities nobody had
measured were wrong by more than an order of magnitude — one by 838x.

### Sylvester kernel comparison

`determinant_width --compare-kernels` times dense and Euclidean kernels in alternating order,
asserts identical sample vectors on every draw, and prints each draw plus the ratio of the two
medians. `--width` is repeatable; `--samples` is rounded up to a multiple of each width so every
requested worker receives work. Both kernels use the same fixed-seed pair and consecutive sample
points. `--pair synthetic` (default) has degree one in the surviving variable; `--pair triangular`
includes quadratic specialization work. Neither is a registered cryptanalytic instance.

Build before taking the benchmark lock, then pin to 32 physical cores (verify the topology on
your machine). On the development workstation:

```sh
cargo build --release --example determinant_width
ZEEBRA_MACHINE=5995wx ZEEBRA_AFFINITY=0-31 \
  tools/benchlock.sh sylvester-297 timeout 600 taskset --cpu-list 0-31 \
  target/release/examples/determinant_width --compare-kernels \
  --order 1458 --width 32 --samples 128 --repeats 3
```

If you set `CARGO_TARGET_DIR`, replace `target/release` with that directory's `release` path.
Use `--order 162 --samples 32 --repeats 1` for a quick check. `--compare-kernels` cannot be combined
with `--kernel` or `--count-allocations`; order must be positive and even. Initial load above eight
refuses the run. Retain all draws and examine their spread and the benchmark-lock load log before
publishing; a short Euclidean batch can be dominated by thread creation. The ratio includes sample
specialization and thread creation but excludes coefficient extraction, interpolation, root finding
and verification. It is a kernel-stage comparison and cannot be quoted as a solver speedup.

### Monomial order width

Build before acquiring the benchmark lock. Choose a CPU in the current affinity mask and check
the machine load and runnable count while holding the lock.

```sh
env -u RUSTFLAGS RUSTC_WRAPPER="" CARGO_TARGET_DIR=target-width \
  cargo build --release --example monomial_order_width
tools/benchlock.sh monomial-order-width bash -c \
  'cat /proc/loadavg && taskset --cpu-list 2 target-width/release/examples/monomial_order_width'
```

The harness compares production with four-variant and three-variant versions of the same built-in
comparators. It times forced per-comparison dispatch and replays the unstable sort over recommended
F4 column snapshots. It checks the dispatch checksums and sorted columns across arms.
Run `cargo test --example monomial_order_width` for the fixed checksum and layout check that also
runs in CI. See the [measurement and scope](../research/monomial-order-width.md).

### Classification before direct lex

Build `cargo build --release --example classify_before_lex`. The runner accepts one of
`planted-8`, `katsura-5`, `katsura-6-minus-one`, or `cyclic-4-gf2`, followed by `direct` or
`classify`. Each invocation emits one JSON record with the environment, outcome, plan, batch
counts, elapsed time, and process peak RSS. Run one invocation per process under the benchmark
lock so the high-water mark belongs to that row. Both policies use the same 1000-row/1000-column
F4 limits, RNG seed 417, and other default budgets. See
[the measurement protocol](../research/classify-before-lex.md) for pinned commands and results.

### Retired instruments (#715, #1031, #1198)

Three studies' instruments left the tree in #1303; `6f22e1e7` is the last commit that carried
them, and each report names its own measured commit.

- **Multirow pivot reuse (#715):** `mq10_profile --multirow`, the `research-multirow` feature and
  `tools/external/multirow-study.py`. The [report](../research/multirow-reuse.md) rejects
  integration and defers an explicit SIMD kernel.
- **Reduced-multiple reuse census (#1031):** `reuse_census --census` and `grobner::reuse_census`
  under `research-reuse`. The [report](../research/reduced-multiple-reuse-census.md) marks #809's
  reopen conditions and retains the defer. `reuse_census` itself remains as the timed arm and
  #1075's `--adjacent` runner, built with `--features research-sigf4`.
- **Irreducible-column count for a dense tail store (#1198):** `reuse_census --tail-store` and
  `sigf4::tail_store`. The [report](../research/irreducible-tail-store.md) declines the
  M4GB-style store and files #1240.

The committed records still render their tables; `tools/ci-research.sh default` checks them:

```sh
python3 research/multirow-reuse/summarize.py
python3 research/1031-reuse-census/summarize.py research/1031-reuse-census/runs.jsonl.gz \
  | diff - research/1031-reuse-census/tables.md
python3 research/1198-irreducible-tail-store/summarize.py \
  | diff - research/1198-irreducible-tail-store/tables.md
```

### Input-feature extraction cost (#1009)

`feature_costs --catalog <catalog.json> --id <record>` times each `grobner::planning` feature
extractor on one `corpus-instance-v1` record. Beside it, the same process times the `entry`
(`f4_signature_reported`) and `f4` arms on the shipping defaults under `--wall-s`.
`research/1009-feature-costs/run.sh` runs every record of a catalog in fresh processes. The
[report](../research/input-features.md) §8–§10 has the cost table, the pilot panel's coverage and
the stop-condition verdicts. Checks:

```sh
cargo test --example feature_costs
python3 -m unittest discover -s research/1009-feature-costs -p 'test_*.py'
python3 research/1009-feature-costs/summarize.py --check
```

### M4GB reference on dense overdetermined MQ (#1030)

`tools/external/provision-m4gb.sh "<n…>" "<p…>"` builds the pinned M4GB (GPL-3.0-or-later) as one
binary per `(n, p)`, each with a `.build` sidecar. `m4gb_comparison`, built with `--features
external-runners`, runs one `corpus::dense_mq_shaped` row with one engine (`zeebra`, `zeebra-adaptive`, `m4gb` or
`grobx`) per process. Every M4GB and grobx basis is verified against Zeebra's. An `m4gb` row also
carries M4GB's iteration counters (`counters`: rounds, peak basis, pairs, store and dense width)
and its update, matrix and selection totals (`stages`), read from its `--loglevel 3` log. `tools/external/m4gb-cohort.py` alternates
engine order across repetitions, warms each binary's first exec, and refuses the held-out `m/n` = 1.8
and GF(65521). `--summarize FILE` prints the table. M4GB serves grevlex, odd primes up to 65,521,
and GF(16) and GF(256) at the moduli in
[`external-engines.md`](external-engines.md#gf16-and-gf256-in-the-singular-and-m4gb-adapters-1849).
The [report](../research/m4gb-m5gb-reference.md) has the development results, the
deciding run (§8) and the counters (§9). Checks:

```sh
cargo test --features external-runners --lib grobner::external::m4gb
cargo test --features external-runners --lib grobner::external::corpus::tests::test_dense_mq_digests_are_pinned
```

### The authors' M5GB on prime-field ideals (#1165)

`tools/external/provision-m5gb-paper.sh [upstream|hash-probe|hash-narrow|repair-interreduce]`
fetches the authors' Mathic-based M5GB (GPL-2.0-or-later headers) with its pinned Mathic and
Memtailor to `~/.cache/zeebra-external/m5gb-paper/`, applies the build-only clang patches (and the
variant's patch) from `$M5GB_PATCH_DIR`, and builds one binary with a `.build` sidecar. The patches
are GPL-derived, so they are kept outside the repository: the script checks them against
`tools/external/m5gb-paper/patches.sha256` and exits 3 if one is missing or differs. The note's §2
describes how to recreate them. `tools/external/m5gb-paper/cohort.py`
runs one M5GB process per row under its own wall and RSS watchdog, canonicalizes the signature basis
it writes, and verifies it against Zeebra (`examples/m5gb_paper_reference.rs`, `--features
external-runners`) and, for n ≤ 6, SymPy. It serves grevlex and lex over primes p < 2³² and crashes
on zero or redundant inputs unless repaired. The [note](../research/m5gb-paper-reference.md) has the
eligibility decision and the hash-key analysis. Check: `python3 tools/external/m5gb-paper/test_m5gb_paper.py`.

### Complete lex pipeline against grobx (#1039)

`lex_pipeline --family <name> | --input <grobx request JSON> --arm
adaptive|wiedemann|classical|shape|direct-lex|probe [--budget shipping|lifted]` computes one
complete lex basis per process: grevlex F4, then `fglm_to_lex_with_options` under the named
`ConversionStrategy`, or lex F4 directly. Every stage is attributed, and the `m33-basis-v1` digest
is taken after the timed region. `--budget lifted` raises `FglmOptions::recommended()`'s D ≤ 4096
tripwire, which otherwise refuses every row the Wiedemann route wins. `research/1039-wiedemann-lex/`
holds the campaign scripts and records. The [report](../research/wiedemann-pipeline-vs-grobx.md)
records the demonstration and its M34-C conditions. Checks:

```sh
cargo test --example lex_pipeline
python3 research/1039-wiedemann-lex/summarize.py | diff - research/1039-wiedemann-lex/tables.md
```

### Module census and the polynomial-matrix cost model (#1191)

`lex_pipeline --arm probe` also prints `grobner::fglm::module_census` of the grevlex staircase:
`module_rank` (the order `t` of the polynomial matrix that multiplication by the last variable
compresses to), `last_variable_leaders`, `stable`, `other_variables_standard` and
`max_column_degree`. The counts are deterministic. `research/1191-polymatrix-change-of-order/probe.py`
collects them per row, and `model.py` turns them and #1039's committed stage medians into
`tables.md`. The [report](../research/polymatrix-change-of-order.md) is a no-go on a Hermite-form
conversion. Checks:

```sh
cargo test --lib grobner::fglm::module_census
python3 research/1191-polymatrix-change-of-order/model.py | diff - research/1191-polymatrix-change-of-order/tables.md
```

### Persistent worker dispatch and border reduction

The [worker-pool study](../../research/worker-pool/README.md) compares scoped threads, a bounded
parked pool and a Rayon dev-only runtime. Build `worker_pool_study` with `--features research-work`;
this is a measurement entry point, not a parallel conversion strategy. Its reproduction commands
use a private `/buildcache` target, the benchmark lock, topology-aware CPU masks, five fresh-process
repetitions and bounded child processes. The [report](../research/worker-pool.md) retains the full
worker sweep and negative/default-batch controls. No old single-thread timing is a scaling baseline.

The focused correctness checks are:

```sh
cargo test --features research-work --example worker_pool_study
cargo test --features research-work --lib dispatch_tests
python3 tools/test/worker-pool-study-test.py
python3 research/worker-pool/summarize.py
```

The summarizer validates retained evidence without running measurements. It refuses incomplete
campaigns, missing/duplicate cells, identity mismatches and failed attempts.
