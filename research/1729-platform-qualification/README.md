# Platform qualification for whole-box sessions (#1729, M41 package 0)

What the harness of M41 was shown to do on the bench host before package A (#1732) uses it. The
commands and the rule are in [`docs/guide/benchmarking.md`](../../docs/guide/benchmarking.md),
*Whole-box sessions* and *Enforcing a memory ceiling*. This directory holds no timing: nothing here
was measured for speed, and the solver rows are milliseconds long by choice.

**Measured at:** Zeebra `d69e7886` (tag `measured/1729-qualification`), the branch commit that
adds `m34_matrix --require-pinned`, before the branch was rebased onto #1741.
`m34_matrix` was built in the worktree at that commit with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build -j24 --release --features research-sigf4 --example m34_matrix`;
the tools are the same commit's plus the uncommitted guide text. Machine: the bench host
(Threadripper PRO 5995WX, 8 CCDs of 8 cores, 128 threads, 502 GB), 2026-12-07, with other
sessions building beside it (load average about 30).

## What ran

`qualify.py` writes `record.json`. It drives the real `tools/bench-job`, the real topology, the
real `/proc/meminfo` and the real `systemd --user`, with one substitution: `bench-reserve` is a
pass-through script that changes no cpuset, and announcements go to a file. No CPU was taken from
any other session.

```sh
research/1729-platform-qualification/qualify.py \
    --bin "$CARGO_TARGET_DIR/release/examples/m34_matrix" --commit d69e7886 \
    --scratch "$CARGO_TARGET_DIR/qual" > research/1729-platform-qualification/record.json
```

| Requirement | Result | Where in `record.json` |
|---|---|---|
| A 64-worker launch confined to two CCDs fails placement validation | Refused three ways, confined with `taskset -c 8-23,72-87`: `bench_placement.py check` exits 1; `m34_matrix --workers 64 --require-pinned` fails on "an affinity mask of 32 CPUs"; and a `bench-job` whose runner is confined stops `placement-refused` with no attempt run. Unconfined, the same check passes with mask `0-63` on CCDs 0-7 | `confined_launch` |
| The mask is recorded per arm | 32 workers: `0-31`, CCDs 0-3, siblings idle. 64: `0-63`, CCDs 0-7, siblings idle. 128 threads: `0-127`, paired. Each is the harness's `session.placement` and equals the `affinity` the solver itself reported | `whole_box_rehearsal.journal.attempts[]` |
| A whole-box job starts only inside a declared window | Refused with no window (exit 3, still queued, nothing reserved). Inside one it announced the start, asked for `reserve --whole-box`, ran under the exclusive lock, asked for `release --force`, and announced the end | `whole_box_rehearsal.outside_a_window`, `.reserve_calls`, `.announced` |
| The record carries the window and the ceiling | Each attempt's `session.window` and `session.memory`: a 4.25 GiB ceiling plus 8 GiB of headroom, against the memory available at that moment | `whole_box_rehearsal.journal.attempts[].session` |
| Each attempt runs in one cgroup whose cap covers the solver and every child | Every attempt of both jobs ran in its own scope in `zbattempt.slice` | `…attempts[].cgroup` |
| Two children that fit alone and exceed the cap together end in a typed outcome, with every descendant cleaned up | Cap 256 MiB. One child holding 160 MiB: `ok`, `within-cap`. Two such children, each leading its own session: `rss-limit`, `cgroup.outcome: memory-cap`, stopped by the watcher with the cgroup at 262 MiB, `descendants_left: 0`, and no attempt scope left in the user manager. No kernel OOM kill was logged | `memory_cap` |

## The cpuset fence of a real whole-box reservation (2026-12-08)

The record above left one step out: `systemd` applying the whole-box plan on this host. It ran
inside a declared 20-minute window (announced on #1738), with the tools at `8acc419b` and nothing
being measured. Record: `whole-box-fence.json`; the full audit is
`whole-box-fence-inventory.json.gz`. No timing was taken.

| Step | Result |
|---|---|
| `bench-reserve.sh reserve --whole-box` | rc 0; `status=reserved mode=whole-box ccds=all bench=0-127 rest=127 app.slice=127`, `status` rc 0 |
| The reserving shell while it was held | `Cpus_allowed_list: 127`; `app.slice`'s effective cpuset `127` |
| `bench-isolation-audit.sh inventory` | 75 groups (6,429 tasks) confined to CPU 127. 21 tasks in five groups kept `0-127` |
| `bench-reserve.sh release` | rc 0; `status=released ... app.slice=0-127`, `status` rc 1; the shell back on `0-127` |

- **The reservation was held for about two seconds**: reserve, audit, release.
- **The 21 tasks that were not confined** are outside the slices the reservation fences: the user
  manager itself (`init.scope`, 2 tasks), `uresourced.service` (5), a `catatonit` in `user.slice`
  (1), the GDM login session (`session-*.scope`, 12), and one task of a Flatpak scope whose other
  495 were confined. They are idle desktop plumbing. A whole-box read's contamination record is
  what shows whether one of them ran during an attempt; #1144 tracks fencing the remaining slices.

Package A's first whole-box job (#1732) runs the same path through `tools/bench-job run`.

## Limits of what this shows

- The rehearsed 64-worker and 128-thread attempts ran unreserved, beside other sessions' builds.
  They show the harness, not a placement that is quiet.
- `memory_peak_bytes` is null for the solver attempts: they ended before the watcher's first
  0.1 s poll. The capped two-child attempt shows the watcher path; the `MemoryMax` backstop (a
  kernel kill) was exercised only while the mechanism was being designed, not in this record.
- The first design capped with `MemoryMax` alone. Its two probe runs were kernel OOM kills inside
  the user manager's `app.slice`, which the desktop reported to the owner as the machine running
  out of memory (it had 452 GB available). The watcher and the dedicated slice are the response.
