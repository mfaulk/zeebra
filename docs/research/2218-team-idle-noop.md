# The team-idle stage marks as no-ops in every build (#2218)

**Verdict:** pending. No cost is detected at development precision; the pinned check on a quiet
bench host is open. Against `a43cc7f8`, the change (`33007422`) reads between 0.998 and 1.009 of
the baseline (median ratio) on ten row, engine and worker cells, and every cell's range of
per-round ratios contains 1.

**Measured at:** `33007422` (local tag `measured/2218-team-idle-noop`) against `a43cc7f8`,
2026-12-24, on a macOS laptop (Apple M4 Pro), unpinned, load average 3.8 to 5.8 from other
sessions. `--release`, `CARGO_INCREMENTAL=0`, rustc 1.95.0, each arm built in an empty target
directory. Evidence: [`research/2218-team-idle-noop/`](../../research/2218-team-idle-noop/README.md).

These are macOS laptop development figures. The pinned confirmation belongs on the bench host.

## 1. What changed

[#1303's recorder note](1303-sigf4-recorder.md) left `research-team-idle` (#1953) as the one
feature still gated at its call sites: 22 `cfg` lines in `sigf4/engine.rs` and 52 more in `f4/`,
the rest of `sigf4/` and `util/team.rs`, because the `Stage` enum existed only under the feature.

`grobner::team_idle` is now compiled in every build. `Stage`, `Wait` and the four functions the
call sites use (`stage`, `enter`, `wait`, `enlist`) always exist. Without the feature the guards
are zero-sized, the bodies are empty and `#[inline(always)]`, `enlist` returns its closure, and
the module is `pub(crate)`, so a default build's public API is the same as before. The
recording, its report (`start`, `finish`, `Report`, `StageIdle`, the `ALL` and `name` tables) and
its tests moved to `team_idle/recording.rs`, which is compiled only under the feature.

| `cfg` lines naming `research-team-idle` | Before | After |
|---|---|---|
| `sigf4/engine.rs` | 22 | 0 |
| `sigf4/claim.rs`, `claim/band.rs`, `symbolic_team.rs`, `interreduce.rs` | 27 | 0 |
| `f4/mod.rs`, `f4/reduction.rs`, `f4/symbolic_intern.rs` | 21 | 0 |
| `util/team.rs` | 4 | 0 |
| `grobner/team_idle.rs` and its `mod` declaration | 1 | 8 |

The eight that remain select the module's visibility, the recording submodule and its
re-exports, the no-op submodule, and one `allow(dead_code)` on `Stage::Other`, which only the
recording names. The no-op guards implement an empty `Drop`, so a site's `drop(stage)` is the
same statement in both builds.

One site does more than before in a default build: the final-row wait in `claim.rs` and
`claim/band.rs` is `finals[j].get().is_none().then(|| wait(Final))`, so its `OnceLock` read is now
written in every build. Its result is unused when the guard is zero-sized.

## 2. The code a default build carries

The release `m33_qualify` of the two arms is not byte-identical. Neither binary has a symbol or a
string from `team_idle`. B's `__text` is 647,080 bytes (1.2%) smaller, and the difference is
where the inliner put code, not the marks:

| | A (`a43cc7f8`) | B (`33007422`) |
|---|---|---|
| `__text`, bytes | 52,800,136 | 52,153,056 |
| `Engine::eliminate`, 72 instantiations | 1,321,876 | 1,323,640 |
| `Engine::claim`, 72 | 1,047,956 | 1,038,768 |
| `Claim::worker`, 98 | 359,364 | 349,772 |
| `Claim::band_worker`, 72 | 388,464 | 383,692 |
| `f4_cancellable_reported`, 72 | 1,700,128 | 1,713,312 |

The largest movements are in which functions are emitted on their own: `Claim::serial` (241,632
bytes) only in A and `<Claim as ConcurrentJob>::run` (258,304) only in B, the two prime fields'
`run_concurrent` (266,112 together) only in A, and 72 fewer copies of the stable sort's two
largest routines (233,056 bytes). Both arms
embed the same source paths (`--remap-path-prefix`), so path lengths are not the cause. The
instruction-level claim, that each mark compiles to nothing, is therefore not shown by a
byte comparison here; it rests on the bodies being empty and on the timings below.

## 3. The A/B

`m33_qualify`, the rows and method of the #1303 note: each round runs both binaries, alternating
which goes first, and takes the median of `--repeat K` calls in each process. A ratio is B/A per
round. Ten rounds per cell, six for MQ-12. `--engine adaptive` took the signature route on every
row. One conventional-F4 row is added (`--engine f4`), since the change also removes marks from
`f4/`. Both arms returned the same basis digest in every cell.

| Row | Engine | Workers | A (ms) | B (ms) | B/A median | B/A range |
|---|---|---|---|---|---|---|
| Katsura-11, 2³¹ − 1 | adaptive | 1 | 148.0 | 147.5 | 0.998 | 0.983–1.010 |
| MQ-12 (`mq-full-12-s0`), BabyBear | adaptive | 1 | 4,316 | 4,320 | 0.999 | 0.992–1.008 |
| Eco-12, 2³¹ − 1 | adaptive | 1 | 501.0 | 503.0 | 1.001 | 0.989–1.012 |
| Noon-8, 2³¹ − 1 | adaptive | 1 | 80.6 | 81.5 | 1.009 | 0.989–1.029 |
| Katsura-10, 2³¹ − 1 | f4 | 1 | 475.0 | 475.5 | 1.003 | 0.973–1.010 |
| Katsura-11, 2³¹ − 1 | adaptive | 8 | 57.1 | 57.3 | 1.004 | 0.984–1.015 |
| MQ-12, BabyBear | adaptive | 8 | 808.2 | 808.3 | 1.000 | 0.976–1.009 |
| Eco-12, 2³¹ − 1 | adaptive | 8 | 257.3 | 257.5 | 1.002 | 0.993–1.009 |
| Noon-8, 2³¹ − 1 | adaptive | 8 | 66.8 | 67.1 | 1.004 | 0.913–1.057 |
| Katsura-10, 2³¹ − 1 | f4 | 8 | 108.6 | 108.3 | 1.000 | 0.957–1.004 |

The largest median, Noon-8 at one worker (1.009), is an 81 ms call whose rounds span 0.989 to
1.029. No layout control was run in this session; the #1303 note measured one on the bench host
and found it moved the same rows by up to 2%.

## 4. What is left

- The pinned A/B on a quiet bench host, together with #1303's.
- The feature build was not timed. Its marks are the same code as before, moved to a submodule;
  `tools/ci-research.sh research-team-idle` passes at the measured commit.
