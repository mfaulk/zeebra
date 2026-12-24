# The signature engine's research instruments behind no-op recorders (#1303)

**Verdict:** pending. No cost is detected at development precision; the pinned check on a quiet
box is open. Against `3b8d3f4f`, the change (`bd5442a4`) reads between 0.978 and 1.007 of the
baseline (median ratio) on eight row and worker cells. The one cell above 1.0, MQ-12 BabyBear at
one worker (1.007 in two sessions), is smaller than what a one-line layout-only change does to the
same cell (1.015 and 1.019).

**Measured at:** `bd5442a4` against `3b8d3f4f`, 2026-12-16, on the shared 64-core bench host
without a CCD reservation, load average 2 to 47 from other agents' builds. `--release`,
`CARGO_INCREMENTAL=0`, each arm built in an empty target directory. Evidence:
[`research/1303-sigf4-recorder/`](../../research/1303-sigf4-recorder/README.md).

These are development figures. The pinned confirmation belongs on a quiet bench host.

## 1. What changed

`src/grobner/sigf4/engine.rs` had 60 `cfg(feature = …)` lines for five features, plus 15
`cfg(any(test, feature = "research-sigf4"))` lines. Four of the features are now hooks in
`src/grobner/sigf4/recorder.rs`. Each hook is a trait whose defaults do nothing, implemented by
the zero-sized `Off`, and the feature's `cfg` is on the single type alias that picks the
instrument:

| Alias | Feature | Hooks |
|---|---|---|
| `Knobs` | `test` or `research-sigf4` | false-zero injection, reference pairs, interreduction live entries, held bytes |
| `Carry` | `research-sigf4` | the carry boundary and its conventional leg |
| `Adjacent` | `research-adjacent` | the serial symbolic stage's rows |
| `Census` | `research-run-test` | the run-test census and row sketch on the serial pass |
| `Density` | `research-work` | the field workspace's density trace |

The engine calls each hook unconditionally. In a default build the alias is `Off`, its methods are
empty, and each `ON` constant is `false`, so the optimizer removes the hook and the branch it
guards. The measured commit carried an `Option<Infallible>` past the loop; newer rustc reports that as
an unreachable call, so the merged form keeps the carry inside the route, whose `due` is `false`
under `Off`. The eliminate routine of the MQ-12 instantiation
(`Engine<12, BabyBear>::eliminate`) has 4,666 instructions against 4,698 before; `batch` and `claim`
are the same size.

| Count in `engine.rs` | Before | After |
|---|---|---|
| `cfg(feature` lines | 60 | 22 |
| `cfg(any(test, feature = "research-sigf4"))` lines | 15 | 0 |
| `feature = "research-…"` mentions | 85 | 23 |

What stays:

- **`research-team-idle`, 22 sites.** Its stage marks (`team_idle::stage`, `enter`) are gated the
  same way in `f4/`, `claim.rs`, `symbolic_team.rs` and `interreduce.rs`, and the `Stage` enum
  exists only under the feature. Converting it needs one change across the crate.
- **`density_tests`.** A unit test of the density trace, compiled only where the trace is.
- **`cfg(test)` sites.** Test-only statistics and traces (`pair_trace`, `batch_trace`,
  `adversary`), none of them a feature.

## 2. The A/B

`m33_qualify --engine adaptive`, which took the signature route on every row. Each round runs both
binaries, alternating which goes first, and takes the median of `--repeat K` calls in each process.
A ratio is B/A per round. Ten rounds per cell, six for MQ-12.

| Row | Workers | A (ms) | B (ms) | B/A median | B/A range |
|---|---|---|---|---|---|
| Katsura-11, 2³¹ − 1 | 1 | 206.4 | 203.0 | 0.979 | 0.951–1.008 |
| MQ-12 (`mq-full-12-s0`), BabyBear | 1 | 13,925 | 14,084 | 1.007 | 1.001–1.015 |
| Eco-12, 2³¹ − 1 | 1 | 715.5 | 705.1 | 0.988 | 0.964–0.995 |
| Noon-8, 2³¹ − 1 | 1 | 118.5 | 120.6 | 0.989 | 0.927–1.061 |
| Katsura-11, 2³¹ − 1 | 8 | 81.2 | 79.5 | 0.978 | 0.943–1.002 |
| MQ-12, BabyBear | 8 | 2,276 | 2,262 | 0.995 | 0.986–1.005 |
| Eco-12, 2³¹ − 1 | 8 | 364.6 | 361.7 | 0.993 | 0.977–1.003 |
| Noon-8, 2³¹ − 1 | 8 | 97.6 | 96.8 | 0.997 | 0.968–1.024 |

A second session of MQ-12 at one worker, on another CPU, read 1.007 (0.986–1.025, ten rounds).

## 3. The layout control

Arm C is A with one `std::hint::black_box(0u8)` at the top of `run_session`, which runs once per
call and changes nothing but code size and placement. Against A:

| Row | Workers | C/A median | C/A range | Load |
|---|---|---|---|---|
| Katsura-11 | 1 | 0.976 | 0.955–1.011 | 8–36 |
| MQ-12 | 1 | 1.019 | 0.719–1.173 | 8–36 |
| MQ-12 | 1 | 1.015 | 0.634–1.048 | 6–47 |

The control moves Katsura-11 as much as the change does (0.976 against 0.979), and moves MQ-12 at
one worker further than the change does. Both sessions of the control ran under heavy load, so
their ranges are wide; the medians are what this reading uses. On this host, then, a 2% shift in
either direction comes from where the code lands. Nothing in these figures is attributable to the
recorders.

## 4. What is left

- The pinned A/B on a quiet bench host, MQ-12 at one worker first.
- `research-team-idle`'s 22 sites in `engine.rs`, which need a no-op `team_idle` across the crate.
  Done in #2218: [`2218-team-idle-noop.md`](2218-team-idle-noop.md).
