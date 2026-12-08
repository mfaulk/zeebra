# `main` against Z0 on Noon: an incremental build, not a merge (#1626)

**Verdict:** reference. The slowdown reproduced with incremental builds. See [the placement study](1630-noon9-placement.md) for the later inlining candidate.

**Measured at:** Z0 `6cf14a21` (tag `measured/1605-z0`); `main` at `cd9020dc`, `5b9e17ba`,
`9ec3a06b`, `b0f670b0`, `39a6747c` and `7765e4ae`; an inlining candidate `dc792392` (tag
`measured/1626-inline`, not merged). Every arm is `m34_matrix --engine adaptive` at one worker,
built `--release --locked` from a `git archive` of its commit, with `CARGO_INCREMENTAL=0` except
the two arms named incremental. `tools/bench-job` in development mode on CPUs 8–23 of the
reserved bench host (Threadripper PRO 5995WX), 2026-12-05. Scripts and records:
[`research/1626-main-vs-z0/`](../../research/1626-main-vs-z0/README.md).

**Result.** No merge slowed `main`. The `main` binary in #1626's read was built with
`CARGO_INCREMENTAL=1`, which the workstation's shells export, and Z0 with `0`. Built as Z0 was,
`main` is 0.99–1.01 of Z0 on all eight rows, at every merge since Z0. The incremental build of
the same commit is 5–18% slower on rows of 9 to 11 variables.

## 1. The binary

| Build of `39a6747c` | SHA-256 | Crate hash in its symbols |
|---|---|---|
| #1626's `main` arm (job `f13fbf073ecf`) | `e7a65f498c7c497d…` | `ghAMAmdHhSd` |
| Rebuilt here, `CARGO_INCREMENTAL=1`, empty target directory | `e7a65f498c7c497d…` | `ghAMAmdHhSd` |
| Rebuilt here, `CARGO_INCREMENTAL=0`, empty target directory | `637324c635312f84…` | `gyRQFP9z9qp` |
| Z0 (`6cf14a21`) | `7131c7610cecd313…` | `gyRQFP9z9qp` |

- The incremental rebuild is #1626's binary, byte for byte.
- Cargo's fingerprints agree: of the fields it records, the two builds differ in the profile
  hash alone, and the target directory #1626's `main` was built in holds 4.7 G of incremental
  state where Z0's holds none.
- `7765e4ae`, today's `main`, builds to the same `637324c6…` as `39a6747c`: nothing between them
  reaches this binary.
- The build stamp reads the same in all four (`profile=release; opt-level=3; lto=thin;
  codegen-units=16`). It does not record the setting, as `docs/guide/benchmarking.md` warns.

## 2. The chain

Job `4607a058bbd9`, nine arms, 10 repetitions, arm order rotated; 120 of 720 attempts flagged by
the clock rule and left out, session not void, digests equal. Each arm ÷ Z0, median and 95%
interval, above 1 slower:

| Row | Z0 (s) | `cd9020dc` (#1614) | `5b9e17ba` (#1616) | `9ec3a06b` (#1618) | `b0f670b0` (#1619) | `main` `7765e4ae` |
|---|--:|--:|--:|--:|--:|--:|
| BabyBear noon-10 | 6.320 | 1.002 (0.999–1.021) | 1.002 (0.998–1.005) | 1.005 (0.998–1.007) | 1.007 (0.998–1.015) | 1.004 (0.993–1.009) |
| BabyBear noon-9 | 0.879 | 1.008 (1.000–1.026) | 0.996 (0.991–1.015) | 0.996 (0.985–0.998) | 1.001 (0.973–1.009) | 0.996 (0.988–1.010) |
| BabyBear gen-chandrasekhar-h-12 | 3.118 | 1.003 (0.989–1.009) | 0.991 (0.979–1.004) | 0.994 (0.979–1.013) | 0.994 (0.985–1.000) | 1.004 (0.993–1.006) |
| BabyBear katsura-12 | 1.518 | 0.997 (0.987–1.023) | 1.005 (0.989–1.016) | 0.997 (0.982–1.031) | 0.991 (0.978–1.011) | 1.000 (0.992–1.016) |
| BabyBear eco-12 | 0.994 | 0.993 (0.985–0.995) | 0.996 (0.978–1.009) | 1.004 (0.982–1.029) | 0.987 (0.977–1.004) | 0.995 (0.989–1.014) |
| BabyBear mq-full-11-s0 | 0.911 | 1.004 (0.995–1.009) | 1.002 (0.993–1.017) | 0.999 (0.987–1.004) | 1.015 (1.001–1.025) | 1.008 (1.000–1.025) |
| 2⁶⁴ − 59 noon-9 | 0.920 | 0.989 (0.980–0.997) | 0.986 (0.983–0.995) | 0.987 (0.983–0.994) | 0.986 (0.982–0.995) | 0.994 (0.979–0.997) |
| 2⁶⁴ − 59 gen-chandrasekhar-h-11 | 0.798 | 0.995 (0.992–1.008) | 1.002 (0.990–1.004) | 1.001 (0.987–1.015) | 0.997 (0.992–1.011) | 0.996 (0.990–1.004) |

No arm has a row whose interval lies wholly above 1.01, so `main` passes the off-arm rule of
`docs/MILESTONE-BAND-ELIMINATION.md` §6 against Z0. `3593aba0` (#1562) builds to `cd9020dc`'s
binary, and `5e7e464b` (#1620) has `39a6747c`'s build inputs.

The same job, the incremental build and the inlining candidate of §4:

| Row | Variables | `39a6747c` incremental | candidate | candidate, incremental |
|---|--:|--:|--:|--:|
| BabyBear noon-10 | 10 | **1.184** (1.179–1.193) | 0.992 (0.978–1.017) | 0.993 (0.984–0.998) |
| BabyBear noon-9 | 9 | **1.093** (1.061–1.157) | 1.035 (1.009–1.039) | 0.995 (0.982–1.037) |
| BabyBear gen-chandrasekhar-h-12 | 12 | 1.029 (1.006–1.037) | 0.925 (0.907–0.928) | 0.939 (0.927–0.954) |
| BabyBear katsura-12 | 12 | 1.000 (0.990–1.015) | 0.980 (0.966–0.990) | 0.993 (0.980–1.019) |
| BabyBear eco-12 | 12 | 1.018 (0.998–1.031) | 0.949 (0.939–0.966) | 0.965 (0.947–0.974) |
| BabyBear mq-full-11-s0 | 11 | **1.050** (1.027–1.062) | 1.000 (0.994–1.006) | 1.011 (0.999–1.020) |
| 2⁶⁴ − 59 noon-9 | 9 | **1.082** (1.073–1.087) | 0.985 (0.979–0.999) | 0.986 (0.972–1.000) |
| 2⁶⁴ − 59 gen-chandrasekhar-h-11 | 11 | **1.078** (1.068–1.083) | 1.009 (0.994–1.025) | 0.999 (0.993–1.014) |

The incremental column reproduces #1626's table: 1.172 and 1.087 there on Noon-10 and Noon-9.

## 3. Where the time goes

`chain.py callsites` counts the signature engine's calls to three leaves that are not inlined.
The smallest variable count at which each is out of line:

| Binary | Monomial product | `checked_div` | `signature::mask` |
|---|--:|--:|--:|
| Z0, and `main` at every commit of §2 | 12 | 12 | 13 |
| `39a6747c`, incremental | 9 | 11 | 9 |
| Candidate | 18 | 15 | 18 |
| Candidate, incremental | 18 | 15 | 9 |

- None of the three is marked `#[inline]`. Each is generic in the variable count, so it is one
  shared instance a shape, and the optimizer decides whether a caller in another codegen unit
  gets a copy. An incremental build partitions the crate differently and that decision moves
  from 12 variables down to 9.
- The rows follow it. Product and mask both go out of line at 9, 10 and 11 variables: those rows
  lose 5–18%. At 12 the product was out of line already and the mask joins it: those rows lose
  0–3%.
- On Noon-10 the two binaries retire the same instructions within 0.2% (158.9 G against
  159.2 G) and the incremental one spends 5.5% more cycles over the whole process. Its profile
  has `Monomial<10>::mul` at 4.9% and `mask::<10>` at 1.6% as symbols of their own; Z0's has
  neither. One pinned run each, CPU 44.

## 4. An inlining candidate, not merged

`dc792392` marks the product, `checked_div`, the `impl_mul_variants!` forwarders,
`signature::mask` and `Signature::times` `#[inline]`. It removes the incremental build's loss
and is 2–7.5% faster than Z0 at 12 variables, where Z0 itself has the product out of line. It is
slower on BabyBear Noon-9. Job `ea70093d713f`, 25 repetitions, 1 of 225 attempts flagged:

| Row | Z0 (s) | `main` ÷ Z0 | candidate ÷ Z0 |
|---|--:|--:|--:|
| BabyBear noon-9 | 0.876 | 1.000 (0.996–1.004) | **1.024** (1.021–1.029) |
| BabyBear noon-10 | 6.293 | 1.004 (1.001–1.007) | 0.992 (0.984–0.995) |
| 2⁶⁴ − 59 noon-9 | 0.918 | 0.987 (0.982–0.995) | 0.987 (0.981–0.990) |

- BabyBear Noon-9 lies wholly above 1.01, so the candidate fails the off-arm rule.
- On that row it retires 1.9% fewer instructions than Z0 and spends 2.6% more cycles. In its
  binary `Engine::batch` is inlined into `run_as` and `reject_by_syzygy` is out of line, the
  reverse of Z0. That is code placement (#1488), from one pinned run each.
- It is not merged for a second reason: it would move `main` 2–7.5% off Z0 at 12 variables in
  the middle of M39, and the next package read against Z0 would be credited with it. #1630
  carries it to a milestone boundary.

## 5. What follows

- **#1626.** Nothing to fix in `main` and nothing to revert. Z0 stands.
- **#1607.** Its band binary (`12e892f8`, `f7e869068514…`) carries the incremental build's crate
  hash too. So §3 and §4 of [`m39-b-band.md`](m39-b-band.md) set an incremental band and
  switch-off arm against a non-incremental Z0: the off arm's 1.177 on Noon-10 and the 1–8% on
  every row at 2⁶⁴ − 59 are this. The band's ratios at 9 to 11 variables are understated by the
  same amount, and its deferral was read from them. It needs one re-read from a
  `CARGO_INCREMENTAL=0` build.
- **The other M39 arms.** The measured builds found for #1605, #1608 and #1609 were made with
  `CARGO_INCREMENTAL=0`: their target directories hold no incremental state.
- **The stamp.** `zeebra-build-profile` cannot tell the two builds apart and `bench-job` accepted
  both. Recording the setting is #1629: it changes the stamp that M39's publication jobs
  compare against Z0's, so it does not belong in the middle of the milestone.

## Limits

- Development mode, beside builds on the other CCDs. The ratios are paired inside one job; the
  seconds are not publication figures.
- The incremental build was read on these eight rows only. Its effect at other variable counts,
  on the F4 engine and above one worker was not measured.
- §3's cycle counts and §4's instruction counts are single pinned runs, not paired reads.
- `5b9e17ba` and `9ec3a06b` were built in a target directory another commit had used. Each
  rebuilt in full (437 s) and `cd9020dc`, built that way twice in two directories, came out
  identical and equal to #1609's binary of that commit. `b0f670b0` did not rebuild that way and
  was built again in an empty directory; see the README beside the records.
