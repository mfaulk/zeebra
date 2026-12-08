# Release profiles: build time against runtime (#1171)

**Verdict:** adopted — thin LTO and 16 codegen units for the release profile

**Measured at:** `079cf302` (tag `measured/1171-profiles`), 2026-11-29. Every arm is that one tree;
the arms differ only in `CARGO_PROFILE_RELEASE_LTO`, `CARGO_PROFILE_RELEASE_CODEGEN_UNITS` and, where
a row says so, `CARGO_INCREMENTAL`. rustc 1.99.1 (LLVM 23.1.1), mold 2.40.4, `opt-level = 3`,
`-C target-cpu=x86-64-v3`, AMD Threadripper PRO 5995WX.
**Across profiles:** comparing profiles is the subject. Every build time is labelled with the
profile it was taken under. Every runtime figure is a ratio of one profile to P0 (`lto=fat`,
`codegen-units=1`), paired inside one repetition of one cell, so no figure here mixes two builds
without saying which.
**Mode:** development, on a shared workstation (§6). No absolute wall here is a publication figure.
**Tracker:** #1170. **Data and scripts:** [`research/1171-release-profile/`](../../research/1171-release-profile/README.md).

## Summary and recommendation

**Recommended: P1, `lto = "thin"` with `codegen-units = 16`.** Not applied here; #1173 owns the
change and the owner's sign-off on #1171 gates it. (Signed off 2026-11-29 and applied by #1173: P1
is `[profile.release]`, P0 is `[profile.release-fat]` and stays the publication build. #1350
re-runs §3's runtime table on a quiet machine.)

What it saves, against the current profile (P0: `lto = "fat"`, `codegen-units = 1`):

| step | P0 | P1 | saved |
|---|---:|---:|---:|
| cold `cargo build --release --lib` | 668 s | 76 s | 592 s (8.8x) |
| edit one line, rebuild one example | 760 s | 78–83 s | about 680 s (9x) |
| `cargo build --release --examples` | 5154 s | 671 s | 4483 s, 75 minutes (7.7x) |
| `cargo bench --no-run` | 366 s | 45 s | 321 s (8x) |

What it costs at runtime, as P1/P0 wall ratios (above 1 is slower), per workload class. "Typical"
is the median over the class's rows; the bracket is the range of row medians.

| workload class | typical | range over rows | rows losing more than 5% |
|---|---:|---:|---|
| F4, 12 M33 rows, 1 worker | +0.2% | −5% to +8% | 2 of 12: both `cyclic-7` rows, +7% and +8% |
| F4, 12 M33 rows, 16 workers | +2.0% | −5% to +15% | 2 of 12: the same two, +7% and +15% |
| F4, 4 M35 panel rows, 1 worker | −1.2% | −8% to +3% | none |
| F4, 4 M35 panel rows, 16 workers | +1.4% | 0% to +3% | none |
| field kernel loop over L1 arrays, 5 fields | −0.5% | −4% to +6% | 1 of 5 (BabyBear, +6%, interval spans 1) |
| field microbenchmarks, 81 rows | +0.1% | −11% to +28% | 24 of 81, almost all multi-limb primes |
| sparse matvec, 1 thread, 157 rows | −1.3% | −18% to +39% | 22 of 157, the BN254 rows |
| sparse matvec, 16 threads, 10 rows | +8% | −10% to +24% | 6 of 10; n is 3–7, intervals span 1, and P4 reads +6% here too |

In one sentence: P1 gives back about nine tenths of every build for no measurable loss on a
typical F4 row, up to 8% (1 worker) or 15% (16 workers) on `cyclic-7`, and **20–39% on arithmetic
over the multi-limb prime fields** (BN254, BLS12-381, the 68-bit primes), which F4's small-field
rows do not exercise. `#[inline]` does not recover either loss (§4).

The other candidates, briefly:

- **P2** (`lto = false`, 16 units) matches P1 on F4, also loses 37% on the GF(2^8) kernel that P1
  keeps, has a slower edit loop (119 s against 78 s) and a faster all-examples build (556 s against
  671 s). It is the one to take if the all-examples build matters more than the edit loop.
- **P3a, P3b** (64, 256 units) build no faster than P2 and run no better. Nothing to recommend.
- **P4** (`lto = "thin"`, one unit) loses nothing at runtime and saves nothing at build time. It
  is the evidence that the unit count, not the kind of LTO, is what both the build time and the
  multi-limb regression follow.
- **P5** (`lto = "off"`) loses 22–33% on every F4 class and up to 17x on one kernel. Rejected.
- **`incremental = true` on P1** takes the warm edit loop from 78 s to 28 s (§2.3). Its runtime
  was not measured (§7), so it is not part of the recommendation.

Both runtime sessions are **void under the contamination rule** (§3.1): more than 20% of attempts
were flagged, nearly all by the clock rule. The figures above are from the attempts left
unflagged; reading every attempt, or CPU cycles in place of wall, gives the same class medians to
within 1.5 points and the same losing rows (§3.3). Treat them as development-mode ratios that
agree three ways, not as publication figures.

## 1. Candidates

| id | `lto` | `codegen-units` | what it is |
|---|---|---:|---|
| P0 | `"fat"` | 1 | the current `[profile.release]`, the control |
| P1 | `"thin"` | 16 | ThinLTO across crates, parallel units |
| P2 | `false` | 16 | cargo's default: ThinLTO across this crate's units only |
| P3a, P3b | `false` | 64, 256 | more units |
| P4 | `"thin"` | 1 | separates the unit count from the kind of LTO |
| P5 | `"off"` | 16 | not in the issue's list: no LTO at all. Added after P3 showed the library's build time does not fall with more units (§2.2) |
| P1n | `"thin"` | 16 | P1 with `CARGO_INCREMENTAL=1`; built, never run (§7) |
| P1i, P2i | | | P1 and P2 over a tree with `#[inline]` on every function under `src/fields/` (§4) |

Nothing was added to `Cargo.toml`. The environment overrides are the route
`zeebra::util::build_profile()` reads, so each arm's binary carries its own stamp, for example
`profile=release; opt-level=3; lto=thin; codegen-units=16`.

## 2. Build time

Each build ran in a private target directory under `/buildcache`, with `RUSTC_WRAPPER=""`, `TMPDIR`
off tmpfs, and `-C link-arg=-fuse-ld=mold` restated because an extracted tree outside `~/projects`
does not inherit it. `CARGO_INCREMENTAL=0` unless the row says otherwise. Cells are
`median [min, max] n` in wall seconds. The 1-minute load and the cpuset width (96 throughout: CCDs
1–2 were reserved by other sessions) were read before every step; the load column is their range.

### 2.1 The library

| profile | lto | cgu | incr | cold `cargo build --release --lib` | `zeebra` unit: front end + codegen | rebuild after a one-line edit in `src/fields` | same, in `src/grobner/f4` | peak RSS GiB | load1 |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|
| P0 | fat | 1 | no | 668 [646, 693] 4 | 29 + 654 | 694 [671, 733] 3 | 693 [641, 789] 3 | 7.3 | 9–35 |
| P4 | thin | 1 | no | 700 [681, 746] 3 | 27 + 671 | 693 [656, 777] 3 | 684 [677, 693] 3 | 7.3 | 10–42 |
| P1 | thin | 16 | no | 76 [72, 77] 3 | 29 + 44 | 74 [70, 79] 3 | 70 [70, 74] 3 | 6.2 | 10–29 |
| P2 | false | 16 | no | 122 [116, 124] 3 | 31 + 89 | 113 [112, 120] 3 | 118 [115, 120] 3 | 6.2 | 12–24 |
| P3a | false | 64 | no | 119 [119, 119] 1 | 27 + 89 | 115 [115, 115] 1 | 117 [117, 117] 1 | 6.7 | 10–18 |
| P3b | false | 256 | no | 120 [117, 123] 3 | 26 + 90 | 119 [116, 120] 3 | 122 [119, 122] 3 | 7.0 | 17–41 |
| P5 | off | 16 | no | 90 [89, 91] 3 | 25 + 62 | 90 [89, 91] 3 | 90 [87, 90] 3 | 6.4 | 10–12 |

### 2.2 What the library table says

- **The 79 s figure is out of date.** `.cargo/config.toml` records the `zeebra` unit at 79.2 s of an
  83 s build on 2026-11-06. At `079cf302` the cold build is 668 s [646, 693] and the `zeebra` unit is
  all but 3 s of it: eleven minutes, on one core. The cause of the growth was not investigated. The
  CPU time is not unusual, about 650 CPU-s against P2's 810 for the same crate. One codegen unit
  means all of it runs on one thread.
- **The unit count is what costs, not the kind of LTO.** P4 (thin, one unit) is as slow as P0.
- **Past 16 units nothing improves.** P2, P3a and P3b are all 113–122 s. The front end is 25–31 s
  and serial in every profile. The 89 s after it does not shrink with 64 or 256 units, so the
  remainder is bounded by something serial too. The likely cause, not confirmed here, is that rustc
  generates LLVM IR for the units on one thread and only optimizes them in parallel.
- **A non-incremental rebuild is a full rebuild.** The two edit columns equal the cold column in
  every row, because the dependencies are about 3 s of it.
- **`lto = "thin"` builds the library fastest (76 s)** because cargo then emits only bitcode for it
  and leaves machine code to whichever binary links it. P2 pays 45 s more for object code and the
  crate-local ThinLTO pass; P5 skips that pass and sits between them.

### 2.3 Examples, benches and the edit loop

`--examples` and `cargo bench --no-run` were run after the library, at `-j48` for the parallel
profiles and `-j16` for P0, whose 132 concurrent whole-program links would not fit in memory at
`-j48` (one of them peaks at 22.5 GiB).

| profile | incr | `cargo build --release --examples` | CPU-hours | slowest unit (`m34_matrix`) | all other units done by | edit, then the first `--example f4_profile` | `cargo bench --no-run` | peak RSS GiB | `-j` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| P0 | no | 5154 1 | 5.3 | 4108 | 2192 | 760 [730, 761] 3 | 366 1 | 22.5 | 16 |
| P4 | no | — | — | — | — | 771 [746, 794] 3 | — | 7.3 | — |
| P1 | no | 671 [639, 713] 3 | 5.6 | 544 | 482 | 83 [82, 86] 3 | 45 [45, 51] 3 | 19.4 | 48 |
| P2 | no | 556 [541, 557] 3 | 3.4 | 414 | 341 | 125 [125, 125] 2 | 37 [37, 37] 2 | 17.6 | 48 |
| P3a | no | 544 1 | 3.5 | 393 | 316 | 142 1 | 39 1 | 19.1 | 48 |
| P3b | no | 567 [559, 600] 3 | 3.6 | 400 | 330 | 126 [121, 128] 3 | 37 [37, 38] 3 | 19.0 | 48 |
| P5 | no | 389 1 | 2.3 | 296 | 237 | 97 [96, 97] 3 | 30 1 | 17.7 | 48 |

The warm loop is the one a research session repeats: change the 64-bit field multiply, rebuild one
example, with the example-side library already built once.

| profile | incr | first `--example` after `--lib` | hot edit, then `--example f4_profile` | peak RSS GiB |
|---|---|---:|---:|---:|
| P1 | no | 81 1 | 78 [76, 80] 3 | 6.2 |
| P2 | no | 124 1 | 119 [119, 121] 3 | 6.2 |
| P5 | no | 100 1 | 97 [91, 103] 3 | 6.4 |
| P1 | yes | 88 1 | 28 [28, 28] 3 | 4.6 |
| P2 | yes | 140 1 | 73 [73, 73] 3 | 7.1 |
| P5 | yes | 105 1 | 31 [31, 32] 3 | 2.5 |

And the library alone under `incremental = true`:

| profile | cold `--lib` | edit a function nothing calls | edit the hot multiply |
|---|---:|---:|---:|
| P0 | 866 1 | 9 1 | 861 1 |
| P1 | 81 [78, 85] 3 | 8 [8, 9] 3 | 25 [23, 26] 3 |
| P2 | 137 [130, 137] 3 | 8 [8, 9] 3 | 70 [69, 71] 3 |

What these say:

- **`cargo build --release --examples` under P0 is 86 minutes, and 68 of them are one example.**
  `m34_matrix` takes 4108 s to link under fat LTO and 414–544 s under the parallel profiles, where
  it still decides the wall. Everything else is done in 37 minutes under P0 (at `-j16`) and in 4–8
  minutes otherwise. Whoever touches #1173 should look at why that one example is so
  large; it is a bigger lever on the examples build than any profile.
- **Examples compile the library a second time.** `--example` sees the library with the
  dev-dependencies' features, which is a different unit from the one `--lib` builds. The first
  example build after a `--lib` build therefore pays for the library again (the "edit, then the
  first `--example`" column, which equals a library build plus one link).
- **P1 is the fastest edit loop (78 s against P0's 760 s) and the slowest all-examples build among
  the parallel profiles (671 s against P2's 556 s).** Under `lto = "thin"` each example runs
  ThinLTO over the library it uses. For one example that is cheaper than P2's full library codegen;
  for 132 examples it is done 132 times (5.6 CPU-hours against 3.4).
- **Incremental compilation is worth having on P1 and not on P0.** It takes P1's warm loop from
  78 s to 28 s for 7% on the cold build. On P0 a real edit is still a full rebuild (861 s), and the
  cold build is 30% slower. This matters now: the shell these measurements were launched from
  exports `CARGO_INCREMENTAL=1`, and a `cargo build --release` typed into a shell that does is the
  866 s row, not the 668 s one.
- **Peak RSS** is 6–7 GiB for the library in every profile and 18–23 GiB for `m34_matrix`.

## 3. Runtime

### 3.1 Method

Two binaries per comparison from one tree: every arm was built from the same extracted
`079cf302`, each in its own target directory, and each binary reports its own profile stamp. The
arms ran through `tools/bench-job` in development mode inside another session's CCD reservation
(CPUs 8–23), one job per session, arms rotated within every repetition so each arm occupies each
position. A ratio is formed inside one repetition of one cell and never across repetitions; cells
print the median of those ratios with a 95% bootstrap interval.

| job | what | reps | attempts | flagged | of which the clock rule alone | verdict |
|---|---|---:|---:|---:|---:|---|
| `41e65cf5c56b` | 12 M33 rows x {1, 16} workers x P0, P4, P1, P2, P3a, P3b | 9 | 1296 | 617 | 567 | VOID |
| `1aa00f20f321` | M33 rows for P0, P1i, P2i, P5; M35 panel, field benches and matvec for P0, P4, P1, P1i, P2, P2i, P3b, P5 | 7 | 1680 | 527 | 522 | VOID |

No attempt failed, and every arm produced the same basis digest as P0 on every row. Both sessions
exceed the 20% flagged threshold. The flags are spread evenly over repetitions (61–90 of 240 in
each repetition of the second job) and are the 3% clock rule in all but 55 cases. This study's
own build lanes ran beside both jobs on the unreserved CCDs, which changes the boost clock the
reserved cores get; that is the likely cause and it was not confirmed. A third job to replace the
first was queued twice and withdrawn before it started, with two other sessions' jobs of about
1,300 cells each ahead of it on the lock.

So the tables are given three ways, and a reader should not rely on a row where they disagree:

- [`tables-runtime-clean.md`](../../research/1171-release-profile/tables-runtime-clean.md): wall,
  unflagged attempts only. The headline read.
- [`tables-runtime-unfenced.md`](../../research/1171-release-profile/tables-runtime-unfenced.md):
  wall, every attempt.
- [`tables-runtime-cycles.md`](../../research/1171-release-profile/tables-runtime-cycles.md): CPU
  cycles for the F4 rows, which do not move with the clock.

### 3.2 Per workload class

Median over rows of each row's median ratio to P0, the range of row medians, and the count of rows
above 1.05. Wall, unflagged attempts.

| class | P4 thin/1 | P1 thin/16 | P2 false/16 | P3b false/256 | P5 off/16 |
|---|---|---|---|---|---|
| F4 M33, 1 worker | 1.009 [0.953, 1.026], 0/12 | 1.002 [0.948, 1.128], 3/12 | 1.001 [0.952, 1.080], 3/11 | 1.010 [0.951, 1.113], 2/12 | 1.325 [1.138, 1.539], 12/12 |
| F4 M33, 16 workers | 0.993 [0.963, 1.035], 0/9 | 1.020 [0.952, 1.165], 3/11 | 1.018 [0.956, 1.157], 2/11 | 1.017 [0.953, 1.078], 2/10 | 1.312 [1.106, 1.873], 12/12 |
| F4 M35 panel, 1 worker | 1.043 [1.009, 1.073], 1/4 | 0.988 [0.924, 1.031], 0/4 | 0.992 [0.946, 1.038], 0/4 | 0.983 [0.944, 1.021], 0/3 | 1.223 [1.074, 1.303], 4/4 |
| F4 M35 panel, 16 workers | 1.004 [0.996, 1.027], 0/4 | 1.014 [0.998, 1.028], 0/4 | 1.012 [1.011, 1.041], 0/4 | 1.015 [1.010, 1.040], 0/4 | 1.288 [1.184, 1.356], 4/4 |
| field loop, L1 arrays | 0.999 [0.945, 1.026], 0/5 | 0.995 [0.959, 1.056], 1/5 | 0.997 [0.964, 1.371], 1/5 | 1.013 [0.989, 1.430], 2/5 | 1.369 [0.992, 17.476], 3/5 |
| field microbench | 1.000 [0.902, 1.181], 12/72 | 1.001 [0.892, 1.277], 24/81 | 1.003 [0.830, 1.349], 29/81 | 1.002 [0.838, 1.347], 22/72 | 1.121 [0.835, 2.118], 54/81 |
| sparse matvec, 1 thread | 0.992 [0.873, 1.771], 8/157 | 0.987 [0.821, 1.393], 22/157 | 0.999 [0.849, 1.372], 53/157 | 1.008 [0.865, 1.826], 59/157 | 1.435 [0.968, 6.301], 142/157 |
| sparse matvec, 16 threads | 1.058 [0.942, 1.311], 6/10 | 1.078 [0.895, 1.238], 6/10 | 1.122 [0.858, 1.403], 7/10 | 1.070 [0.883, 1.379], 6/10 | 1.523 [1.169, 2.198], 10/10 |

P3a ran only in the first job: 1.020 [0.954, 1.086], 2/11 at one worker and 0.988 [0.945, 1.025],
0/9 at sixteen. A denominator below the class size means a row had no unflagged pair for that arm.
The sixteen-thread matvec class has ten rows of 3–7 pairs each and intervals that mostly span 1;
P4 "losing" 6% there, against a profile it otherwise equals, is the size of that class's noise.

### 3.3 Do the three reads agree

P1/P0, class medians:

| class | wall, unflagged | wall, all attempts | cycles |
|---|---:|---:|---:|
| F4 M33, 1 worker | 1.002 | 1.000 | 0.998 |
| F4 M33, 16 workers | 1.020 | 1.021 | 0.982 |
| F4 M35 panel, 1 worker | 0.988 | 0.985 | 0.983 |
| F4 M35 panel, 16 workers | 1.014 | 1.015 | 1.013 |
| field microbench | 1.001 | 1.002 | n/a |
| sparse matvec, 1 thread | 0.987 | 0.997 | n/a |

They agree to within 1.5 points except the sixteen-worker M33 class in cycles, which counts every
worker's cycles and so answers a different question from wall. The losing rows are the same rows
in all three. The summary quotes row ranges from the all-attempts read where the unflagged read's
extreme is a single pair: `wide64 eco-12 entry` is 1.128 from one unflagged pair and
1.020 [1.008, 1.128] from nine.

### 3.4 The rows that lose more than 5%

All attempts, wall, P0's median beside each row.

| row | P0 | P4 thin/1 | P1 thin/16 | P2 false/16 | P3b false/256 |
|---|---:|---:|---:|---:|---:|
| F4 `gf32003 cyclic-7 f4`, 1 worker | 263 ms | 1.007 | 1.078 [1.075, 1.081] | 1.082 [1.077, 1.102] | 1.033 |
| F4 `wide64 cyclic-7 f4`, 1 worker | 293 ms | 0.980 | 1.070 [1.069, 1.072] | 1.074 [1.073, 1.088] | 1.035 |
| F4 `gf32003 cyclic-7 f4`, 16 workers | 138 ms | 0.993 | 1.145 [1.134, 1.167] | 1.145 [1.118, 1.160] | 0.991 |
| F4 `wide64 cyclic-7 f4`, 16 workers | 145 ms | 1.005 | 1.070 [1.038, 1.096] | 1.079 [1.064, 1.092] | 1.002 |
| F4 `m31 eco-11 f4`, 1 worker | 1305 ms | 1.024 | 1.012 | 1.030 | 1.065 [1.060, 1.093] |
| field `mul p255_bls12_381` | 5.2 us | 1.030 | 1.259 [1.212, 1.267] | 1.240 [1.194, 1.250] | 1.239 |
| field `mul p254_bn254` | 5.3 us | 0.983 | 1.206 [1.141, 1.256] | 1.199 [1.116, 1.232] | 1.205 |
| field `batch/inverse p68_mont` | 10.5 us | 0.980 | 1.283 [1.272, 1.316] | 1.308 [1.285, 1.319] | 1.350 |
| field `batch/inverse p255_bls12_381` | 16.4 us | 0.965 | 1.273 [1.242, 1.287] | 1.304 [1.279, 1.310] | 1.271 |
| kernel loop, GF(2^8) | 5.7 us | 0.948 | 0.956 [0.948, 0.961] | 1.371 [1.365, 1.388] | 1.429 |
| kernel loop, BN254 | 24.5 us | 0.999 | 1.006 [1.002, 1.008] | 0.993 | 1.199 [1.179, 1.210] |
| matvec BN254 `T_x4` D=3125, crate rows, 1 thread | 78 us | 1.008 | 1.391 [1.386, 1.393] | 1.371 [1.368, 1.384] | 1.374 |
| matvec BN254 `T_x5` D=15625, CSR gather, 1 thread | 410 us | 1.016 | 1.297 [1.210, 1.331] | 1.310 [1.253, 1.315] | 1.315 |

And the rows that gain, so the medians are not read as "no row moves": `gf32003 mq-random-10 entry`
0.946, `gf32003 katsura-11 entry` 0.956, M35 `katsura-12 koalabear entry` 0.906 [0.896, 0.925],
Goldilocks `add` 0.92, BabyBear DRAM-sized matvec 0.846 [0.806, 0.909], all under P1.

What the pattern says:

- **The losses follow the unit count.** P4 (thin, one unit) is at parity on every row above; P1,
  P2 and P3b lose the same multi-limb rows by the same amounts. Splitting the crate into 16 units
  is what costs, not giving up fat LTO.
- **Multi-limb field arithmetic is the exposed class**: 254- and 255-bit Montgomery multiply,
  batch inversion, the 68-bit primes, and through them every BN254 matvec row. These tight loops
  lose 20–39%.
- **F4 over the word-sized fields is nearly unaffected**, with `cyclic-7` the one consistent
  loser. Its intervals are tight (1.075–1.081), so it is a real 7–8%, and 15% at 16 workers on
  `gf32003`. Why that system and not `eco` or `katsura` was not investigated.
- **P1 keeps what P2 loses on GF(2^8)** (0.956 against 1.371), so cross-crate ThinLTO does recover
  some inlining that crate-local ThinLTO does not.

## 4. Does `#[inline]` recover the losses

No. `add-inline.py` put `#[inline]` on every function with a body in `src/fields/*.rs` (356
annotations), the blunt upper bound of "annotate the hot generic field functions". P1i and P2i are
P1 and P2 built from that tree. All attempts, wall:

| row | P1 | P1i | P2 | P2i |
|---|---:|---:|---:|---:|
| F4 M33, 1 worker, class | 1.000 [0.946, 1.078], 2/12 | 1.011 [0.952, 1.111], 2/12 | 1.012 [0.954, 1.082], 2/12 | 1.007 [0.954, 1.082], 2/12 |
| F4 M33, 16 workers, class | 1.021 [0.952, 1.145], 2/12 | 1.015 [0.949, 1.146], 2/12 | 1.020 [0.956, 1.145], 2/12 | 1.016 [0.954, 1.143], 2/12 |
| F4 `gf32003 cyclic-7 f4`, 1 worker | 1.078 | 1.111 [1.110, 1.114] | 1.082 | 1.082 |
| F4 `gf32003 cyclic-7 f4`, 16 workers | 1.145 | 1.146 [1.136, 1.173] | 1.145 | 1.143 |
| field microbench, class | 1.002 [0.914, 1.283], 20/81 | 1.012 [0.897, 1.301], 27/81 | 1.006 [0.899, 1.308], 23/81 | 1.008 [0.906, 1.312], 23/81 |
| field `mul p255_bls12_381` | 1.259 | 1.276 [1.263, 1.297] | 1.240 | 1.265 [1.198, 1.286] |
| kernel loop, BN254 | 1.006 | 1.212 [1.200, 1.229] | 0.993 | 1.215 [1.204, 1.223] |
| kernel loop, BabyBear | 0.995 | 1.197 [0.972, 1.288] | 1.007 | 0.994 |
| kernel loop, GF(2^8) | 0.956 | 1.397 [1.392, 1.406] | 1.371 | 1.400 |
| sparse matvec, 1 thread, class | 0.997, 25/157 | 1.007, 59/157 | 1.006, 56/157 | 1.003, 55/157 |

The same two F4 rows lose by the same amount, the multi-limb rows are unchanged, and the blanket
annotation makes kernel loops **slower** than leaving them alone: three of five by 20–40% under
P1, and the BN254 one by 22% under P2.

For #1173 this means:

- **Do not land blanket `#[inline]` on `src/fields/`.** It recovers nothing and costs P1 the
  GF(2^8), BN254 and BabyBear kernels.
- The losses are a code-generation-unit effect inside the crate, so the candidates worth testing
  are narrower: `#[inline(always)]` on the multi-limb carry and Montgomery-reduction helpers
  specifically, or a per-package or named-profile override that keeps one unit where published
  figures are taken. Neither was tested here.
- Nothing under `src/` was changed in this PR.

## 5. Notes for #1173

- **Published figures and the baseline policy.** Every committed baseline and scoreboard row was
  measured under P0. A profile change moves the multi-limb rows by 20–39% and `cyclic-7` by 7–15%,
  so those figures cannot be compared across it. The cheapest way to keep them is a named profile
  holding today's settings (`[profile.publication]` inheriting `release` with `lto = "fat"`,
  `codegen-units = 1`) for anything that is published, with `release` becoming P1 for the edit
  loop. `zeebra::util::build_profile()` already stamps which one a binary was built with.
- **`.cargo/config.toml`'s comment** quotes the 79 s build; it should quote this document.
- **`m34_matrix`** is 68 of the 86 minutes of `--examples` under P0 and still the longest unit
  under every profile (§2.3).
- **`CARGO_INCREMENTAL=1` in the shell** makes today's P0 build 30% slower for no benefit (§2.3).
  Under P1 the same setting is worth 50 s per edit, once its runtime has been checked.

## 6. How shared the machine was

Plainly: very. This is a development-mode study on a workstation other agents were using.

- **Reservation.** CCDs 1–2 (CPUs 8–23 and siblings) were reserved by another session for the
  whole day, so every build saw a 96-CPU cpuset, not 128. The runtime jobs ran inside that
  reservation through `tools/bench-job`, queued on the CCD lock behind other sessions' jobs (waits
  of 6166 s and 6671 s).
- **Build lanes.** The serial profiles need eleven minutes per library build, so the lanes were
  split: P0 and P4 each had their own lane and source copy (one core each), and P1, P2, P3 and P5
  shared a third lane, where they were never timed beside each other. The 1-minute load beside the
  build steps ranged from 5 to 47, from other sessions' work and from these lanes' own
  many-target steps. Within a profile the repetitions agree to a few percent (the bracketed
  ranges), and the differences between profiles are 1.2x to 9x, so the load does not change any
  ranking in §2. It could move a parallel profile's absolute figure by several percent.
- **Lanes not all equal.** P3a has one repetition, P0's `--examples` and `bench --no-run` have one
  (86 minutes each time), and P0's ran at `-j16` where the others ran at `-j48`. P4's many-target
  steps were not run. P2's "first `--example`" and `bench` columns have two repetitions because the
  lane was restarted to add `--timings`.
- **Discarded.** A first incremental lane ran beside the parallel lane and read 175 s for a build
  that takes 137 s alone. Its records were dropped and the lane re-run afterwards.

- **Runtime.** Both jobs ran in development mode on CPUs 8–23 inside another session's
  reservation, and both sessions are void under the 20% rule (§3.1). The runtime figures are
  paired ratios, which is what survives that; no absolute wall in this document should be quoted.

## 7. Not done, and uncertain

- **No valid runtime session.** Both are void by the clock rule. Three reads agree on the class
  medians and on which rows lose, but a publication-mode confirmation on a quiet machine has not
  been run, and the recommendation should be read with that in mind.
- **Runtime under `incremental = true` was not measured.** The arm (`P1n` in `job.py`) was built
  and queued with a repeat of the first job, then withdrawn with it. Only its build times are
  here.
- **Why `cyclic-7` loses and why the multi-limb fields lose** were not investigated beyond
  showing that one codegen unit removes both losses and blanket `#[inline]` does not.
- **Targeted `#[inline(always)]`** on the multi-limb helpers was not tested; §4 tested only the
  blanket annotation.
- **Signature F4, the linear-algebra criterion benches and the external comparands** were not
  run. The arms were built with `--features research-sigf4` and the `linear_algebra` and
  `sparse_linear_algebra` benches, so the binaries existed, but no job used them.
- **Sixteen-thread matvec** has 3–7 pairs per row and should be treated as unmeasured.
- **Why the build grew from 79 s to 668 s** since 2026-11-06 was not investigated.
- **The serial tail past 16 units** (§2.2) is attributed to single-threaded IR generation without
  a `-Z time-passes` run to confirm it.
- **`cargo test --release`** and the nightly's optimized-test build were not timed.
- **Build repetitions** are 3 for most cells and 1 for P3a and for P0's two many-target steps
  (§6). `cargo build --release --examples` was not run under P4.
