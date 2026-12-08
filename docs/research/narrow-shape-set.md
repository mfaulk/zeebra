# A narrow shape set for development builds of the harness (#1574)

**Verdict:** adopted — opt-in narrow development build

**Measured at:** `e3819a81`, 2026-12-03. Development laptop: Apple M4 Pro, 14 cores, 48 GiB, macOS,
rustc 1.95.0, `cargo build --release` at the default job count, a private target directory per
build, `RUSTC_WRAPPER=""`, `CARGO_INCREMENTAL=0`. Three other agents built beside every row (1-minute
load 16 to 26 on 14 cores), so CPU time leads and wall follows.
**Build profile:** every figure is `profile=release; opt-level=3; lto=thin; codegen-units=16`; the
narrow build's stamp adds `shape-set=m34-narrow`, which is the subject.
**Scripts and records:** [`research/1574-narrow-shapes/`](../../research/1574-narrow-shapes/README.md).

## Summary

`cargo build --release --features research-sigf4,m34-narrow-shapes --example m34_matrix` compiles 12
of the harness's 201 (field, variable count) shapes: those of M38's kernel rows. From cold it takes
**about 540 CPU-seconds and 110 s of wall, against 2,360 CPU-seconds and 440 s** for the full
harness: 4.3× less CPU and 4× less wall on this machine. The narrow binary is 8.7 MB, the full one
107 MB. The runtime of the shapes that remain did not move: 0.995 and 0.997 of the full build's
engine time on the two rows read, the same basis digest throughout.

## 1. The shape set

M38's kernel rows (`docs/MILESTONE-SPARSE-LANE.md` §5) are Eco-13, Katsura-12, Chandrasekhar-H 12 and
dense MQ-12 at 2³¹ − 1, with Noon-9 as the row that must not move. §6 reads S's adoption on the same
families at BabyBear, every change against the 64-bit guard 2⁶⁴ − 59, and dense MQ-11 is the other
R3 rung. The set is the variable counts of those rows at those three fields:

| Field | Variables | Rows |
|---|---|---|
| 2³¹ − 1, BabyBear, 2⁶⁴ − 59 | 9, 11, 12, 13 | Noon-9; dense MQ-11; Katsura-12, Chandrasekhar-H 12, dense MQ-12; Eco-13 |

KoalaBear, 2⁶⁴ − 353 and the other rungs (Katsura-13, Eco-12 and Eco-14, Chandrasekhar-H 11, 13
and 14, Noon-10) are left out: they are confirmation and score rows, which come from the full
harness. Every shape costs the same, about 1.5 s of wall and 12 CPU-seconds on the bench host
(`build-time.md`), so adding a field or a count is a linear trade; the list is `kernel_shapes!` in
`examples/m34_matrix.rs`.

## 2. Build time

Three alternating pairs of cold builds, in the order taken (`builds.tsv`). CPU is user + system
from `/usr/bin/time -l`; the build's peak RSS is the largest single process.

| build | wall | CPU (user + sys) | peak RSS | load before, after | binary |
|---|---:|---:|---:|---|---:|
| full | 443.6 s | 2,357 s | 18.9 GB | 16.1, 17.6 | 106.9 MB |
| narrow | 106.1 s | 540 s | 7.4 GB | 17.6, 24.7 | 8.7 MB |
| narrow | 112.7 s | 544 s | 7.3 GB | 24.7, 24.0 | 8.7 MB |
| full | 441.1 s | 2,357 s | 18.4 GB | 24.0, 15.6 | 106.9 MB |
| full | 573.9 s | 2,511 s | 15.9 GB | 15.6, 18.6 | 106.9 MB |
| narrow | 112.2 s | 549 s | 7.5 GB | 18.6, 26.0 | 8.7 MB |

| | full, median | narrow, median | full ÷ narrow |
|---|---:|---:|---:|
| CPU | 2,357 s | 544 s | 4.3× |
| wall | 443.6 s | 112.2 s | 4.0× |

CPU is steady within 7% for the full build and 2% for the narrow one; the third full build's wall
(574 s) and system time (78 s against 33 s) are the machine, not the build. The narrow figure
includes the library and the dependencies, which the shape set does not touch and which are now
most of what is left: 77 s of wall on the bench host's cold `--lib` build (`build-time.md` §1).

## 3. Runtime of the shapes that remain

The narrow set changes no engine and no profile, but it changes how the example's functions fall into
codegen units, which moved figures by up to about 1% in #1171 and #1462. So the two binaries above
were read on two rows the narrow set keeps: Chandrasekhar-H 12, a kernel row, at 2³¹ − 1 and at the
64-bit guard, `--engine sig`, one worker. 15 rounds, the binaries alternating with the order
rotating by round, the ratio taken inside each round. Unpinned, beside the same builds: a direction
read, not a result.

| row | full, median | narrow ÷ full, engine call | narrow ÷ full, process wall |
|---|---:|---|---|
| `gen-chandrasekhar-h-12@p31` | 2.37 s call, 3.43 s wall | 0.995 [0.985, 1.020] | 0.992 [0.830, 1.012] |
| `gen-chandrasekhar-h-12@p64` | 2.90 s call, 4.05 s wall | 0.997 [0.977, 1.008] | 0.995 [0.982, 1.009] |

Cells are `median [min, max]` over 15 rounds; above 1 is slower. Every attempt completed, and each
row returned one `basis_sha256` from both binaries. Both rows read the narrow build marginally
faster, inside the spread, so nothing here says the narrow binary measures differently from the
full one. It is still a different binary: both arms of an A/B are built the same way, and no
narrow figure is set beside a full one.

## 4. What the switch does

- `--features m34-narrow-shapes` selects `kernel_shapes!` in place of `full_shapes!`. The default
  build, and every CI job, is the full set; the feature is off unless named. `--all-features`
  (clippy, docs.rs) builds the narrow harness, which only compiles.
- A record whose shape the full harness has but the narrow build left out **panics**, naming the
  feature, so the attempt fails. A typed refusal would be a normal exit that a campaign scores as
  the engine declining the row.
- The library's build stamp ends with `; shape-set=m34-narrow`, and `tools/bench-job` refuses such
  a binary in publication mode. Every reply carries `shape_set`.

## 5. Not done

- No bench-host read. The figures are the laptop's; the bench host's full build is 387 s of wall
  at `-j24` (`build-time.md`), and the narrow build there is not measured.
- No edit-loop figure: a library edit rebuilds the library and then the example, and the narrow
  example's part of that shrinks in proportion; not timed.
