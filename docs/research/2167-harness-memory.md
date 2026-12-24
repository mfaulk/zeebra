# What is the lib test harness's 12 to 16 GiB of compile memory made of? (#2167)

**Verdict:** pending. The tests are three quarters of the peak, and their cost
follows the number of (field, variable count) pairs they run an engine on:
198 pairs, about 9,000 compiled functions and 62 MiB each. No single module
or helper is worth removing alone, and nothing is changed here.

**Measured at:** `1f5c9f301b78cb070f17db4725f460fce79b826d`, 2026-12-24 UTC.
Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0, CI's `test` profile settings,
`cargo test --lib --no-run -j4`, other builds running: development figures.
[Records and reproduction](../../research/2167-harness-memory/README.md).

The issue asks for the harness's one rustc under about 10 GiB on four jobs.
The Docker VM on this laptop has 8 GiB, so these are native macOS reads, not
the Linux container read the issue asks for. The unmodified tree peaks at
16.6 GiB here, against 14.1 GiB on the bench host with the same settings
(`docs/guide/development.md`). Counts of compiled functions do not depend on
the machine.

## Where the memory goes

One unmodified build, resident memory before and after each pass:

| Pass | Seconds | Resident after | Added |
|---|---:|---:|---:|
| Parse, expand, type check, borrow check | 10 | 1.9 GB | 1.9 GB |
| Collecting the functions to compile | 52 | 8.5 GB | 6.6 GB |
| Partitioning into codegen units | 13 | 10.2 GB | 1.6 GB |
| Emitting LLVM IR | 49 | 14.1 GB | 4.4 GB |
| LLVM | 72 | 6.9 GB | falls |

The peak is at the hand-over from the front end to LLVM, and three quarters
of it is in place before LLVM starts. That is why codegen units, LTO and
debuginfo moved it so little in #2065. The harness compiles 2.54 million
functions, from 2.28 million instantiations of 24,250 generic ones.

## Tests, not the library

| Test modules disabled | Peak, GiB | Instantiations | Fewer than the full tree |
|---|---:|---:|---:|
| None | 16.64 | 2,280,437 | |
| All 287 | 4.36 | 496,361 | 1,784,076 |
| `grobner/external` | 14.78 | 1,941,608 | 338,829 |
| `grobner`, outside the four named here | 14.97 | 1,995,574 | 284,863 |
| `grobner/fglm` | 15.39 | 2,071,489 | 208,948 |
| `poly` | 16.28 | 2,127,210 | 153,227 |
| `grobner/sigf4` | 15.88 | 2,128,707 | 151,730 |
| `grobner/f4` | 15.74 | 2,128,781 | 151,656 |
| `linalg` | 16.61 | 2,258,382 | 22,055 |
| Everything outside `grobner`, `poly`, `fields`, `linalg` | 16.55 | 2,256,224 | 24,213 |
| `fields` | 16.69 | 2,263,013 | 17,424 |

The library compiled as the harness compiles it, with no tests, is 4.4 GiB.
The tests add 12.3 GiB and 1.78 million instantiations. The groups' own
figures sum to 1.35 million: the other 0.43 million are shared, compiled as
long as any one group uses them. So no group is a large win alone. The
largest, the tests under `grobner/external`, is 1.9 GiB.

Peak memory is the noisier figure. Ten builds with one `fields` module
disabled each (0.2% of the instantiations at most) read 16.45 to 16.79 GiB.
One build with all of `fields` disabled read 13.93 GiB, and the same build
repeated read 16.69. A single peak read can be off by gigabytes; the
instantiation counts are exact and repeat.

## What the count follows

Both engines are generic over the field and the number of variables, and
the default route can hand a system from one to the other, so a test that
computes a basis at a new (field, variable count) pair compiles both for it.
The tests do that for **198 pairs** over 45 fields
([`shapes.txt`](../../research/2167-harness-memory/shapes.txt)); the
signature engine is compiled for 195 of them. That is about 9,000
instantiations and 62 MiB of peak a pair, taking the tests' whole share.
The standard sort is an example of what a pair brings: 4,563
instantiations after #1546, some 23 a pair, and its parts are about a
tenth of the estimated code.

| Field | Variable counts | Pairs |
|---|---|---:|
| `PrimeFieldElement64<2^31 - 1>` | 1 to 14, 26, 40, 48, 64, 130, 140 | 20 |
| `PrimeFieldElement32<32003>` | 2 to 14 | 13 |
| `PrimeFieldElement64<2^64 - 59>` | 2 to 11 | 10 |
| `PrimeFieldElement32<2>` | 2 to 10 | 9 |
| `PrimeFieldElement64<1073741827>` | 4 to 11, 14 | 9 |
| `PrimeFieldElement64<2^64 - 353>` | 2, 4 to 10, 14 | 9 |
| `PrimeFieldElement32<31>` | 2 to 8, 12, 26 | 9 |
| Goldilocks | 2 to 8, 10 | 8 |
| `PrimeFieldElement64<541>` | 3 to 6, 8, 34, 36, 40 | 8 |
| BN254 Fr | 1 to 7 | 7 |
| `PrimeFieldElement32<2^31 - 1>` | 2 to 8 | 7 |
| 34 other fields | | 89 |

## What was ruled out

- **The library's own generic code.** 4.4 GiB without tests.
- **The observer parameter of `f4_run`.** Each pair is compiled for both
  `Ignore` and `Cancel`, which doubles `f4_run` and `reduce_batch_observed_in`
  and nothing below them: 24,108 of 2.54 million functions, under 1%.
- **Any one module under `fields`**, and the per-field law tests of
  `for_each_field!`: `fields` as a whole is 17,424 instantiations.

## What would move it

In order of what the counts support. None is done here: each changes what
the tests cover or where they live, across files most pull requests edit.

1. **Fewer pairs.** Reaching 10 GiB on the bench host from 14.1 means about
   a third fewer, some 65 pairs. Where a test's field or variable count is
   incidental, it can use one already compiled. The table shows the
   candidates: 2^31 - 1 is tested in two representations (27 pairs), two
   primes next to 2^64 are swept over the same variable counts (19), and
   eight wide variable counts (26 to 140) are each used by a handful of tests.
   Which of those are incidental is a reading of each test, not a count.
2. **Move tests that use only the public interface into integration test
   binaries**, each its own rustc. The harness's peak falls by the group's
   share (`grobner/external` is the largest, 1.9 GiB), and the shared 0.43
   million instantiations are then compiled once a binary, so the summed
   peak on four jobs may not fall with it. How many of those tests reach
   crate-private items was not counted.
3. **A lint on new pairs.** `shapes.py` prints the pair count from a build;
   a threshold on it in CI would say when a pull request adds one, which is
   the growth #1547 and #2065 each met as a lost runner.

Not measured: the same table on Linux, the optimized nightly harness, and
the harness with a research feature on.
