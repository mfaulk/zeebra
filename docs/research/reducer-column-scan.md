# A column scan in the signature engine's field reducer (#1407)

**Verdict:** adopted — default signature field-reducer column scan

**Status:** shipped, on by default (`SigF4Options::column_scan`). The basis is unchanged.

**Measured at:** `49897681` (tag `measured/1407-column-scan`), `examples/m34_matrix.rs` built with
`--profile release-fat --features research-sigf4` from the committed tree (sha256
`a4b23f49291ac600…`), rustc 1.99.1. **Development mode:** Threadripper PRO 5995WX, CPU 8 or CPUs
8-23, no CCD reservation and no exclusive lock, so read the paired ratios. Both arms are one
binary's `--engine sig`, with and without `--no-column-scan`. The calibration in §3 is a separate,
earlier session and says so. The branch was then rebased over #1428 (the 64-bit lane, off by
default), which edits the same function; §6 is the pinned bench-host read of that rebased tree, at
`f9ebb826`, and it is the read the adoption rests on.
**Across profiles:** §3 and §4 are `release-fat` builds at `49897681`; §6 is a `release` build
(thin LTO, 16 units, #1459) at `f9ebb826`. No ratio crosses the two. Records and scripts:
[`research/1407-column-scan/`](../../research/1407-column-scan/README.md).

## 1. What changed

`sigf4::engine::Workspace::reduce` kept a bitset of possibly-nonzero columns and set a bit for
every coefficient product: a load, an OR and a store beside each multiply. The
[CPU performance review](cpu-performance-review.md) found that loop to be 50 to 83% of a
single-worker solve on 64-bit fields and bound by its instruction count.

A scanning workspace (`Workspace::scanning`) keeps no bitset. It walks the row's cells from its
first column to the furthest column any applied pivot reached, as `linalg::lane` does. Pivot tails
only reach columns to the right, so every nonzero cell is inside that range. Zero runs are skipped
eight cells at a time by a fold with no early exit, which compiles to a vector compare where the
field is a machine word. The inner loop is then the multiply and subtract alone.

## 2. The rule

A scan visits up to `ncols` cells per target and saves bookkeeping per product. A batch scans when
the batch before it spent at least one product per four columns on each target
(`LaneReuse::scans`, `SCAN_CELLS_PER_PRODUCT = 4`). A run's first batch never scans, and a lane
batch never does. Under the `research-work` feature the scan is off, because that feature's density
trace reads the touched path.

Batches that scanned, from one staged run per row:

| Row | Batches | Scanned | In the 31-bit lane |
|---|---:|---:|---:|
| `katsura-12@goldilocks` | 12 | 10 | 0 |
| `katsura-13@goldilocks` | 15 | 13 | 0 |
| `eco-13@goldilocks` | 27 | 23 | 0 |
| `mq-full-11-s0@goldilocks` | 11 | 10 | 0 |
| `gen-chandrasekhar-h-12@goldilocks` | 13 | 9 | 0 |
| `eco-12@w59` | 25 | 21 | 0 |
| `noon-9@goldilocks` | 17 | 2 | 0 |
| `noon-10@goldilocks` | 19 | 2 | 0 |
| `katsura-12@m31` | 12 | 1 | 9 |

## 3. Calibrating the rule

An earlier session timed the constant before it was fixed: Thin-LTO `release`, three repetitions,
one worker, an uncommitted tree with the constant read from the environment. `all` scans every
batch but the first. Ratios are against no scan.

| Row | 1 | 4 | 16 | all |
|---|---:|---:|---:|---:|
| `noon-9@goldilocks` | 1.018 | 1.004 | 1.005 | 1.023 |
| `noon-10@goldilocks` | 1.004 | 1.006 | 1.010 | 1.013 |
| `katsura-12@goldilocks` | 0.792 | 0.793 | 0.793 | 0.792 |
| `eco-13@goldilocks` | 0.822 | 0.822 | 0.825 | 0.825 |
| `eco-12@w59` | 0.858 | 0.855 | 0.863 | 0.859 |
| `mq-full-11-s0@goldilocks` | 0.788 | 0.785 | 0.785 | 0.784 |
| `gen-chandrasekhar-h-12@goldilocks` | 0.870 | 0.871 | 0.872 | 0.865 |

The gain does not depend on the constant, and the loss on Noon is small at every setting: the
review's experiment lost 5 to 6% on Noon-9 with a cell-at-a-time scan, and the strided skip brought
an unguarded scan to about 2%. The rule removes most of what is left. 4 was kept; three repetitions
do not separate 4 from 16.

## 4. Result

Nine repetitions, arm order rotated, one fresh process per solve. `aa` is the default arm run a
second time; its ratio to the touched arm should match the scan's, and does within 1% everywhere
except Noon-10 at one worker.

| Row | Workers | Touched, median s | Scan, median s | Ratio | Ratio range | Ratio, `aa` |
|---|---:|---:|---:|---:|---|---:|
| `katsura-12@goldilocks` | 1 | 3.941 | 3.150 | 0.802 | 0.792-0.820 | 0.807 |
| `eco-13@goldilocks` | 1 | 13.121 | 10.702 | 0.810 | 0.789-0.877 | 0.816 |
| `mq-full-11-s0@goldilocks` | 1 | 4.323 | 3.450 | 0.801 | 0.787-0.829 | 0.803 |
| `gen-chandrasekhar-h-12@goldilocks` | 1 | 5.559 | 4.810 | 0.870 | 0.839-0.894 | 0.868 |
| `eco-12@w59` | 1 | 1.878 | 1.540 | 0.815 | 0.808-0.838 | 0.818 |
| `katsura-12@w59` | 1 | 3.896 | 2.998 | 0.780 | 0.759-0.797 | 0.773 |
| `noon-9@goldilocks` | 1 | 1.312 | 1.321 | 1.003 | 0.932-1.063 | 1.005 |
| `noon-10@goldilocks` | 1 | 11.558 | 11.524 | 1.003 | 0.878-1.054 | 1.021 |
| `katsura-13@goldilocks` | 1 | 29.346 | 22.377 | 0.773 | 0.755-0.854 | 0.768 |
| `katsura-12@m31` | 1 | 1.857 | 1.848 | 0.996 | 0.982-1.049 | 0.992 |
| `katsura-12@goldilocks` | 16 | 1.072 | 0.989 | 0.917 | 0.868-0.954 | 0.918 |
| `eco-13@goldilocks` | 16 | 8.150 | 6.725 | 0.826 | 0.805-0.839 | 0.829 |
| `mq-full-11-s0@goldilocks` | 16 | 0.899 | 0.824 | 0.914 | 0.908-0.924 | 0.916 |
| `gen-chandrasekhar-h-12@goldilocks` | 16 | 2.550 | 2.441 | 0.956 | 0.936-0.970 | 0.961 |
| `eco-12@w59` | 16 | 1.335 | 1.161 | 0.872 | 0.859-0.891 | 0.867 |
| `katsura-12@w59` | 16 | 1.078 | 0.980 | 0.916 | 0.841-0.921 | 0.915 |
| `noon-9@goldilocks` | 16 | 1.263 | 1.254 | 0.992 | 0.961-1.004 | 0.998 |
| `noon-10@goldilocks` | 16 | 10.047 | 10.076 | 1.003 | 0.950-1.047 | 1.004 |
| `katsura-13@goldilocks` | 16 | 5.366 | 4.947 | 0.916 | 0.903-0.954 | 0.916 |
| `katsura-12@m31` | 16 | 0.923 | 0.894 | 0.974 | 0.962-0.996 | 0.981 |

Every arm of a row produced the same `basis_sha256`; `summarize.py` fails otherwise.

Against the issue's acceptance:

- **At most 0.85x on Katsura-12 and Eco-13 over Goldilocks at one worker:** 0.802 and 0.810.
- **No row above 1.02x, Noon included:** the largest median ratio is 1.003. The Noon rows' ranges
  are wide (0.88 to 1.06) in both the scan and `aa` arms, so that session was noisy on them and the
  median is what the claim rests on.
- **Held-out row:** Katsura-13 was not used for calibration; 0.773 at one worker, 0.916 at 16.
- **31-bit rows:** Katsura-12 over Mersenne-31 takes the lane on 9 of 12 batches and scans one of
  the rest; it does not regress.

## 5. Limits

- Development mode. The issue asked for `tools/bench-job`; this is the same interleaving and
  repetition count without its exclusive lock or contamination gates.
- Not measured: fields of more than 64 bits, binary fields, and matrices above about 30,000
  columns. The scan is generic over the field, so those take it too.
- The rule predicts from the previous batch. A run whose batches change character abruptly can
  scan one batch that should not have, at a cost bounded by §3's `all` column.

## 6. Pinned read (M37 package K)

**Measured at:** `f9ebb826` (this branch rebased over #1428), `examples/m34_matrix.rs` built with
`--release --features research-sigf4` from `git archive`, binary sha256 `6723c00fa20d90d7…`.
**Publication mode:** `tools/bench-job` job `8e08e9a15569`, exclusive lock, CCDs 1–2 reserved, one
worker pinned to CPU 8, nine repetitions with the arms rotated, clock from cycle counts. 513
attempts, all complete; 61 were flagged contaminated and are not timed, so a row has 6 to 9 clean
pairs and the tool's own verdict column reads *stopped* below nine. The session is not void.
Manifest, report and journal: [`research/1407-column-scan/pinned/`](../../research/1407-column-scan/pinned/).

Three arms of one binary on `--engine sig`: `touched` (`--no-column-scan --no-lane64`), `scan`
(`--no-lane64`, the default) and `scan-lane64` (`--lane64`, #1408's lane, under which a lane batch
does not scan). Rows are development rows of the M36 panel. Ratios are arm ÷ `touched`, paired per
repetition, with the 95% bootstrap interval.

| Row | `touched` | `scan` | `scan-lane64` |
|---|---:|---:|---:|
| Katsura-12, 2⁶⁴ − 59 | 4.27 s | 0.821 (0.816–0.823) | 0.951 (0.948–0.955) |
| Katsura-12, Goldilocks | 4.43 s | 0.798 (0.793–0.803) | 0.918 (0.912–0.944) |
| Katsura-13, Goldilocks | 30.5 s | 0.793 (0.792–0.813) | 0.892 (0.892–0.916) |
| Eco-12, 2⁶⁴ − 59 | 1.93 s | 0.853 (0.849–0.855) | 0.972 (0.962–0.977) |
| Eco-13, 2⁶⁴ − 59 | 12.6 s | 0.860 (0.858–0.863) | 0.945 (0.944–0.954) |
| Eco-13, Goldilocks | 13.0 s | 0.825 (0.822–0.829) | 0.910 (0.908–0.911) |
| MQ-11, 2⁶⁴ − 59 | 4.52 s | 0.802 (0.797–0.808) | 1.374 (1.363–1.385) |
| MQ-11, Goldilocks | 4.68 s | 0.788 (0.784–0.789) | 1.331 (1.321–1.336) |
| MQ-12, 2⁶⁴ − 59 | 28.7 s | 0.788 (0.786–0.790) | 1.436 (1.428–1.440) |
| Chandrasekhar-H 11, 2⁶⁴ − 59 | 1.52 s | 0.914 (0.905–0.922) | 1.005 (0.992–1.022) |
| Chandrasekhar-H 12, 2⁶⁴ − 59 | 6.66 s | 0.887 (0.877–0.903) | 0.985 (0.979–0.991) |
| Chandrasekhar-H 12, Goldilocks | 6.84 s | 0.881 (0.880–0.883) | 0.960 (0.954–0.962) |
| Chandrasekhar-H 13, 2⁶⁴ − 59 | 31.8 s | 0.899 (0.893–0.907) | 0.984 (0.974–0.989) |
| Noon-9, 2⁶⁴ − 59 | 2.40 s | 1.002 (0.977–1.016) | 0.994 (0.967–1.000) |
| Noon-9, Goldilocks | 2.40 s | 0.999 (0.983–1.004) | 0.997 (0.994–0.999) |
| Noon-10, 2⁶⁴ − 59 | 17.0 s | 1.001 (0.993–1.007) | 1.001 (0.993–1.004) |
| Katsura-12, 2³¹ − 1 | 2.37 s | 1.001 (0.997–1.009) | 1.007 (1.001–1.012) |
| Eco-12, 2³¹ − 1 | 1.29 s | 1.001 (0.995–1.008) | 1.001 (0.997–1.010) |
| Noon-9, 2³¹ − 1 | 2.28 s | 1.004 (1.000–1.015) | 1.002 (0.995–1.008) |

The `touched` column is the report's median wall over that arm's clean attempts; the ratios are
its paired ratios.

**K's rule** (plan §6): at least 1.10× at one worker on two families at a 64-bit prime, no row
above 1.02× of the baseline, Noon included, and the basis digest unchanged.

- **The column scan is adopted.** It is 1.16–1.27× on Katsura, Eco and dense MQ at both 64-bit
  primes, and 1.09–1.14× on Chandrasekhar-H. No row's median is above 1.004 and no interval
  reaches 1.02. Every row has one basis digest across the three arms.
- **The 64-bit lane (#1408) is rejected as a default** and stays off. Beside the scan it is slower
  on every 64-bit row but Noon, by 1.09–1.16× on Katsura, Eco and Chandrasekhar-H and by 1.69–1.82×
  on dense MQ, where it is 1.33–1.44× slower than the engine with neither change. The CPU review's
  0.59–0.78× for the two changes together does not reproduce here: the scan alone gives
  0.79–0.91×, and the lane takes part of it back.

Not read: the 14-variable rungs, the rows at 2⁶⁴ − 353 (untouched, left for package A) and 16
workers. The lane without the scan was not an arm.
