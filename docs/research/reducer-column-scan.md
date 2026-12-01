# A column scan in the signature engine's field reducer (#1407)

**Status:** shipped, on by default (`SigF4Options::column_scan`). The basis is unchanged.

**Measured at:** `49897681` (tag `measured/1407-column-scan`), `examples/m34_matrix.rs` built with
`--profile release-fat --features research-sigf4` from the committed tree (sha256
`a4b23f49291ac600…`), rustc 1.99.1. **Development mode:** Threadripper PRO 5995WX, CPU 8 or CPUs
8-23, no CCD reservation and no exclusive lock, so read the paired ratios. Both arms are one
binary's `--engine sig`, with and without `--no-column-scan`. The calibration in §3 is a separate,
earlier session and says so. The branch was then rebased over #1428 (the 64-bit lane, off by
default), which edits the same function; nothing was re-measured after it, and a pinned bench-host
read of the merged tree is owed (§5). Records and scripts:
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
