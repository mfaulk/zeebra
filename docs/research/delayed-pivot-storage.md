# Does GF(65521) need a narrower pivot lane? (#1951)

**Verdict:** rejected for the scalar path. None of the four calls reached
1.15× against stock. All three sampled kernel speedups fell below the
1.10× rejection threshold. Keep the current lane and band.

**Measured at:** `f8afbf8ade14b4db4872bb6e2b07f9f9cd0b450d` with
the private patch at `af718641` and collector at `2de6b0ff`, 2026-12-14
UTC. Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0, release without
LTO, 16 codegen units. One worker, unpinned laptop development runs.
[Reproduction](../../research/1951-lane/README.md) and
[attempts](../../research/1951-lane/runs.jsonl).

## Complete calls

All arms used the same compiled-field binary. The adaptive dispatcher
chose the signature engine throughout. Stock used its normal band rule.
Scalar disabled the band on the stock lane. Slim stored u16 pivot values
on the scalar path at GF(65521). At BabyBear the switch left the stock
lane and band intact. All 52 solves agreed on basis digests within each
input. The four GF(65521) inputs and bases matched [M38 §7](m38-g-reads.md).

Each timed attempt ran in a fresh process. Arm order rotated over three
repetitions per input. Times are medians in seconds. Ratios are medians
of paired times divided by slim time, so above one favors slim.

| Field and input | Stock / scalar / slim call (s) | Stock ÷ slim | Scalar ÷ slim | Stock ÷ slim elimination | Stock band rows |
|---|---:|---:|---:|---:|---:|
| 65521 Chandrasekhar-H 12 | 1.928 / 2.047 / 1.984 | 0.972 | 1.031 | 0.923 | 8,098 |
| 65521 Katsura-12 | 0.742 / 0.850 / 0.807 | 0.918 | 1.053 | 0.890 | 1,064 |
| 65521 dense MQ-12 | 4.091 / 4.094 / 3.949 | 1.036 | 1.037 | 1.056 | 88 |
| 65521 Noon-9 | 0.696 / 0.699 / 0.694 | 1.004 | 1.005 | 1.010 | 0 |
| BabyBear Katsura-12 | 0.760 / — / 0.750 | 1.017 | — | 1.018 | 1,064 |
| BabyBear dense MQ-12 | 4.451 / — / 4.459 | 0.998 | — | 0.999 | 88 |

For Katsura-12, disabling the band cost about 108 ms at the median.
Narrower scalar pivots recovered only about 43 ms. Dense MQ-12 used
the band on few rows and had the largest complete-call gain. Neither
BabyBear control slowed by more than 2% at the paired median.

## What changes in the kernel

For a prime p below 2¹⁶, the input residue is below p and both factors
of a multiply-add are at most p − 1. The pivot scan advances strictly
by column, so each pivot can contribute to a given cell at most once.
Even at p = 65,535 and 2³² columns,

```text
65,535 + 2^32 × 65,534² < 2^64.
```

The private lane checks the modulus at selection and the column count
when constructing the workspace or starting a forward pass. Its test
checks the bound at 2³² columns for every integer modulus from 46,338
through 65,535, and refusal beyond the column limit. Both widths match
the field workspace and accumulator tests across ten seeds and three
storage policies at GF(65521).

The existing scalar [correction check](../../src/linalg/lane.rs)
already makes the same decision using the actual matrix width. It
computes the product bound in u128 and selects the uncorrected loop.
So this experiment isolates smaller coefficient loads on that path.
Sparse indices are still u32 and cells stay u64. The [four-row band](../../src/linalg/lane/band.rs)
uses corrected arithmetic and reads u32 values, including in its NEON
kernel. A u16 band would need its own loads and widening. The prototype
uses scalar rows there. Comparing the two scalar arms separates that
change from the cost of giving up the band.

## Same-row check

Before timing whole calls, one unbanded process per GF(65521) input
captured the first four scalar workspace reductions with at least
250,000 nonzero products each. Each capture kept the target and the
actual sequence of available pivots in memory. Independent field
subtraction reproduced the output entries and product count. Both
widths then rebuilt the pivot table and matched that reference before
timing. Every timed output was checked too.

The replay ratio divides total wide time by total slim time across the
sample, with 12 reductions per width per target and alternating order.
It excludes table construction, includes result allocation, and reuses
warm pivots. These small samples do not measure a full batch. Noon-9
had no qualifying target.

| GF(65521) input | Products across four targets | Pivot bytes wide → slim | Wide ÷ slim |
|---|---:|---:|---:|
| Chandrasekhar-H 12 | 1,518,941 | 12,501,832 → 9,150,242 | 1.016 |
| Katsura-12 | 1,132,075 | 10,616,904 → 6,573,486 | 0.995 |
| Dense MQ-12 | 1,006,936 | 9,746,944 → 4,873,472 | 1.066 |

Coefficient bytes halved on every sampled target. Only the dense sample
halved the full payload because it carried no sparse indices. Even there
the reduction still reads and writes eight-byte cells. These results
leave the cost of correction inside the four-row band unmeasured.
