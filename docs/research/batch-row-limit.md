# A batch limit by matrix rows or fill, counted (#1458)

**Verdict:** reference: a census or count, not a switch ([`m45-a-baseline.md`](m45-a-baseline.md) §4). The count gate warrants timing the tight limits before considering a library option.

**Status:** Counted. The gate (one setting cuts products by at least 10% on two families, with no
row above 1.02x) is met, but only by limits small enough that most batches hold one or two pairs.
Those rebuild the reducer closure per pair: 70 to 500 times the plain run's reducer rows, which a
product count does not charge for. Go for a timed read on the bench host, no-go for a library
option on these counts.
**Measured at:** `85c3c493` (this branch's example commit on `f2ca942e`, rebased unchanged as
`b279df94`; a Katsura-8 smoke gives the same counts there), `cargo build --release --example batch_policy_census` with thin LTO and 16
codegen units, rustc 1.95.0, Apple M4 Pro laptop, one worker. Every figure is a count:
deterministic and independent of the machine (`laptop-dev`). No wall time is reported, beyond one
remark on the census's own run time (§3.1).
**Inputs:** [`batch-size-policy.md`](batch-size-policy.md) (#1420), whose §8 asked this question;
[`exact-pass-promotion.md`](exact-pass-promotion.md) (#1423) for `promote_first`.

## 1. Answer

A pair count is a poor proxy for matrix size, but so is a row or fill limit, for a reason the
sweep makes plain: **one pair's matrix is most of a batch's matrix.** At the top degrees a single
pair's reducer closure already has 20,727 rows on Chandrasekhar-H 11 (the plain run's largest
matrix has 22,397), 21,938 on Eco-12 (of 24,045) and 26,571 on Katsura-12 (of 33,897). A limit
below that takes one pair per batch at those degrees and rebuilds nearly the whole closure for
each.

So the sweep has two regimes and nothing between them:

- **Moderate** (batches within about 10x of plain): a limit near the plain run's largest matrix.
  It cuts products on Katsura-12 only (0.782x at a fill of 6 M, 0.805x at 24,000 rows), and on
  MQ-11 by 8.3% at most (fill 4 M). Never two families.
- **Degenerate** (most batches hold one or two pairs): rows 4,000, or fill up to 2 M. It cuts
  products by 14% to 37% on three families, with Chandrasekhar-H 11 within 1.016x. This regime
  meets the gate, and it costs hundreds to thousands of batches (786 to 7,372) and 10 M to 94 M
  reducer rows, where the plain run builds 50,000 to 190,000.

| Setting | Regime | MQ-11 | Eco-12 | Katsura-12 | Chandrasekhar-H 11 | Gate |
|---|---|---:|---:|---:|---:|---|
| `max_pairs_per_batch = 512` (#1420) | moderate | 0.918 | 0.962 | **0.786** | 0.985 | one family |
| rows ≤ 24,000 | moderate | 1.000 | 0.999 | **0.805** | 1.000 | one family |
| fill ≤ 6 M | moderate | 0.983 | 1.000 | **0.782** | 1.000 | one family |
| fill ≤ 4 M | moderate | 0.917 | 0.996 | not run | 0.995 | at most one |
| rows ≤ 4,000 | degenerate | **0.842** | **0.843** | **0.633** | 1.016 | **met** |
| fill ≤ 2 M | degenerate | **0.838** | **0.859** | not run | 1.005 | **met** |

Each ratio is products over the plain run's, default options. Bold is at least 10% fewer.

## 2. Method

`examples/batch_policy_census.rs` (#1420) drives the library's batch reduction from its own copy of
the pair loop, asserts that its plain arm reproduces `f4_observed` matrix for matrix, and checks
every arm's interreduced basis against the library run's digest. That method is unchanged
(`batch-size-policy.md` §2). This issue adds three arms, which change selection only:

- **`rows:R`**: a batch takes the longest prefix of the least degree's pairs, in queue order, whose
  symbolic matrix has at most `R` rows (pair rows and reducer rows together). The prefix is found
  by bisection, each probe one call of the library's `symbolic_preprocessing_seeded` under the
  run's reducer selection and pair-multiple options, bounded at `R` rows. A batch takes at least
  one pair, so a single pair over the limit is taken alone.
- **`fill:E`**: the same, bounding the symbolic matrix's nonzeros (the sum of its rows' term
  counts) at `E`.
- **`cap:P`**: the same loop with the first `P` pairs. `cap:512` reproduces the library's
  `max_pairs_per_batch = Some(512)` on all four rows: batches, reducer rows and products equal
  #1420's §4. That checks the loop where it cuts a degree, which the plain arm cannot.

For every limited batch, the example compares the probe's rows and nonzeros with the matrix the
library then builds. They match on every batch of every arm (81 arm runs).

**The basis does not change.** Every arm's digest equals the library's, as #1420 lists them, and
every arm reduces exactly the plain run's pairs on MQ-11, Katsura-12 and Chandrasekhar-H 11. On
Eco-12, where the pair set depends on when its 84 fallen elements arrive, the count moves from
7,202 to between 7,161 and 7,210.

Rows, field and order are #1420's: dense MQ-11 (`mq-full-11-s0`), Eco-12, Katsura-12 and
Chandrasekhar-H 11 at 2^31 − 1, grevlex. The plain run's largest matrix, for scale:

| Row | Batches | Reducer rows | Largest matrix: rows | Largest matrix: nonzeros |
|---|---:|---:|---:|---:|
| MQ-11 | 12 | 49,833 | 8,904 | 6,739,349 |
| Eco-12 | 23 | 149,040 | 24,045 | 4,132,831 |
| Katsura-12 | 12 | 186,786 | 33,897 | 10,449,583 |
| Chandrasekhar-H 11 | 11 | 118,268 | 22,397 | 5,063,082 |

## 3. The sweep

Each cell is the ratio of products to the plain run's, then (batches; reducer rows).

### 3.1 Default options

| Limit | MQ-11 | Eco-12 | Katsura-12 | Chandrasekhar-H 11 |
|---|---|---|---|---|
| rows 4,000 | 0.842 (3,335; 14.8 M) | 0.843 (3,842; 34.5 M) | 0.633 (7,372; 94.0 M) | 1.016 (2,505; 15.2 M) |
| rows 8,000 | 0.977 (14; 63,543) | 0.834 (2,098; 22.2 M) | not run | 1.010 (1,006; 9.6 M) |
| rows 12,000 | 1.000 (12; 49,833) | 0.884 (807; 10.3 M) | not run | 1.004 (403; 5.2 M) |
| rows 16,000 | 1.000 (12; 49,833) | 0.966 (77; 1.0 M) | 0.653 (2,442; 44.0 M) | 0.997 (121; 1.9 M) |
| rows 24,000 | 1.000 (12; 49,833) | 0.999 (24; 169,221) | 0.805 (76; 1.7 M) | 1.000 (11; 118,268) |
| rows 32,000 | — | — | 0.985 (13; 216,399) | — |
| fill 0.5 M | 0.841 (6,541; 21.9 M) | 0.835 (3,985; 35.0 M) | not run | 0.989 (2,648; 14.9 M) |
| fill 1 M | 0.831 (5,971; 20.9 M) | 0.833 (2,967; 28.7 M) | not run | 1.014 (1,339; 10.9 M) |
| fill 2 M | 0.838 (4,826; 18.2 M) | 0.859 (786; 10.0 M) | not run | 1.005 (426; 5.0 M) |
| fill 3 M | 0.856 (2,935; 12.2 M) | 0.972 (30; 295,852) | not run | 0.997 (95; 1.4 M) |
| fill 4 M | 0.917 (48; 271,279) | 0.996 (25; 190,818) | not run | 0.995 (20; 274,910) |
| fill 6 M | 0.983 (14; 63,954) | 1.000 (23; 149,040) | 0.782 (124; 2.5 M) | 1.000 (11; 118,268) |
| fill 8 M | — | — | 0.907 (21; 416,295) | — |

A dash is a limit above that row's largest matrix, where the arm is the plain run. "Not run" is a
Katsura-12 arm in the degenerate regime: rows 4,000 took about 60 times as long as the plain run
in this census, most of it the census's own replay of every built row, so the other degenerate
arms were stopped. Rows 4,000 and 16,000 bracket them.

### 3.2 With `promote_first`

The ratio is over the plain run under `promote_first`. Batches and reducer rows are the same as in
§3.1: `promote_first` reorders rows within a matrix, not pairs between batches.

| Limit | MQ-11 | Eco-12 | Katsura-12 | Chandrasekhar-H 11 |
|---|---:|---:|---:|---:|
| rows 4,000 | 0.910 | **0.874** | not run | 1.016 |
| rows 8,000 | 0.991 | **0.857** | not run | 1.010 |
| rows 12,000 | 1.000 | 0.921 | not run | 1.004 |
| rows 16,000 | 1.000 | 0.965 | **0.775** | 0.997 |
| rows 24,000 | 1.000 | 1.000 | **0.861** | 1.000 |
| rows 32,000 | — | — | 0.989 | — |
| fill 0.5 M | 0.922 | **0.867** | not run | 0.989 |
| fill 1 M | 0.910 | **0.861** | not run | 1.014 |
| fill 2 M | 0.910 | **0.887** | not run | 1.005 |
| fill 3 M | 0.916 | 0.965 | not run | 0.997 |
| fill 4 M | 0.949 | 0.997 | not run | 0.995 |
| fill 6 M | 0.993 | 1.000 | **0.822** | 1.000 |
| fill 8 M | — | — | 0.920 | — |

`promote_first` already takes part of what smaller matrices give, as #1420 found for the cap: MQ-11
gets at most 9.0% fewer in the degenerate regime, just under the bar. Under `promote_first`
the gate is met only if Katsura-12 is, in a degenerate arm that was not run; its rows-16,000 arm
(0.775x) suggests it would be.

## 4. Why smaller matrices cost fewer products here

The arms reduce the same pairs and reach the same basis, so the saving is in elimination order, as
#1420 found for the cap. A batch of one pair is close to Buchberger's algorithm with F4's reducer
rows: each new element is a pivot before the next pair is reduced, and the forward pass never
carries fill-in from a sibling pair row it did not need. Nothing here isolates which of the two
does the work.

What a product count leaves out is the matrix the batch rebuilds. Every one-pair batch builds
nearly the whole reducer closure of its degree again, so the reducer rows multiply: at rows 4,000,
by 297 on MQ-11, 231 on Eco-12, 503 on Katsura-12 and 129 on Chandrasekhar-H 11. A reducer row is
a shifted copy of a basis element, found by symbolic preprocessing and scattered by matrix
construction, neither of which counts a product. At the plain run's average row length, the
built reducer entries outnumber the products saved:

| Row, rows 4,000 | Reducer rows | Plain terms per row | Reducer entries, about | Products saved |
|---|---:|---:|---:|---:|
| MQ-11 | 14.8 M | 607 | 9.0 G | 3.2 G |
| Eco-12 | 34.5 M | 167 | 5.7 G | 0.9 G |
| Katsura-12 | 94.0 M | 270 | 25.4 G | 15.1 G |

An entry written costs less than a product, so this does not settle the sign. It does say the
saving is not free, and a wall read is the only thing that can settle it.

## 5. Verdict

| Limit | Best setting | Families at ≥ 10% | Worst row | Gate | Decision |
|---|---|---|---:|---|---|
| Rows | 4,000 | MQ-11, Eco-12, Katsura-12 | 1.016 | met | **timed read only** |
| Fill | 2 M | MQ-11, Eco-12 (Katsura-12 not run) | 1.005 | met | **timed read only** |
| Rows or fill, moderate | rows 24,000; fill 6 M | Katsura-12 | 1.000 | not met | reject |

The gate is met, so the decision is go, but for a wall read, not for a shipped option. Every
setting that meets it does so by taking one or two pairs per batch, which multiplies the built
reducer rows by 70 to 500. No moderate setting, one that keeps batches within ten times plain, cuts
products by 10% on more than Katsura-12. The issue's hope, a matrix-size limit that gets the cap's
Katsura-12 saving without a row-specific constant, is not what the counts show: the limits that
help Katsura-12 in the moderate regime (rows 24,000, fill 6 M) sit at that row's own matrix size
and do nothing on the others.

**What a library option would look like**, if the wall read on the bench host favours it:

- `F4Options::max_batch_rows: Option<usize>` (or a `BatchLimit { Pairs(usize), Rows(usize),
  Fill(usize) }` beside `max_pairs_per_batch`), applied in `PairQueue` selection after the
  selection criteria, as this example applies it before them: on these rows they remove nothing.
- The prefix from the symbolic closure itself, grown a pair at a time, rather than by bisection.
  The closure is monotone in the pairs except where a pair's lcm replaces a reducer row, and an
  incremental closure costs one preprocessing per batch where bisection cost 6 to 31 probes per
  batch it cut (about 10 in the degenerate regime).
- At least one pair per batch, so an over-limit pair cannot stall the run.

The wall read does not need that option first. In the degenerate regime most batches hold one or
two pairs, so `max_pairs_per_batch` set to 1 or 2 is a close stand-in, and the bench host can time
it today.

## 6. Left open

- **A wall read** of `max_pairs_per_batch` 1, 2 and 512 against plain on the bench host, with the
  worker pass: the only measurement that can weigh 14 M to 94 M built reducer rows against the
  products saved.
- **Katsura-12's degenerate arms** other than rows 4,000 and 16,000, which the census replay makes
  too slow for the laptop.
- **Reusing reducer rows between batches** is what would make one-pair batches cheap. The library
  has none: `ReducerCache` only counts repeats (`CacheMode::Count`).

## 7. Reproduce

```sh
cargo build --release --example batch_policy_census
B=target/release/examples/batch_policy_census
$B --target eco12-m31 --arms rows:4000,rows:24000,fill:2000000,fill:6000000
$B --target mq11-m31 --promote-first --arms fill:4000000
$B --target katsura12-m31 --arms cap:512        # equals the library's max_pairs_per_batch = 512
```

Each line is one arm's JSON. The library line lists every plain batch's `rows:nonzeros` as
`shapes`, and each limited arm reports `cut` (batches the limit shortened), `probes` and
`estimate_mismatch` (batches whose built matrix differs from the probe; zero throughout).
