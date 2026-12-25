# The accumulator kernel's per-product bookkeeping: the nonzero count carries it (#1818)

**Verdict:** rejected as a default: `uncounted_forward` stays opt-in after M45's pinned read ([`m45-s-conventional.md`](m45-s-conventional.md) §4; final table in [`m45-s-combined.md`](m45-s-combined.md) §5). Blocking row: one attempt's peak at 1.740× its pair on `mq-random-10-s3` at one worker, over the 1.25 gate (#2326). When written: The nonzero count is most of #1801's shape ratio at every field. Gating it on a bound keeps every statistic and is 1.15 to 1.19× at 31 and 64 bits and 1.06 to 1.08× at 4 limbs on the laptop. It ships off by default until the pinned read against M42's frozen baseline (#1804).

**Status:** attribution and the change done on the laptop, 2026-12-10. The change is in
`src/linalg/dense/accumulator.rs` behind `F4Reduction::uncounted_forward`, **off at every preset**
(§4a). It leaves every row, row capacity and `EliminationStatistics` field unchanged. It still
changes the timing of the conventional route's forward pass, and M42 package A (#1804) has not
frozen its baseline, so it is not a default until the pinned read is taken against that baseline.

**Measured at:** `cc1fb5dc` (the attribution, and the "before" binary) and `b0a9cd30` (the "after"
binary), tagged `measured/1818-attribution` and `measured/1818-gate`. Apple M4 Pro laptop, rustc
1.95.0, the crate's `release` profile with thin LTO and 16 codegen units. **Unpinned, with other
sessions building (load 4 to 11): every duration is a development figure.** The counts are exact.
Records: [`research/1818-accumulator-bookkeeping/`](../../research/1818-accumulator-bookkeeping/README.md).

## 1. The question

[`bn254-reduction-count.md`](bn254-reduction-count.md) §4 found that #1801's shape control, the
conventional forward pass written lean, was 1.12 to 1.20× the shipped `Backend::Adaptive` kernel
over BN254 Fr and BLS12-381 Fr. The control drops four things the shipped
`DenseAccumulator::subtract_scaled` loop does:

- **count**: two zero tests and two counter updates per product, to keep the row's nonzero count,
  which the forward pass reads after every application for `peak_nonzeros` and the budget;
- **split**: pivots read as a `u32` column array and a value array, not `(usize, F)` entries;
- **lead**: the product on a pivot's lead, whose result is known to be zero;
- **norm**: `normalize` scaling a new pivot's whole span, zeros included, before the gather.

## 2. The instrument

`examples/accumulator_bookkeeping.rs` (`# Owner: #1818`) runs conventional F4 at one worker and
replays the forward pass on every batch, as #1801's instrument does, with a driver generic over the
field. Its arms are one kernel with four switches: mask 0 replicates the shipped loop and mask 15
is #1801's control. Every arm is held to the library's rows entry for entry, and an arm that keeps
the count to its `peak_nonzeros` and `row_operations`; the tests run all sixteen masks over a
31-bit, a 64-bit and a 4-limb field. The library and ten arms rotate their order every repetition.

## 3. Which item carries the ratio

Ratios of summed best-of-repetition times, one process each (`cc1fb5dc`). "Alone" is the replica's
time over the replica with that item dropped; "restored" is the control with that item put back
over the control.

| Row, field | Library ÷ replica | Replica ÷ control | Alone: count | split | lead | norm | Restored: count | split | lead | norm |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `mq-dense-12`, 2^31 − 1 | 0.99 | 1.23 | **1.14** | 1.00 | 1.00 | 0.99 | **1.23** | 1.06 | 1.01 | 1.01 |
| Katsura-9, 2^31 − 1 | 0.92 | 1.36 | **1.16** | 1.05 | 1.07 | 1.05 | **1.25** | 1.10 | 1.02 | 1.07 |
| `mq-dense-12`, Goldilocks | 1.17 | 0.98 | 1.03 | 0.84 | 0.79 | 0.87 | **1.26** | 1.11 | 1.00 | 0.92 |
| Katsura-9, Goldilocks | 0.98 | 1.21 | **1.22** | 1.00 | 1.01 | 0.99 | **1.17** | 1.01 | 1.00 | 0.95 |
| `mq-dense-12`, BN254 Fr | 1.07 | 1.07 | **1.05** | 1.02 | 1.01 | 1.01 | **1.04** | 1.00 | 1.00 | 1.00 |
| Katsura-9, BN254 Fr | 1.07 | 1.07 | **1.05** | 1.02 | 1.02 | 1.01 | **1.04** | 1.01 | 1.01 | 1.01 |
| `mq-dense-12`, BLS12-381 Fr | 1.09 | 1.06 | **1.05** | 0.99 | 0.99 | 0.98 | **1.07** | 1.01 | 1.00 | 1.02 |
| Katsura-9, BLS12-381 Fr | 1.09 | 1.06 | **1.04** | 0.99 | 0.99 | 0.98 | **1.06** | 1.01 | 1.01 | 1.01 |

The `mq-dense-12` Goldilocks line is noise: its replica and control swapped order and every arm
moved by 20%. The rest agree.

- **The count is the item.** Alone it is 1.14 to 1.22× at 31 and 64 bits and 1.04 to 1.05× at
  four limbs, and restoring it to the control costs as much. At four limbs a product is about
  20 ns and two zero tests are a small share of it; at 31 bits they are a large one.
- **The split layout** is up to 1.10× restored on Katsura at 31 bits, where a `(usize, u32)` entry
  is 16 bytes against 8, and within noise at four limbs, where it is 40 against 36. Adopting it
  means a second copy of every pivot or a new row type; it is not taken here.
- **The lead and the sparse normalize** are within noise except on Katsura at 31 bits, whose
  pivots are short. A lead is one product per application, about 1 in 140 on these rows; the
  normalize scales 226,860 cells where 128,023 are nonzero, against 77.8 M products.
- **The library is 1.07 to 1.09× its own replica at four limbs**, on identical bookkeeping. So
  about half of #1801's 1.12 to 1.20 at four limbs is not among the four items: it is in the
  library loop's structure (the `PivotIndex`, rows taken out and put back, the walk through
  `leading_column`). That is not attributed further here.

## 4. The change

The count has three readers in the forward pass: the walk's stop (`leading_column` returns `None`
at zero), `peak_nonzeros` after every application, and the budget. The issue's step 3, sampling
at row boundaries as the lanes do, would change `peak_nonzeros`, so it is not what is built.

Instead each application asks whether it *can* move the peak. After clearing the lead, the row's
nonzeros are at most

```text
bound' = min(bound + pivot.nonzeros() − 2, tail' − lead − 1)
```

(the lead leaves, the pivot adds at most its other entries, and every one lies right of the lead
and left of the new tail). If `resident + bound' ≤ peak`, the live count cannot pass the peak, and
since the peak never exceeds the budget (every caller checks the input, and every later peak
passed the check), neither statistic nor the budget can move. That application runs with no zero
tests. When the bound stops proving it, the row is recounted once over its span and the counted
loop resumes. The walk stops at the tail instead of at a zero count. The lead is cleared, not
multiplied, on every application. With `research-work` the gate is off, since its density trace
reads the count on every application.

The gate's replay in the instrument, exact counts, identical at both commits:

| Row | Applications uncounted | Products uncounted | Recounts | Cells recounted | Products |
|---|---:|---:|---:|---:|---:|
| `mq-dense-12` | 95.1% | 93.6% | 3,168 | 1.38 M | 77.8 M |
| Katsura-9 | 98.4% | 94.3% | 31,650 | 85.9 M | 465.8 M |

The counts depend on the supports, not the field, so they are the same at every field.

**Equality.** `test_forward_matches_the_reference_*` hold the new loop to the previous one, kept
in the tests on the accumulator's public steps, over 2^31 − 1, Goldilocks, BN254 Fr and GF(13):
160 random matrices with an upper block, rank defects and cancellations, comparing every row, every
row's capacity, every `EliminationStatistics` field, and the result at every budget from the
input's size to the peak. Each test asserts that both the uncounted path and a mid-row recount
ran. The instrument also asserts, on every batch, that the gate's bound held and its peak is the
library's.

## 4a. The switch

`F4Reduction::uncounted_forward`, off at `baseline()`, `recommended()` and `conventional()`. It
lives in `F4Reduction` because that group already chooses the forward pass's kernel
(`elimination: Backend`) and holds the other exact, work-only research switches of the same pass
(`promote_first`, `tail_only_interreduction`). `F4Lanes` was the other candidate, but it chooses
lanes, a separate kernel with its own pivot layout, which this is not. Only the serial
structured forward pass reads it: `eliminate_to_in` passes it to the crate-internal
`reduce_rows_against_pivots_tuned` and `row_echelon_tuned`. The public `reduce_rows_against_pivots_with`
and `row_echelon_with`, the worker passes, the lanes and the other accumulator callers all run
with it off.

With the switch off, `eliminate_from` is main's loop verbatim. The new loop is a separate
function, `eliminate_from_uncounted`, reached only through the switch.
`test_the_switch_off_path_is_the_old_loop` holds the off path to the reference and asserts that
the uncounted path never ran. The oracle tests of §4 run with the switch on, and
`test_uncounted_forward_changes_no_batch_and_no_statistic` holds complete F4 with it on to F4
with it off, batch by batch: candidates, `EliminationStatistics` and the basis, over 2^31 − 1,
Goldilocks and BN254 Fr.

The figures of §5 were taken at `b0a9cd30`, where the gate ran unconditionally in the library's
forward pass. Since the switch, the instrument's library arm calls `reduce_rows_against_pivots_with`,
which runs with the switch off. A read of the switch is now complete F4 (or one batch through
`reduce_batch`) with `uncounted_forward` on against off.

## 5. Before and after

The library's forward pass (`reduce_rows_against_pivots_with(Backend::Adaptive, ..)`) summed over
batches, best of five repetitions (three at four limbs) and the better of two runs per binary,
the binaries alternated in two rounds. "Within-run" is the library's time over the replica arm in
the same process, before over after: the replica is the same code in both binaries, so it cancels
the load.

| Row, field | Before (ms) | After (ms) | **Before ÷ after** | Within-run | Before ÷ control | After ÷ control |
|---|---:|---:|---:|---:|---:|---:|
| `mq-dense-12`, 2^31 − 1 | 67 | 57 | **1.18** | 1.20 | 1.22 | 1.02 |
| Katsura-9, 2^31 − 1 | 392 | 341 | **1.15** | 1.17 | 1.18 | 1.05 |
| `mq-dense-12`, Goldilocks | 91 | 77 | **1.18** | 1.20 | 1.17 | 1.00 |
| Katsura-9, Goldilocks | 551 | 464 | **1.19** | 1.22 | 1.22 | 1.00 |
| `mq-dense-12`, BN254 Fr | 1,365 | 1,280 | **1.07** | 1.07 | 1.08 | 1.07 |
| Katsura-9, BN254 Fr | 8,139 | 7,665 | **1.06** | 1.07 | 1.14 | 1.07 |
| `mq-dense-12`, BLS12-381 Fr | 1,348 | 1,249 | **1.08** | 1.07 | 1.15 | 1.08 |
| Katsura-9, BLS12-381 Fr | 8,072 | 7,526 | **1.07** | 1.06 | 1.15 | 1.07 |

- At 31 and 64 bits the library now runs at the control's speed, 1.00 to 1.05: the gate recovers
  the count's share and the lead's, and the split layout is what is left on Katsura at 31 bits.
- At four limbs it is 1.06 to 1.08× faster and still 1.07× the control: that remainder is the
  library-against-replica gap of §3, not bookkeeping.
- **Against the go rule** (1.05× at matrix level on two families, pinned, statistics unchanged):
  every row clears 1.05 on the laptop, with the statistics unchanged by construction and by test,
  but the read is unpinned. What remains is the pinned bench-host read, taken against #1804's
  frozen Z0 with the switch on and off, and only then a change of default.

## 6. What this does not show

- **x86-64.** All of this is aarch64; #1801's figures were x86-64. The count's share depends on
  how the zero tests schedule beside the product.
- **The default graded route.** The signature engine's reducer already has the lean shape
  (`bn254-reduction-count.md` §5). The kernel here is `Backend::Adaptive`'s, which conventional
  F4's forward pass and `row_echelon_with` use.
- **Other callers of the accumulator.** `sweep`, `sweep_with_peak` and the sweep of
  `sweep_rows_against_pivots` still call `subtract_scaled`, which still counts; so do the
  concurrent and band paths.
- **A complete solve.** Forward elimination was 95% of Katsura-9 at one worker on the conventional
  route; no call was timed here.
