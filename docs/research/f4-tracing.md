# Learn/apply tracing for conventional F4: does a trace transfer? (#1190, laptop stage)

**Verdict:** pending. Trace replay transferred on the tested same-shaped systems. The end-to-end repeated-solve comparison remains open.

**Measured at:** `cdabb83e` (`examples/f4_trace_study.rs --seeds=30`, binary sha256 prefix
`7bef87acdd1e20eb`), 2026-11-27, on a 14-core macOS/arm64 laptop. The release profile with thin LTO
and 16 codegen units (`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`). Every
figure is a deterministic count, and nothing is timed. The counts do not depend on the machine or the
profile. §4 (the apply prototype) has its own commit and includes labelled unpinned clocks;
§4.4 (the matrix check) was measured at `87f3c12e` against `1e45bd1e`.

**Status:** traces transfer. Over primes of 2³¹ − 1 the learned trace replays exactly on **660 of
660** same-shaped instances, across dense MQ, Katsura, Eco and Cyclic. The rows a replay would skip
carry **80–98 %** of the pair-row elimination products on every family except small dense MQ, where
they carry 10–40 %. **No divergence was silent** in 1,080 comparisons. Over small primes the
divergences are accidental coefficient cancellations, and nearly all of them are harmless to a
replay that keeps the learned rows (§3). The apply prototype (§4) replays 1,061 of 1,080 instances and
falls back on the other 19. Its result is not exact by construction, so it is checked before it is
returned. Item 4, the one-worker learn + N applies against N full solves, is not done.

## 1. The trace

`zeebra::grobner::f4::tracing` (new) records a trace from conventional F4 through the existing
`BatchObserver` hook, so it describes the live path. `F4Options::default()` and grevlex are used.
Each round stores:

- the basis size at the start of the round, and the selected pairs (`CriticalPair`: lcm, both
  indices) after the pair criteria;
- the matrix columns (monomials, descending);
- every row's origin (multiplier, basis index, reducer or pair component);
- every row's **fate** under a reference *reducers-first* forward elimination. Reducer rows are the
  pivots they already are. Pair rows are reduced in matrix order against those pivots and against
  earlier pair rows. A pair row ends **zero** or as a **pivot** at a column, and that pivot is *new*
  when the column is not the leading monomial of any row in the round;
- the coefficient products each pair row spent, counted as pivot-row entries per subtraction. This
  is the same unit as the engine's discovery counters.

The recorder checks every round against F4: the round's new pivots must equal what the basis grew
by before the next round. A drift between the model and the engine therefore panics and cannot
pass silently. The engine's own kernels may order rows differently. That changes *which* rows end
zero, but not how many.

`compare(learned, observed)` walks the two traces and stops at the first round that differs. It
classifies that round as follows:

| Divergence | Meaning | Would a replay notice? |
|---|---|---|
| `Pairs` | Different pairs were selected: the leading monomials already differ | yes |
| `Support` | Columns or rows the learned trace lacks: a term appeared | yes, a term has no reducer |
| `SupportShrank` | Columns and rows are a strict subset of the learned ones: terms cancelled | yes; a replay that builds the learned rows carries them as zero columns |
| `Reordered` | The same columns and rows in another order | yes; harmless if the replay keeps the learned order |
| `KeptRow` | Same matrix, but a row the trace kept ends zero or at another pivot | yes, a pivot vanishes or moves |
| `SkippedRow` | Every kept row ends as learned, but a row the trace saw vanish is nonzero | **no: silent**, and an element would be missed |
| `Length` | One run has more rounds | yes |

## 2. Transfer table

The trace is learned on seed 0 and compared with seeds 1–30. There are two variants.
`coefficients` redraws every coefficient on the template's support. `constants` keeps the seed-0
coefficients and redraws only the constants. For dense MQ, `constants` plants a fresh point: the
analogue of a new guessed value or CICO target. Dense MQ is #945's shape: 2n quadratics with every
monomial of degree ≤ 2, planted. "Zero rows" is the share of pair rows that end zero. "Zero-row
products" is their share of the pair-row products, which is the elimination work a replay skips.

| family | p | variant | transfers | first divergence | median matched rounds | rounds | pair rows | zero rows | pair-row products | zero-row products |
|---|---:|---|---:|---|---:|---:|---:|---:|---:|---:|
| dense-mq-6 | 2147483647 | coefficients | 30/30 | — | — | 4 | 129 | 26.4% | 24667 | 10.6% |
| dense-mq-6 | 2147483647 | constants | 30/30 | — | — | 4 | 129 | 26.4% | 24667 | 10.6% |
| katsura-6 | 2147483647 | coefficients | 30/30 | — | — | 6 | 117 | 41.9% | 66972 | 93.0% |
| katsura-6 | 2147483647 | constants | 30/30 | — | — | 6 | 117 | 41.9% | 66972 | 93.0% |
| dense-mq-8 | 2147483647 | coefficients | 30/30 | — | — | 5 | 313 | 30.7% | 256560 | 40.2% |
| dense-mq-8 | 2147483647 | constants | 30/30 | — | — | 5 | 313 | 30.7% | 256560 | 40.2% |
| dense-mq-9 | 2147483647 | coefficients | 30/30 | — | — | 6 | 966 | 47.3% | 3498716 | 87.8% |
| dense-mq-9 | 2147483647 | constants | 30/30 | — | — | 6 | 966 | 47.3% | 3498716 | 87.8% |
| dense-mq-10 | 2147483647 | coefficients | 30/30 | — | — | 6 | 1255 | 45.8% | 12047732 | 87.1% |
| dense-mq-10 | 2147483647 | constants | 30/30 | — | — | 6 | 1255 | 45.8% | 12047732 | 87.1% |
| dense-mq-8 | 65537 | coefficients | 30/30 | — | — | 5 | 313 | 30.7% | 256560 | 40.2% |
| dense-mq-8 | 65537 | constants | 30/30 | — | — | 5 | 313 | 30.7% | 256560 | 40.2% |
| dense-mq-9 | 65537 | coefficients | 30/30 | — | — | 6 | 966 | 47.3% | 3498573 | 87.8% |
| dense-mq-9 | 65537 | constants | 30/30 | — | — | 6 | 966 | 47.3% | 3498573 | 87.8% |
| dense-mq-8 | 541 | coefficients | 21/30 | kept-row 6, reordered 3 | 1 | 5 | 313 | 30.7% | 255228 | 40.2% |
| dense-mq-8 | 541 | constants | 29/30 | kept-row 1 | 2 | 5 | 313 | 30.7% | 255228 | 40.2% |
| katsura-8 | 2147483647 | coefficients | 30/30 | — | — | 8 | 542 | 50.6% | 4458805 | 96.1% |
| katsura-8 | 2147483647 | constants | 30/30 | — | — | 8 | 542 | 50.6% | 4458805 | 96.1% |
| katsura-8 | 65537 | coefficients | 30/30 | — | — | 8 | 542 | 50.6% | 4458611 | 96.1% |
| katsura-8 | 65537 | constants | 29/30 | reordered 1 | 3 | 8 | 542 | 50.6% | 4458611 | 96.1% |
| katsura-8 | 541 | coefficients | 0/30 | kept-row 4, reordered 26 | 4 | 8 | 542 | 50.6% | 4445094 | 96.1% |
| katsura-8 | 541 | constants | 0/30 | reordered 30 | 6 | 8 | 542 | 50.6% | 4445094 | 96.1% |
| katsura-10 | 2147483647 | coefficients | 30/30 | — | — | 10 | 2422 | 56.1% | 302027693 | 97.2% |
| katsura-10 | 2147483647 | constants | 30/30 | — | — | 10 | 2422 | 56.1% | 302027693 | 97.2% |
| eco-9 | 2147483647 | coefficients | 30/30 | — | — | 16 | 1442 | 42.9% | 9113453 | 97.6% |
| eco-9 | 2147483647 | constants | 30/30 | — | — | 16 | 1442 | 42.9% | 9113453 | 97.6% |
| eco-11 | 2147483647 | coefficients | 30/30 | — | — | 19 | 6255 | 47.2% | 929937457 | 98.1% |
| eco-11 | 2147483647 | constants | 30/30 | — | — | 19 | 6255 | 47.2% | 929937457 | 98.1% |
| eco-9 | 65537 | coefficients | 0/30 | reordered 30 | 13 | 16 | 1442 | 42.9% | 9111650 | 97.6% |
| eco-9 | 65537 | constants | 0/30 | reordered 30 | 13 | 16 | 1442 | 42.9% | 9111650 | 97.6% |
| eco-9 | 541 | coefficients | 0/30 | kept-row 3, reordered 24, support-shrank 3 | 9 | 16 | 1442 | 42.9% | 9090634 | 97.6% |
| eco-9 | 541 | constants | 0/30 | kept-row 1, reordered 26, support-shrank 3 | 11 | 16 | 1442 | 42.9% | 9090634 | 97.6% |
| cyclic-6 | 2147483647 | coefficients | 30/30 | — | — | 17 | 707 | 42.1% | 551867 | 80.2% |
| cyclic-6 | 2147483647 | constants | 30/30 | — | — | 17 | 707 | 42.1% | 551867 | 80.2% |
| cyclic-7 | 2147483647 | coefficients | 30/30 | — | — | 26 | 4537 | 46.5% | 93873678 | 84.4% |
| cyclic-7 | 2147483647 | constants | 30/30 | — | — | 26 | 4537 | 46.5% | 93873678 | 84.4% |

All 1,080 comparisons in total: 889 transfer exactly, 0 are silent, and 191 diverge detectably. Every
divergence is over p = 541 or 65537.

## 3. Reading

- **Large primes: the trace is a property of the shape.** At 2³¹ − 1 every family transfers on
  every seed. That includes Cyclic-7, a 26-round run, and both variants. The counts of rounds, pair
  rows and zero rows are identical across instances, as genericity predicts.
- **Small primes: the divergences are cancellations.** `Reordered` dominates. In the one case
  inspected (eco-9 over 65537, seed 1, round 13), the column set is unchanged and one reducer is
  emitted one position earlier. A basis element lost a term to an accidental zero coefficient, which
  changes the order in which symbolic preprocessing discovers monomials, but not the closure. The
  chance of this grows with the number of coefficients produced divided by p. That is why eco-9
  diverges at round 13 over 65537 but never over 2³¹ − 1. A replay that builds the learned rows in
  the learned order, with a zero coefficient where a term cancelled, is unaffected by `Reordered` and
  `SupportShrank`. Whether it then stays exact is what the apply prototype has to check.
- **`KeptRow` is the one real departure, and it is detectable.** It appears only at p = 541: 15 of
  180 comparisons there. A kept row vanished or its pivot moved, which a replay sees as a missing
  pivot.
- **Silent failure was not observed.** `SkippedRow` needs a row that vanished in the learned run to
  survive in another run whose kept rows all behave identically. In this model that means the
  learned instance was the degenerate one. 0 of 1,080. This is not a bound. The guarantee question
  stays as the issue states it: detect-and-fall-back covers every class above except `SkippedRow`,
  so an apply mode needs either an exactness check on its result or the label of a non-default mode
  (#1184).
- **What a replay skips.** On Katsura, Eco and Cyclic, 42–56 % of the pair rows end zero, and they
  carry 80–98 % of the pair-row products, because a row that ends zero is reduced all the way down.
  This matches the ≈ 93 % that `docs/research/m33-grobx-attribution.md` §3 reports for conventional
  F4. On dense MQ the share rises with n: 10.6 % at n = 6, 40 % at n = 8, 87–88 % at n = 9–10.
  A replay also skips pair selection and symbolic preprocessing, which this study does not count.
  It still pays for building the reducer rows; dropping the reducers that only zero rows use is a
  further saving, not counted here.

## 4. The apply prototype (item 3)

**Measured at:** `953fa811`, tag `measured/1190-trace-apply`, 2026-12-02, same laptop and profile as
the header, `--features research-work` for the counts (binary sha256 prefix `110888aa3b66f055`).

`grobner::ReplayTrace` is opt-in: no existing entry point uses it. `learn` runs F4 and keeps each
round's columns and kept rows. `apply` builds the kept rows on another instance, in the learned
order, finds their pivots, fully reduces the new elements as the engine does, and interreduces at
the end. A reducer is built when a kept row first reaches it. Rounds that added no element are
skipped whole. The trace holds no coefficient, so it also applies over another prime.

### 4.1 What a replay guarantees

1. **Containment, always.** Every element is a combination of monomial multiples of the generators,
   so it lies in their ideal. The output is also interreduced.
2. **Nothing more follows from the pivot checks.** A skipped row may be nonzero here. The smallest
   example, kept as a test: in `{x² + a, xy + y}` the only S-polynomial is `(a + 1)y`. A trace
   learned at `a = −1` skips it. At `a = 1` the replay matches every learned pivot and gives
   `{x² + 1, xy + y}`, where the reduced basis is `{x² + 1, y}`.
3. **So every finished replay is checked**, and a rejected one is discarded for a full F4 run:
   - by default with `randomized_output_check` (Theorem 7 of `false-zero-bound.md`). It tests the
     S-pairs and the generators of the finished basis. With (1), a wrong basis is accepted with
     probability at most `atom^r`. `r` is the smallest count that brings this to `2^-bound_bits`
     (32 by default), so `r` is 2 at 2³¹ − 1 and 4 at 541. The probability is over the check's seed
     and does not depend on the trace or on how the instance was chosen, provided the seed is
     independent of the instance;
   - with `F4Verification::certify`, by the exact certificate. The basis is then exact.

A replayed basis is returned as a `ProbabilisticBasis` with route `TraceReplay` and `run_bound` 1.0,
so the check alone carries the bound. A fallback's basis is a separate variant, and exact. There is
no unchecked mode.

The fallback triggers are: another order; other pair, reduction or limit options; generator leads
that differ; a term with no learned column; a kept row that vanished or whose pivot moved; a live-entry
or wall-clock limit; and a rejected check. `SupportShrank` and `Reordered` (§1) no longer stop
anything: a cancelled term is a zero in a learned column.

### 4.2 Counts

One worker, 30 seeds per row, every basis asserted equal to full F4's. "Full forward" is the learned
run's forward products. The engine's own count on one worker (`linalg::work`) equals it exactly on
every 2³¹ − 1 row. "Replay / full" is replay forward + backward over full forward + the replay's
backward. The engine's own backward pass costs a little more (last column), so the ratio is slightly
pessimistic. The check is two repetitions, four at 541. Medians over the replayed seeds. Only the
`coefficients` variant is shown. At 2³¹ − 1 `constants` has the same counts.

| family | p | replayed | rounds | rows built | full forward | forward | backward | check | replay / full | with check | engine backward |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| dense-mq-6 | 2147483647 | 30/30 | 2/4 | 92/169 | 24667 | 21967 | 4238 | 726 | 90.7% | 93.2% | 8021 |
| dense-mq-8 | 2147483647 | 30/30 | 3/5 | 264/463 | 256560 | 152926 | 50690 | 1528 | 66.3% | 66.8% | 79653 |
| dense-mq-9 | 2147483647 | 30/30 | 3/6 | 523/1245 | 3498716 | 427313 | 136451 | 2088 | 15.5% | 15.6% | 212673 |
| dense-mq-10 | 2147483647 | 30/30 | 3/6 | 694/1660 | 12047732 | 1542147 | 375504 | 2770 | 15.4% | 15.5% | 628123 |
| katsura-6 | 2147483647 | 30/30 | 5/6 | 197/468 | 66972 | 4690 | 6227 | 12808 | 14.9% | 32.4% | 7445 |
| katsura-8 | 2147483647 | 30/30 | 7/8 | 978/2733 | 4458805 | 175382 | 304989 | 261360 | 10.1% | 15.6% | 362088 |
| katsura-10 | 2147483647 | 30/30 | 9/10 | 5512/15534 | 302027693 | 8353494 | 16303921 | 4876220 | 7.7% | 9.3% | 19611398 |
| eco-9 | 2147483647 | 30/30 | 15/16 | 3956/7586 | 9113453 | 215372 | 696247 | 475088 | 9.3% | 14.1% | 815931 |
| eco-11 | 2147483647 | 30/30 | 18/19 | 35357/57724 | 929937457 | 17559613 | 60259924 | 11621376 | 7.9% | 9.0% | 73519710 |
| cyclic-6 | 2147483647 | 30/30 | 15/17 | 711/1239 | 551867 | 107917 | 36977 | 38660 | 24.6% | 31.2% | 48228 |
| cyclic-7 | 2147483647 | 30/30 | 25/26 | 6859/11126 | 93873678 | 14601844 | 6195936 | 1133870 | 20.8% | 21.9% | 7139687 |
| dense-mq-8 | 541 | 24/30 | 3/5 | 264/463 | 255228 | 152385 | 50551 | 3056 | 66.4% | 67.4% | 79009 |
| katsura-8 | 541 | 24/30 | 7/8 | 978/2733 | 4445094 | 174732 | 303933 | 521511 | 10.1% | 21.1% | 360577 |
| eco-9 | 541 | 26/30 | 15/16 | 3955/7586 | 9090634 | 214720 | 694216 | 948281 | 9.3% | 19.0% | 812835 |

- At 2³¹ − 1 and 65537, 900 of 900 instances replay (both variants). At 541, 161 of 180 do. The other
  19 all fell back on a pivot, and none reached the check with a wrong basis. Exact comparison (§2)
  called 191 of the same 1,080 divergent, so a replay is far more tolerant than trace equality.
- The check is under 4% of the replay's products on dense MQ at 2³¹ − 1. On Katsura and Eco it falls
  with size, from more than the replay itself (Katsura-6) to 15–20% (Katsura-10, Eco-11). At 541 the
  four repetitions cost more than the replay on both.
- Not counted: learning, which runs a second reference elimination on top of F4; final
  interreduction, which both sides pay; symbolic preprocessing and pair handling, which only full F4
  pays; and the replay's monomial hashing.

### 4.3 Unpinned clocks (a prior, not a result)

Same commit without `research-work`, one worker on both sides, median of 15 seeds, unpinned, with other
builds on the machine (load average 4–7). p = 2³¹ − 1, `coefficients`:

| family | full F4 ms | apply ms | of which the check |
|---|---:|---:|---:|
| dense-mq-10 | 16.1 | 3.3 | 0.1 |
| katsura-8 | 7.4 | 7.9 | 5.2 |
| katsura-10 | 309.2 | 171.5 | 110.3 |
| eco-9 | 20.4 | 17.5 | 10.1 |
| eco-11 | 1055.8 | 499.6 | 295.0 |
| cyclic-7 | 149.3 | 73.9 | 24.2 |

The time falls much less than the products do. On Katsura and Eco the check takes more than half of
the apply: it reduces through a hash map, so its products are dearer than elimination's. At p = 541,
with four repetitions, apply was slower than full F4 on Katsura-8 (12.6 against 7.7 ms) and Eco-9
(28.1 against 20.8 ms). With the default parallel options full F4 also uses its worker team, and the
replay is serial.

### 4.4 The check as one matrix (2026-12-05)

**Measured at:** `87f3c12e` (tag `measured/1190-matrix-check`) against its parent `1e45bd1e`,
unpinned, as in §4.3. Evidence: [`research/1190-output-check/`](../../research/1190-output-check/README.md).

The reducer of a monomial is the first basis element whose lead divides it. So every monomial a
repetition can reach depends only on the basis, the kept pairs and the generators, not on the
coefficients drawn. `randomized_output_check` now finds those monomials once a call, as the columns
of one matrix sorted by the order. Each repetition then reduces a dense vector over them from the
largest column down. Before, a repetition reduced through a SipHash map and a heap of monomials.
The draws, the reduction order and the early rejection are unchanged, so the report is unchanged
too. A test holds the matrix form to the heap form report for report, products included, on
exact, truncated and smaller-ideal bases, at 2³¹ − 1 and 541. All 36 rows' counts are identical
in the A/B.

Two interleaved runs on each side, `coefficients` (`tables.md` has both variants):

| family | p | full F4 ms | apply ms, before → after | check ms, before → after | check | apply |
|---|---:|---:|---:|---:|---:|---:|
| katsura-8 | 2³¹ − 1 | 7.2 | 7.7 → 4.4 | 5.2 → 1.9 | 2.67× | 1.72× |
| katsura-10 | 2³¹ − 1 | 305 | 164 → 104 | 105 → 46 | 2.30× | 1.58× |
| eco-9 | 2³¹ − 1 | 19.4 | 17.8 → 11.4 | 10.6 → 4.2 | 2.52× | 1.55× |
| eco-11 | 2³¹ − 1 | 1028 | 493 → 322 | 300 → 130 | 2.31× | 1.53× |
| cyclic-7 | 2³¹ − 1 | 143 | 74.3 → 58.8 | 26.3 → 10.2 | 2.59× | 1.26× |
| katsura-8 | 541 | 7.5 | 12.4 → 4.7 | 10.0 → 2.2 | 4.52× | 2.61× |
| eco-9 | 541 | 19.9 | 28.0 → 12.1 | 20.9 → 4.7 | 4.44× | 2.32× |

- **At 541 a replay now beats full F4**: 4.7 against 7.5 ms on Katsura-8, and 12.1 against
  19.9 ms on Eco-9. §4.3 had it slower on both. The gain is larger there because the four
  repetitions share the one symbolic pass.
- The check is still 40–44% of `apply` on Katsura-10 and Eco-11 (17% on Cyclic-7). It does
  fewer products than the replay (§4.2), so what remains is the symbolic pass and the per-column
  divisor search. Dense MQ, where the check was already under 4% of the products, does not move.
- The check also runs after Monte Carlo F4 (`f4_monte_carlo`) and on the signature engine's
  sketch route, which gain the same way. Neither was timed here.

## 5. What is not done

- **Item 4, the measurement.** One-worker learn + N applies against N full solves on dense MQ, Eco
  and one parameterized family, with bit-identical bases on every transferred instance. That
  belongs on the bench host. The counts above predict the elimination share, not the wall time.
- **The signature engine.** This trace is recorded from conventional F4 only.
- **Families that matter for AO hashes.** These include round-constant changes of an
  arithmetization-oriented permutation (Poseidon, Anemoi, Griffin) over BabyBear, KoalaBear and
  Goldilocks. The `constants` variant is the closest analogue measured here.
- ~~**A cheaper check.**~~ Done in §4.4: the matrix form is 2.3–2.8× faster at 2³¹ − 1 and
  4.4–4.5× at 541. It is still 40–44% of `apply` on the larger Katsura and Eco rows.

## Reproduce

§2:

```sh
CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
  cargo run --release --example f4_trace_study -- --seeds=30
```

§4.2, then §4.3:

```sh
export CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
cargo run --release --features research-work --example f4_trace_study -- --apply --seeds=30
cargo run --release --example f4_trace_study -- --apply --clock --seeds=15
```
