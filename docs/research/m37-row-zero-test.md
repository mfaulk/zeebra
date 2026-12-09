# The sketch zero test in the signature engine: prototype and development read (#1184 item 2)

**Verdict:** rejected. The tested prototype misses the 31-bit timing gate and loses at 16 workers.

**Status:** M37 package E, the prototype, 2026-12-02. **Reject against the gate.** The mode passes
at the 64-bit prime (1.43x and 1.57x on two families, Noon-9 level) and fails at the 31-bit prime
(1.18x on one family, none at 1.20x). Every digest is equal. At 16 workers it loses on three of
four families.
**The prototype is not on `main`.** Its PR (#1493) was closed unmerged on 2026-12-02; this note and
its records are what landed. Every name below (`sig_f4_monte_carlo`, `SigF4Options::sketch_zeros`,
`m34_matrix --engine sig-mc`, `src/grobner/sigf4/sketch.rs`) exists only at the tag in the next
line. The follow-up is #1496.

**Measured at:** `76bfec67` (tag `measured/1184-row-zero-test-prototype`) for read 2 and the
16-worker read, and its parent `64255dc3` for read 1. `examples/m34_matrix.rs` built with
`--release --features research-sigf4` (Thin LTO, 16 codegen units). The branch's later commits
change no measured path: a lint rewrite of one division, one refusal, documents, and a rebase
onto #1342.

**Mode:** development. One binary per read, fresh process per attempt, `taskset` to CPU 40 (one
worker) or CPUs 32–47 (16 workers), arms interleaved with the order alternating by round, medians
of 5 rounds (3 at 16 workers). No CCD reservation; other sessions were building (1-minute load
3–15). Read the ratios, not the absolute times. Not a publication read.

**Follows:** [`m37-row-zero-test-count.md`](m37-row-zero-test-count.md), the count that earned the
prototype. **Records:** [`research/1184-row-zero-test/prototype/`](../../research/1184-row-zero-test/prototype/README.md).

## 1. The gate, stated before the read

Adopt `sig_f4_monte_carlo` as an opt-in mode if, at one worker, against the exact signature engine
in the same binary:

1. it is at least **1.20x faster** (`call_ns` medians, exact over sketch) on **two families at each
   field size** (m31 and w59), of Eco-13, Katsura-12, Chandrasekhar-H 12 and dense MQ 12;
2. **Noon-9 is no slower than 1.02x** at either field; and
3. **every digest equals** the exact arm's.

One corrective iteration at most. A failure is reported as a reject.

A pilot of one round on three rows (Chandrasekhar-H 12, Katsura-12, Noon-9) was run before this
section was written, to check that the arm completes. Its figures are in the records as
`pilot.jsonl` and are not part of the read.

## 2. The design

- **Entry point.** `grobner::sig_f4_monte_carlo` requires `SigF4Options::sketch_zeros` and returns
  a `ProbabilisticBasis` whose guarantee names `ProbabilisticRoute::Signature`. `sig_f4`,
  `sig_f4_reported`, the dispatcher and the handover refuse the option, as conventional F4's exact
  entries refuse `monte_carlo` (#1230).
- **The test** is the count's: `s` vectors kept in the annihilator of the pivots a row may use,
  brought up to date by the eager schedule, one inner product a vector before the row is reduced.
  A ruled row is settled as zero with no reduction. `s` is `SketchZeros::sketches`; by default the
  least `s` with `q^-s ≤ 2^-31`, which is 2 at 2³¹ − 1 and 1 at 2⁶⁴ − 59.
- **The bound** is a deterministic cap times one test: at most `max_failures` (2²⁰) nonzero rows
  are tested, so the call's bound is `max_failures · q^-s`, about 2⁻⁴² and 2⁻⁴⁴. Past the cap rows
  are reduced exactly. The seed is the caller's or the operating system's; batch `k` draws from a
  stream of `(seed, k)`.
- **What a false zero does.** The engine records a zero row's signature as a syzygy signature and
  prunes later pairs with it. A false zero therefore loses more than its own row: the output can
  be short of a Gröbner basis, with every element still in the ideal. The fault-injection test
  (`test_a_false_zero_loses_the_basis_and_the_checks_catch_it`) forces each nonzero row of
  Katsura-4 to zero in turn: the randomized output check rejects every changed output and the
  call returns the exact basis, and with `certify` the call fails with `CertificationFailed`.
- **Where it runs.** The serial cascade only. `parallel_cascade` is refused, so above one worker
  the arm is the parallel pre-reduction followed by the serial cascade, and the exact arm it is
  read against is the claim schedule.
- **Hooks.** The engine gains a per-call `SketchRun`, one test before `reduce_pivots`, one call for
  each new element, and a batch close. A sketched batch keeps field rows beside lane rows.

## 3. Read 1 failed, and the corrective iteration

Read 1 (`64255dc3`) failed all three field-size conditions but the digests: at m31 the best ratio
was 1.17x, Noon-9 was 0.92x at both fields, and Eco-13 was 0.67x and 0.84x.

| Fault found | Change at `76bfec67` |
|---|---|
| The column index held every reducer and read each coefficient through to its row, so a pushed change walked pivots that were not yet admitted and missed the cache on each entry | The index holds the coefficient beside the pivot and gains a pivot's entries when it is admitted |
| The gate read the batch before's products, which the sketch itself had removed, so it alternated on Eco and let four Noon-9 batches through | Open after a batch reduced in full whose zero rows cost `min_reuse · s` products an entry; close after a sketched batch that ruled nothing or cost more than its reductions |

## 4. Read 2: one worker

Ratio is exact over sketch. "Saved" is the share of the exact arm's coefficient products the
sketch arm did not spend, its own products charged; "count" is the count's net at the same `s`.

| Row | Exact s | Sketch s | Ratio | Exact MiB | Sketch MiB | Digests | Saved | Count | Batches sketched | Ruled / zero rows |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|
| eco-13@m31 | 6.50 | 10.52 | 0.62 | 394 | 428 | equal | +1.0% | +52.1% | 10 / 27 | 286 / 2036 |
| katsura-12@m31 | 1.70 | 1.72 | 0.99 | 181 | 346 | equal | +32.5% | +32.9% | 6 / 12 | 243 / 273 |
| gen-chandrasekhar-h-12@m31 | 3.34 | 2.83 | 1.18 | 352 | 557 | equal | +71.1% | +70.9% | 8 / 13 | 3796 / 4017 |
| mq-full-12-s0@m31 | 6.64 | 6.83 | 0.97 | 560 | 748 | equal | +42.1% | +42.4% | 8 / 12 | 950 / 1029 |
| noon-9@m31 | 1.19 | 1.20 | 0.99 | 257 | 258 | equal | 0.0% | −117.5% | 0 / 17 | 0 / 683 |
| eco-13@w59 | 10.44 | 12.67 | 0.82 | 416 | 419 | equal | +1.4% | +54.0% | 10 / 27 | 286 / 2036 |
| katsura-12@w59 | 2.92 | 2.47 | 1.18 | 185 | 308 | equal | +36.1% | +36.0% | 7 / 12 | 265 / 273 |
| gen-chandrasekhar-h-12@w59 | 4.64 | 3.25 | 1.43 | 355 | 498 | equal | +73.8% | +73.9% | 8 / 13 | 3796 / 4017 |
| mq-full-12-s0@w59 | 20.58 | 13.11 | 1.57 | 560 | 698 | equal | +45.8% | +46.2% | 8 / 12 | 950 / 1029 |
| noon-9@w59 | 1.09 | 1.09 | 1.00 | 258 | 258 | equal | 0.0% | −56.7% | 0 / 17 | 0 / 683 |

## 5. Verdict against the gate

| Condition | m31 | w59 |
|---|---|---|
| 1.20x on two families | **Fail**: none. Best 1.18x (Chandrasekhar-H) | Pass: Chandrasekhar-H 1.43x, dense MQ 1.57x |
| Noon-9 no slower than 1.02x | Pass: 0.99x, the exact arm 1.01x faster | Pass: 1.00x |
| Digests equal | Pass, all 50 attempts | Pass, all 50 attempts |

**Reject.** The gate needs both field sizes and m31 fails it. Two findings sit under that:

1. **The count's products were right and its wall model was not, at m31.** Katsura, Chandrasekhar-H
   and dense MQ save the counted share of products to within a point. The exact arm spends its
   products in the 31-bit lane at about 0.5 ns each; the sketch spends its own on field rows by
   scattered access, at `s = 2`. On dense MQ the sketch's 913 M products cancel the 6,080 M saved.
2. **Eco fails on the gate, not on the test.** Only 286 of 2,036 zero rows were ruled. Eco's zero
   rows cost far more than its other rows, and the reuse the lane and column-scan rules read is
   credited at the batch's mean, so a sketched batch under-reports: the sketch arm took the lane
   on 10 batches where the exact arm took it on 17, and scanned 16 where it scanned 23.

## 6. Sixteen workers

One round of 3, CPUs 32–47. The exact arm is the claim schedule; the sketch arm cannot use it.

| Row | Exact s | Sketch s | Ratio | Exact MiB | Sketch MiB | Digests | Saved | Ruled / zero rows |
|---|---:|---:|---:|---:|---:|---|---:|---:|
| eco-13@m31 | 5.01 | 4.52 | 1.11 | 431 | 709 | equal | +13.6% | 1661 / 2036 |
| katsura-12@m31 | 0.82 | 1.19 | 0.69 | 195 | 327 | equal | −1.9% | 243 / 273 |
| gen-chandrasekhar-h-12@m31 | 2.35 | 2.91 | 0.81 | 400 | 596 | equal | +6.8% | 3797 / 4017 |
| mq-full-12-s0@m31 | 3.08 | 5.38 | 0.57 | 567 | 744 | equal | −1.2% | 950 / 1029 |
| noon-9@m31 | 1.32 | 1.25 | 1.06 | 280 | 272 | equal | 0.0% | 0 / 683 |
| eco-13@w59 | 7.91 | 5.99 | 1.32 | 465 | 654 | equal | +15.4% | 1970 / 2036 |
| katsura-12@w59 | 0.98 | 1.42 | 0.69 | 194 | 311 | equal | +0.9% | 265 / 273 |
| gen-chandrasekhar-h-12@w59 | 2.65 | 3.25 | 0.81 | 405 | 544 | equal | +10.0% | 3797 / 4017 |
| mq-full-12-s0@w59 | 4.36 | 7.10 | 0.61 | 566 | 696 | equal | +2.5% | 950 / 1029 |
| noon-9@w59 | 1.29 | 1.26 | 1.02 | 279 | 276 | equal | 0.0% | 0 / 683 |

The parallel pre-reduction has already done most of a zero row's work when the serial cascade
tests it, so little is saved, and the arm gives up the claim schedule to run at all. The mode is a
one-worker mode as built.

## 7. Memory

A sketched batch holds field copies of its pivots beside the lane rows, a copy of each element,
and the column index with a coefficient an entry. Read 2's process peak rose by 123 to 205 MiB on
the three families it sketched in earnest (Katsura 1.7–1.9x, Chandrasekhar-H 1.4–1.6x, dense MQ
1.2–1.3x). Read 1's index, without coefficients, cost 0 to 117 MiB on the same rows.

## 8. Not proven

- **Eco ungated, single attempts, not a read.** With `--sketch-min-reuse 0` on read 2's binary,
  Eco-13 ruled all 2,036 zero rows: 8.10 s against the exact arm's 10.37 s at w59 (1.28x) and
  7.59 s against 7.16 s at m31 (0.94x), at a 620 MiB peak. So a gate that held Eco open would
  likely add a third passing family at w59 and none at m31. That would be a second corrective
  iteration, which the read does not allow.
- **`s = 1` at m31** was not timed. It halves the sketch's products and states a bound near 2⁻¹¹
  at the default cap, so it would need a smaller cap or the output check to mean anything.
- **A lane-form sketch kernel** (the vectors held as lane cells, changes pushed with deferred
  reduction) is what the m31 result asks for. Not built.
- **The cascade under claims.** A sketch each worker could read is a different design; nothing
  here measures it.
- **The bound** rests on `false-zero-bound.md` §8 and the count's argument. The tests check the
  mechanism on small rows and three seeds; they do not, and cannot, exhibit a false pass at 2⁻³¹.
- **Rows outside these five**, and anything at other sizes, are unread.

## 9. If a pinned read is wanted

Only the 64-bit result would merit one, and only after the Eco gate is fixed. Arms, one worker,
`--release --features research-sigf4`:

```
m34_matrix --catalog <record.json> --id <row>@w59 --workers 1 --wall-s 3600 --stages --engine sig
m34_matrix --catalog <record.json> --id <row>@w59 --workers 1 --wall-s 3600 --stages --engine sig-mc --seed 1
```

Each line is one cell's argv for `tools/bench-job`; the seed keeps the arm reproducible.
