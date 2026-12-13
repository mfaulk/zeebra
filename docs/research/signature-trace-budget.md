# What can a signature F4 trace save? (#1993)

**Verdict:** rejected. Only planted MQ-18 clears both the 30% work threshold and a cheap output check. A prototype needs two families.

**Measured at:** `571014c9` with the [#1993 counting overlay and records](../../research/1993-signature-trace/README.md),
Apple M4 Pro laptop, macOS aarch64, rustc 1.95.0, release with research-sigf4,
LTO disabled, unpinned and shared. One staged one-worker call per input. These are
development shares, unsuitable for speed claims. No trace implementation or dispatch change.

## Why the cascade is the only candidate

For [#1932](https://github.com/mfaulk/zeebra/issues/1932) the question is whether
recording one class of decisions could save at least 30% of a call on two families
**and** be cheap to validate. Even if every decision transferred and reading the
trace were free, the randomized check on three inputs would cost more than deleting
the entire serial cascade could save. The exact check also exhausted its budget
on those three. This gives a decision without guessing a transfer rate.

All rows use grevlex over 2³¹ − 1, forced signature F4, column output and stage
measurement. The [probe](../../research/1993-signature-trace/probe.rs) takes
Katsura and Eco from benchmark_systems, square dense `mq-full-12-s0` from
m33_qualify and planted `mq-dense-18-s18` (36 equations) from the corpus generator.
The four-row band is disabled so each application and row clock belongs to a single
target. Timers and pivot counters perturb this run. Results apply to this serial
schedule. A separate instrumentation check reproduced the work counts.

### Where the call goes

All columns after call are percentages of the same unchecked call. The ceilings
overlap. A subcolumn must never be added to its parent.

| Input | Call s | Symbolic | Cascade | Of call on no-rank rows | Of call on discarded elements | Final interreduction | Criteria | All pair work including selection |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Katsura-12 | 0.980 | 13.88 | 75.17 | 28.55 | 0.15 | 2.20 | 1.55 | 3.27 |
| Eco-13 | 4.153 | 10.15 | 62.55 | 34.68 | 22.21 | 4.79 | 12.86 | 18.68 |
| dense MQ-12 | 4.588 | 7.02 | 63.79 | 31.52 | 0.00 | 22.24 | 0.55 | 1.16 |
| planted MQ-18 | 12.965 | 1.55 | 94.78 | 74.41 | 20.14 | 0.01 | 1.91 | 3.05 |

1. **Symbolic rows.** Give a saved (source, multiplier) list the entire symbolic
   clock, including sorting and building the column map. A table walk would still
   need to map fresh terms, form row coefficients and detect new columns.
2. **Pivots and kept rows.** Cascade is elimination less setup and settling.
   This includes all arithmetic on retained rows. The smaller no-rank column
   times targets ending zero or singular, including their pivot lookups. It is
   the direct skip opportunity if every omitted row stays redundant. Reading
   pivot choices can save searches on other rows, but coefficients and
   multipliers must be recomputed. See the [serial loop](../../src/grobner/sigf4/engine.rs).
3. **Final signatures.** The discarded column sums the cascade clocks of
   elements outside the [minimal lead seeds](../../src/grobner/sigf4/interreduce.rs),
   matched by insertion ID. This generously credits their whole row reduction.
   Some still supply earlier pivots, rewrites, syzygies or final closure reducers.
   A final signature list alone provides no proof they can be dropped. Final
   interreduction is shown separately because even the surviving rows need reduced
   tails. Dense MQ-12 spends 22.24% there despite dropping no element.
4. **Rejected pairs.** The [criteria clock](../../src/grobner/sigf4/stages.rs)
   includes store updates and checks of accepted pairs. It misses work such as
   the coprime test outside that clock. Even allowing the whole sum of criteria,
   pair generation and selection stays below 19% on every row.

### What would actually be skipped

| Input | Batches | Targets | Promoted | Elements → kept | Pivot applications | Zero-row products / all batch products |
|---|---:|---:|---:|---:|---:|---:|
| Katsura-12 | 12 | 1,351 | 14 | 1,078 → 1,050 | 1,604,463 | 39.13% |
| Eco-13 | 27 | 5,756 | 149 | 3,720 → 1,465 | 14,412,638 | 55.93% |
| dense MQ-12 | 12 | 2,492 | 0 | 1,463 → 1,463 | 4,615,925 | 49.94% |
| planted MQ-18 | 5 | 12,204 | 0 | 2,593 → 18 | 37,339,908 | 80.35% |

The premise that little zero work survives the criteria fails here. Even where
relatively few rows vanish, a late zero can consume many products. Singular rows
accounted for zero products throughout. These denominators include input targets
and promotions, unlike the pair-only denominator of [conventional tracing](f4-tracing.md).

## Size and validity of a cascade trace

A simple flat encoding gives the following **modeled MiB**, each alternative
including the common checks once. No coefficients or allocator overhead are counted.

| Input | Common | Symbolic | Cascade | Final | Pair mask |
|---|---:|---:|---:|---:|---:|
| Katsura-12 | 0.063 | 1.827 | 6.189 | 0.115 | 0.133 |
| Eco-13 | 0.291 | 8.870 | 55.293 | 0.370 | 1.116 |
| dense MQ-12 | 0.117 | 1.241 | 17.734 | 0.189 | 0.244 |
| planted MQ-18 | 0.850 | 1.908 | 143.337 | 0.851 | 1.250 |

Common means four u32 words per batch (target count, reducer count, rank and
pivot count) and one outcome byte plus N u32 leading exponents per target, padded
for zero rows. For the cascade add a u32 list length per target and one u32 pivot
ID per successful lookup, in order, including a tag bit for a prior target versus
a reducer. Even the largest panel-wide target and reducer counts fit 31 bits.
This budgets all lists before pruning skipped rows. Keeping just the outcome
bitmap and leads and rediscovering pivots costs close to the common column.
The other alternatives add one u32 source and N u32 exponents per reducer or
final signature, or one bit per visited pair. These are payload comparisons,
excluding the instance/options header and any auxiliary dependency lists.

Reconstruct the same ordered generator supports, field, order, engine options and
batch schedule. Require identical initial leads. Regenerate the symbolic matrix
for the cascade variant. Check target identities by the same deterministic
signature ordering, including promotions. Use only strictly smaller signatures.
At each nonzero column require the next learned pivot to be eligible at that
column, and use the actual coefficient. End each batch by comparing the ordered
kept leads and rank with the record before committing results. Reject mismatched
counts, a moved or vanished pivot, an extra column, missing dependencies or a
different promotion. Never inject a learned polynomial. Every retained row must
still be a combination of the current generators.

Skipped zeros cannot be validated by the retained pivots alone. The
[conventional counterexample](f4-tracing.md#41-what-a-replay-guarantees) applies
to the inference. Interreduce, check reduced form and check the final answer.
On any divergence or rejected check abandon the speculative state and restart
ordinary signature F4 from the original input, charging wasted work and validation
to the same limits. A budget stop remains a stop if there is no room to restart.
No unchecked output is usable.

## Charge the check

| Input | Randomized s | Exact s | Exact outcome |
|---|---:|---:|---|
| Katsura-12 | 1.975 | 5.019 | stopped |
| Eco-13 | 3.490 | 5.024 | stopped |
| dense MQ-12 | 5.083 | 5.072 | stopped |
| planted MQ-18 | 0.000717 | 0.001481 | passed |

Each alternative includes materializing polynomials from column output once.
The exact certificate has a five-second budget after conversion, checked between
reductions. A stopped cost is a lower bound on completion. The randomized check
uses two repetitions as in #1190 and accepted all four engine outputs. Seed 1993
is fixed for attribution. Deployment would require independent fresh randomness,
provenance and reducedness for the [probabilistic contract](false-zero-bound.md).
Any extra validation only increases these costs.

Eco illustrates the veto. Even removing 62.55% of 4.153 s saves only about
2.60 s against 3.49 s to check. Planted MQ-18 has a linear output and can afford
either check. That leaves one family. No prototype under #1993.
