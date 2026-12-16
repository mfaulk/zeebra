# Conventional F4 trace transfer on public round models (#1990)

**Verdict:** reference. All four Poseidon2 shapes clear the product-count threshold for #1991.

AIR chain 1 transfers but misses the cost threshold. Feistel-MiMC has no elimination work to save.

**Measured at:** `cb8f3c16` for the original round models, `22eae3bc` for AIR and
`262e9bc2` for Goldilocks RP3. The storage control used `a7c470f8`.
[Protocol and records](../../research/1990-round-replay/README.md) ·
[Totals by change](../../research/1990-round-replay/tables.md).

## Transfer and cost

Learn once at seed zero. For each variation use seeds 1 through 6 and
compare every returned basis directly with a fresh conventional grevlex
solve. Compare the complete cold traces independently, since a successful
checked replay need not imply identical symbolic work. The counts below
are coefficient products. The numerator includes the output check and
any restart. The denominator counts cold forward and backward elimination.
The study does not measure elapsed time or amortize learning.

| Shape | Exact traces | Checked applies | Rounds per trace | Apply / cold | Check / apply |
|---|---:|---:|---:|---:|---:|
| Poseidon2 KoalaBear RP2 | 18/18 | 18/18 | 15 | 6.95% | 15.38% |
| Poseidon2 KoalaBear RP3 | 18/18 | 18/18 | 17 | 6.22% | 7.26% |
| Poseidon2 Goldilocks RP2 | 18/18 | 18/18 | 32 | 8.74% | 5.80% |
| Poseidon2 Goldilocks RP3 | 18/18 | 18/18 | 38 | 8.10% | 1.24% |
| Feistel-MiMC r7–9 | 36/36 | 36/36 | 0 | undefined | 100% |
| AIR chain 1 | 6/6 | 6/6 | 49 | 79.08% | 3.60% |

Across all 114 comparisons the traces matched and checked replay returned
the cold basis without fallback. Goldilocks RP3 used 1,232,051,537,712
products including checks against 15,203,250,517,902 for cold elimination.
All three changes clear the one-third threshold independently. The
[replay protocol](../../research/1990-round-replay/README.md#goldilocks-rp3)
records the memory needed to complete this panel.

Poseidon2 uses two full rounds. RP counts partial rounds. The slice arm
uses the [corpus](../../tools/permutation_corpus.py) seed to vary fixed
input coordinates. The target arm changes the final constrained output
from zero to the seed, leaving other constraints alone. The round arm
adds the seed modulo the field characteristic to every round constant
while preserving all matrices. The three arms agree to the displayed
precision for each measured shape.

On KoalaBear RP2, [the prior independent point census](koalabear-point-seeds.md)
found no base-field point at the source or at slice seeds 2–5 and one
point each at seeds 1 and 6. Both groups reproduce the full trace.
On RP3 the source has a point and seeds 1 and 4 have none, again with
full trace agreement. The observation concerns these grevlex solves only. It does not predict the
cost of extracting a point.

Feistel-MiMC uses the target and round arms. Its distinct leading cubes
already give a basis. Checking incurs 73, 84 and 95 products per apply at
seven, eight and nine rounds respectively. The [structural census](structured-multidegree-census.md)
also found empty schedules at four, six and eight rounds.

For AIR chain 1, add the seed to each of the 16 public input values.
Even removing the check leaves over three quarters of cold products,
so a cheaper check alone cannot bring AIR under one third.

## Invalidation

| Observation | Reusable structure | Cold products saved by resuming after a mismatch |
|---|---|---|
| All rounds match | Same ordered pairs, columns, symbolic rows and pivot fates throughout | No restart occurred |
| Empty trace | No round data | Zero |

No divergence or fallback kind occurred. There is no measured partial
restart saving. The records include the first differing round as the
length of the matching prefix and the cold products in that prefix.
Those products would bound the reusable work. A changed input still
requires new coefficients and a verified result, even with the same
monomial tables. See [the tracing study](f4-tracing.md) for the distinction
between trace divergence and a failed replay check.
