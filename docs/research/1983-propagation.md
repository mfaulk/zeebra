# Propagation recovers both coupled AIR traces without a fork (#1983)

**Verdict:** adopted as an opt-in search. The two chains belong to one family.
No dispatch default changes.

**Measured at:** `24755020`, Apple M4 Pro, macOS arm64, 2026-12-12.
One worker, release builds, nine calls per row. These are unpinned laptop
measurements alongside other builds. [Samples and reproduction](../../research/1983-propagation/README.md).

## From public inputs to a checked point

The initial equations bind the sixteen public words. Each assignment wakes
the equations that mention that variable. When a row has one variable left,
the search solves it and queues its consequences. If this stops, revisiting
changed rows catches terms that vanished or cancelled. On both chains the
zero-fork search recovers every trace coordinate. Each candidate satisfies
the original generators and agrees with the independent Plonky3 trace.

Median milliseconds, with the observed range for both point paths.

| BabyBear chain | Variables | Propagation including verification | grobx driver through point extraction | grobx internal solve |
|---|---:|---:|---:|---:|
| 1 | 314 | 89 (84–139) | 224 (204–284) | 81 |
| 2 | 612 | 362 (332–440) | 687 (643–744) | 284 |

The clock starts with inputs prepared for each interface. Propagation receives
expanded polynomials in memory. The grobx 0.202.1 subprocess receives the same
equations in a prepared request, computes an exact reduced lex basis, and the
[point driver](../../tools/external/point_pipeline.py) extracts its linear
coordinates. Its time includes process startup, parsing and the trace comparison.
Propagation compares to the trace after timing. Neither clock includes lowering
the AIR. The internal solve column excludes the subprocess and extraction costs.
It is faster than propagation on both rows. The point-path advantage therefore
depends on the interfaces, and these runs establish no basis speed ranking.

An earlier read at `11e97f4a` took 177 and 696 ms for propagation. Evaluation
multiplied by one at every absent variable. Skipping those products matters
here because each monomial stores all 314 or 612 exponents. The scan still
reads them all. Doubling the chain length roughly quadrupled the time, so this
is not evidence for linear scaling in the number of constraints.

## Cost when there is no first assignment

All controls are over KoalaBear. Each of nine samples times 1,000 zero-fork
attempts and one complete grevlex F4 then FGLM solve. The last column is the
largest per-attempt percentage in any paired sample. Every attempt stopped
with no fixed coordinates before building the incidence index.

| Control | Median probe (ns) | Median solve (ms) | Largest share |
|---|---:|---:|---:|
| Dense planted MQ, 6 variables, 12 equations, seed 0 | 110 | 2.489 | 0.0075% |
| Katsura, 6 variables | 34 | 2.363 | 0.0033% |
| Poseidon2 CICO, two full and two partial rounds, seed 0 | 328 | 796.512 | 0.0003% |

These rows clear the 1% control threshold. They do not bound the cost of a
search that starts propagating and stalls later or tries multiple roots.

## Importer checks

[Integration tests](../../tests/propagation.rs) pin the indicated inputs and
compare the entire result to the fixture witness. All four use zero forks.

| Fixture | Given | Recovered |
|---|---|---|
| Circom multiplier | 3 and 5 | product 15 |
| ACIR cubic | 3 | square 9 and output 35 |
| Halo2 is-zero | 7 | inverse of 7 and output 0 |
| Fibonacci AIR | 0 and 1 | four trace rows and last value 3 |

The unit tests also compare certified negatives with enumeration of all
169 points over GF(13) for pairs drawn from nine small generators at three
fork budgets. A stalled branch remains inconclusive even if its siblings die.
