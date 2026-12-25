# FGLM work and route coverage at small primes (#1353)

**Verdict:** reference: a census or count, not a switch ([`m45-a-baseline.md`](m45-a-baseline.md) §4). Laptop counts and route coverage are recorded. The pinned comparison remains open.
**Status:** laptop stage complete.

The census reads the 11 zero-dimensional #1351 inputs at each of GF(32003),
GF(1073741827), and GF(2147483647). Cyclic-8 is positive-dimensional and is excluded
from conversion. The panel inputs are regenerated and checked against #1351's
normalized input digests. GF(1073741827) is the same evaluation split as in #1351.
This census supplies work counts and route coverage for issue #1353.

## Method

Tested on an M4 Pro with Rust 1.99.1, Zeebra base `ec045bdb02249f1acf1f0666809505690344369f`,
and the example changes in this patch. Each arm first computes a grevlex basis with
the signature dispatcher at one worker. The main census uses the example's
`lifted` budget to measure route coverage above the shipping dimension limit.
This raises the quotient, operator, and span limits. The recommended border
batch cap remains active. The follow-up runs the shipping budget on Noonburg.
The `probe` arm constructs all multiplication operators. For dimension `D` and
`N` variables, full density is the number of mathematical nonzeros, including
implicit unit-vector columns, divided by `N D²`. The last-operator density uses
`D²` as its denominator.

The probe takes `2D - 1` Krylov steps to collect `2D` terms and checks whether its
degree-`m` recurrence annihilates the class of 1. Closure proves that the powers
of the last variable span a subspace of dimension `m`. The input is in shape
position for that variable exactly when this verified degree is `D`. A projection
that fails the closure test leaves the shape result undetermined. The runtime
`wiedemann_products` counter includes sequence steps and products used to certify
short recurrences. The adaptive density gate uses stored **cells** plus implicit
unit columns of the last operator, compared with `D²/4`.

The three conversion arms request adaptive, classical-only, and Wiedemann-first
conversion. The Wiedemann-first request can fall back to classical. Each successful
pair of arms must agree on the canonical lex basis digest. An outer process cap
covers the whole attempt, including F4. The runner saves statuses and counters.

The extra control families use the chain `x0^6 = x1`, `x1^6 = x2`,
`x2^6 = x0 + 1`. The two non-shape controls put a separate variable `y` first
and add either `y² - 1` or `y²`. The chain eliminant in `x0` is `x0^216 - x0 - 1`.
Its only possible common root with its derivative is `-216/215`, which fails the
derivative equation in all three fields. The chain and the `y² - 1` control are
therefore radical. The `y²` control is nonradical because the class of `y` is
nonzero and nilpotent.

## Results

The [main record](../../research/1353-fglm-small-primes/census.jsonl) contains
33 panel cells and nine controls. At least two arms returned the same lex basis
digest on 39 cells. Shape was certified on 27 cells, and the last variable was
certified noncyclic on 12. The three Noon-9 cells stopped in operator construction.

- **Katsura-11/12.** Across all three fields the last operator is 25.80% and
  25.11% nonzero, respectively. Adaptive takes the classical route with
  `DenseOperator` before starting a scalar projection. Wiedemann-first reaches
  the same lex basis with one projection and 2,047 or 4,095 products, respectively.
  These are the direct comparison rows for the cost of the adaptive density gate.
- **Chandrasekhar-H 12.** Adaptive and Wiedemann-first complete in every field
  with dimension 4,096, one projection and 8,191 products. The full probe and
  classical-only arm hit the 20-million reducer-entry limit during operator
  construction. The successful conversion certifies shape and builds only the
  last operator. Its stored nonzeros plus at most 4,096 implicit unit columns
  bound that operator's density between 10.14% and 10.17%. The same reducer cap
  is tracked in [#1778](https://github.com/mfaulk/zeebra/issues/1778).

- **Cyclic-7.** In every field the full quotient has dimension 924, and the
  last variable's verified recurrence has degree 203. Its operator is only
  about 2.13% nonzero. Both scalar-enabled arms start one projection and use
  714 products before falling back to the classical walk. This is the natural
  panel row for charging a failed scalar attempt separately from the walk.

- **Noonburg.** At Noon-8 the verified recurrence degree is 104 in quotients of
  dimension 6,545 across the three fields. Adaptive and Wiedemann-first fall
  back after one projection and 359 products with lifted limits. The initial
  adaptive arm at GF(32003) hit the wall cap and its retry agreed with both
  completed routes. The additional adaptive replay at GF(1073741827) also
  agreed. At Noon-9 the 200,000-column border cap stops every lifted arm
  before a route produces a basis. The [follow-up record](../../research/1353-fglm-small-primes/noon-follow-up.jsonl)
  includes both retries and the shipping-limit runs, in which every Noonburg
  conversion arm returns `QuotientDimensionExceeded { limit: 4096 }`.
- **Controls.** The radical shape chain takes Wiedemann in one projection and
  431 products. The radical and nonradical non-shape controls both have
  dimension 432 and verified recurrence degree 216. Both scalar-enabled arms
  fall back after one projection and 1,079 products. These results hold in all
  three fields.

## Reproduction

From the repository root, run these commands with a private Cargo target directory.

```sh
CARGO_PROFILE_RELEASE_LTO=off cargo +1.99.1 build --release --example lex_pipeline --example m33_qualify
python3 research/1353-fglm-small-primes/census.py \
  --lex-pipeline "$CARGO_TARGET_DIR/release/examples/lex_pipeline" \
  --qualify "$CARGO_TARGET_DIR/release/examples/m33_qualify" \
  --seconds 120 --jobs 4 --budget lifted > census.jsonl
```

Use `--row ROW@FIELD` and `--arm ARM` to replay one cell. The shipping follow-up
uses `--budget shipping` on both Noonburg rungs across the three fields, with
`--arm adaptive --arm classical --arm wiedemann`. The retry records use the
same 120-second cap as the main census.

## Bench-host comparison

Pair stage measurements with msolve where it supports the task. The #1351
contract records an msolve sparse-FGLM characteristic ceiling of 1,515,531,529.
At GF(2147483647) the msolve eliminant cell is a refusal. For the two lower
primes the msolve eliminant task includes its rational parametrization. The
#1351 all-points comparison uses Singular because msolve returns a
parametrization in this contract. Track root finding separately from conversion.
The two historical msolve timing figures in the status guide await the reserved
comparison and milestone integration.
