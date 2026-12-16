# Randomized point solving: an option, not the default (#1327)

**Verdict:** rejected. The randomized point pipeline misses the default-adoption gate. The opt-in path remains.

**Status:** M36 package H, laptop stage. The pipeline exists as `SolveOptions::monte_carlo`. It
is **not** made the default: on the development rows it is slower than the exact pipeline. Score P
against grobx is not read here (§5).
**Measured at:** `85930476`, `cargo build --release --features research-sigf4 --example
m34_matrix` (thin LTO), rustc 1.99.1, Threadripper PRO 5995WX, one worker per attempt. Every wall
is an **unpinned development figure**: twelve attempts side by side on CPUs 40–51, outside a
reservation. Walls compare the two arms of a row and nothing more.
**Data:** [`research/1327-m36-point/`](../../research/1327-m36-point/README.md).
**Plan:** [`MILESTONE-PROBABILISTIC-SOLVING.md`](../MILESTONE-PROBABILISTIC-SOLVING.md) §1 (score
P), §6.

## 1. What was built

`SolveOptions::monte_carlo: Option<MonteCarloZeros>`, read by the one-point entry points
(`solve_one_with_options`, `solve_one_with_outcome`, `solve_one_reported`).

1. The Gröbner basis is computed by `f4_monte_carlo` in the strategy's order.
2. Conversion and the search run as in the exact pipeline. The search substitutes a point into
   the **original generators** before returning it.
3. A point found this way is returned: it is certain whatever the basis was.
4. Anything else from that attempt is discarded and the exact pipeline runs. A screened basis
   that missed an element generates the same ideal but is not a Gröbner basis of it, so it can
   make the ideal look positive-dimensional, lose every base-field point, or fail the conversion.
   None of those outcomes is evidence.

So the answer never rests on the screening bound. `SolveStatistics::randomized_seed` and
`randomized_point` say what happened. The all-solutions entry points ignore the option: a
complete list cannot be checked by substitution.

**Departure from #1327.** The issue asked for a retry with a fresh seed after a failed check. A
failed attempt here is nearly always a true negative (the system has no base-field point), which
no seed changes, so the exact pipeline runs at once instead.

## 2. The adoption gate fails on the basis stage

#1327's gate for making it the default: at most 1.00 of the exact pipeline on every panel row.

| Row | Exact: basis / conversion / total | Monte Carlo: basis / conversion / total | Total ratio | Outcome |
|---|---:|---:|---:|---|
| Eco-12 @ 2^31 − 1 | 1.62 / 0.93 / 2.60 s | 3.78 / 0.85 / 4.67 s | 1.80 | point |
| Eco-12 @ Goldilocks | 2.14 / 1.20 / 3.41 s | 3.56 / 1.16 / 4.79 s | 1.40 | point |
| Chandrasekhar-H 11 @ 2^31 − 1 | 0.99 / 4.04 / 5.14 s | 3.63 / 3.90 / 7.65 s | 1.49 | no base-field point |
| Dense MQ 11 @ 2^31 − 1 | 1.52 / 5.73 / 7.36 s | 5.49 / 5.46 / 11.08 s | 1.51 | point |
| Katsura-12 @ 2^31 − 1 | 2.56 / 21.57 s, stopped | 9.10 / 20.73 s, stopped | — | conversion stops: `OperatorStorageExceeded` |
| Noon-9 @ 2^31 − 1 | 1.57 / 3.17 s, stopped | basis stopped | — | `QuotientDimensionExceeded` (4,096); Monte Carlo F4 stops on `TooManyNonzeros` |

Both arms are `m34_matrix --task point`: a grevlex basis by `--engine adaptive` or `--engine mc`
(seed 1), then the default conversion and search. That is the pipeline `SolveOptions::monte_carlo`
runs under `GrevlexF4ThenFglm`, without the exact rerun a non-point outcome adds. On
Chandrasekhar-H 11 the option would therefore cost the randomized attempt **and** the exact
pipeline.

The exact pipeline's basis comes from the dispatcher, which sends these rows to the signature
engine. Monte Carlo conventional F4 is 1.7× to 3.7× slower than that at the basis stage, as
[`m36-handover.md`](m36-handover.md) found on the basis task. The gate fails on every row that
completes. The default stays exact.

## 3. Where point time goes

Conversion, not the basis, is the larger share on three of the four completing rows: 79% of the
exact pipeline on Chandrasekhar-H 11 and 78% on dense MQ 11. It is already randomized where that
pays (`ConversionStrategy::Adaptive` tries the Wiedemann route), and it is the same in both arms.
The search is under 0.2 s everywhere. A faster probabilistic basis would move the total by at most
the basis share: 19–63% on these rows.

Katsura-12 and Noon-9 do not reach a point under default limits in either arm. Both stops are the
conversion's (operator storage at D = 4,096; the quotient-dimension cap), not the basis's.

## 4. Routes considered (#1290)

The [follow-up scoring review](1290-point-score.md) joins these calls to the input
catalog, models the missing fallback leg and distinguishes the later grobx point
driver from the M36 comparison.

| Route | Standing |
|---|---|
| Monte Carlo basis, conversion, substitution | Built (§1). Loses to the exact basis on the panel's families (§2) |
| Signature Monte Carlo basis | Not available: the count behind it failed its rule ([`cross-reducer-run-test.md`](cross-reducer-run-test.md)) |
| Randomized Wiedemann conversion with an [exact shape check](certified-wiedemann.md) | The adaptive conversion can try it first. A point still needs substitution |
| Hybrid guessing plus F4 | Closed at GF(31) and inapplicable at 64-bit primes ([`point-solving-screen.md`](point-solving-screen.md)) |
| Crossbred | GF(2) only (#1156); outside this panel |

## 5. Score P is not read

Score P is Zeebra's verified point against grobx's default basis plus a fully charged extraction.
At the M36 read there was no grobx arm that parsed its lex output into
`solve_from_lex_basis` under one clock
([`lex-route-selection.md`](lex-route-selection.md) §6, §7). The panel also does not mark which
rows have base-field points or convert under default limits; two of six probed rows do not. P
stays *not read* in the M36 scoreboard, and the report says so.

## 6. Not done

- No reserved, pinned read; no untouched rows.
- No CLI flag. `zeebra --task one-solution` stays exact; the option is library-only.
- The grobx point arm and the P manifest.
