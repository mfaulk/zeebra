# Run-test census: what a signature zero test would skip in Zeebra's engine (#1296)

**Verdict:** rejected — signature run test missed its two-family gate

**Status:** counted 2026-11-29. Decision: **defer** the signature Monte Carlo mode (§5).
**Measured at:** `a4efbfb6` (deterministic counts only, no timing or memory figure; macOS arm64,
thin-LTO release build, one worker).
**Records:** [`research/1296-run-test-census/`](../../research/1296-run-test-census/): `runs.jsonl.gz`
(16 `sig_f4_study --run-test` records), `tables.md` (`summarize.py` of them), `run.py`.
**Related:** #1287 and its note `signature-zero-tests.md` (PR #1297), whose §7 sets this count and its
rule; #1288, #1184, #1289, #1272.

## 1. Findings

1. **Only Katsura meets the decision rule.** grobx's sequential run test would skip 58–67% of
   Katsura-11/12's zero-row products (44–60% net of the tests' own products). On Eco-12/13,
   Chandrasekhar-H 11–13 and MQ11 it skips 1–25%, at most 15% net. The rule asks for half on two
   families, so it is not met.
2. **Zeebra's runs are short.** About half to three quarters of all runs are a single target, and on
   Eco and MQ11 runs of one to three targets hold 66–78% of the zero-row products. A test needs a
   streak of two zeros and then `2s` more rows, so those products are out of its reach. On Eco, 58%
   of the zero products lie in runs that end entirely zero, yet the test skips at most 6%: 51–54% of
   them are in runs of a single target.
3. **The speculative schedule loses.** Testing every run of at least `2s + 2` targets up front rarely
   passes. No speculative test passes on any Eco or Katsura-11 row, nor on Chandrasekhar-H at the
   31-bit prime. It wastes 6–30% of the zero-row products, and its net is negative on 14 of 16 rows.
   The long runs hold elements as well as zeros. Katsura's sequential tests pass on the zero tails
   after those elements, and only a sequential trigger finds those tails.
4. **The randomized output check is cheap next to certification.** One random combination of the
   output's S-pairs after the product and chain criteria, reduced by the output, costs 1.3–22% of the
   run's elimination products (1.3% MQ11, 2.6–7.8% Eco and Katsura, 17–22% Chandrasekhar-H). The
   exact Buchberger check costs 1.23–1.78× the whole run (`randomized-zero-acceptance.md`). The chain
   criterion is what makes it cheap: it keeps 2–9% of the pairs the product criterion leaves.
5. **The census is exact where it must be.** The basis and the engine's own counts are unchanged with
   it on (unit test). No test, sequential or speculative, passed a group containing a nonzero row on
   any row (`false_zeros` = 0 in every record). Every output check left no remainder.

## 2. What was counted

`SigF4Options::run_test` (feature `research-run-test`, `src/grobner/sigf4/run_test.rs`) observes the
serial cascade of every batch. Lanes are off and nothing else changes. Products are the engine's
coefficient products, the unit of `coefficient_products`.

- **Run.** A maximal stretch of a batch's targets, in signature order, between two consecutive
  reducer signatures. Every target in it admits the same reducer rows, so §3 of the source note
  applies. Promoted reducer rows (#961) sit at a reducer signature after their run's targets. They are
  counted, but they belong to no run and are never tested (1.6–7.0% of zero products on Eco and MQ11,
  none elsewhere).
- **Sequential test.** This is grobx v0.155.1's `test_groups` policy (`src/matrix.rs`, `8005a2a`).
  - After `STREAK` = 2 zero targets one after another, `s` random combinations of the rest of the
    run are reduced against the pivots in place at that moment.
  - After a failure, later tests in the run take blocks of 8 rows, doubling while they pass, up to 64.
  - A group of fewer than `2s` rows takes no test.
  - `s` is the least integer with `(p − 1)^s ≥ 2^31`: 2 at 2^31 − 1 and 1 at 2^64 − 59.

  The combinations are built and reduced for real. "Test cost" charges every entry added to a
  combination, plus its reduction products. A failing combination is charged only up to its first
  column without a pivot, where a zero test can stop.
- **Speculative test.** Every run of at least `2s + 2` targets is tested once, as a whole, before its
  first target is reduced. This is the schedule a parallel phase A would need, because it reduces every
  target before any streak is known (`claim.rs`). All `s` combinations are charged in full, and a run
  whose test fails is reduced as today.
- **Output check.** `run_test::output_check` keeps the pairs of the reduced output that survive the
  product criterion and the strict chain criterion. A pair is dropped when some lead divides its lcm
  and that lead's pairs with both elements have strictly smaller lcms; by induction on the lcm this is
  sound. The check adds the kept pairs' S-polynomials under random multipliers and reduces the sum by
  division. Its products are those of the S-pair matrix after symbolic preprocessing. It needs no
  engine hook.

The engine's figures are the same at both primes, row for row: the same computation, with only `s`
differing. So the 64-bit rows skip more, because at `s` = 1 a group needs only two rows.

## 3. Results

From `tables.md`. "Skipped" and "net" are shares of the row's zero-row products. Zero rows take 39–77%
of the signature engine's elimination products on these rows.

| Row (31-bit / 64-bit prime) | Length-1 runs | Sequential skipped | Sequential net | Speculative net | Output check / elimination |
|---|---:|---:|---:|---:|---:|
| Eco-12 | 75% | 0.8% / 4.4% | 0.4% / 2.5% | −7.9% / −8.3% | 4.3% |
| Eco-13 | 77% | 1.3% / 5.6% | 0.7% / 3.5% | −7.8% / −6.3% | 2.6% |
| Katsura-11 | 50% | 57.5% / 60.8% | 44.4% / 52.2% | −23.3% / −16.1% | 7.8% |
| Katsura-12 | 48% | 65.2% / 66.5% | 54.8% / 60.3% | 2.9% / 8.5% | 5.2% |
| Chandrasekhar-H 11 | 53% | 7.7% / 19.8% | −0.5% / 6.7% | −29.6% / −7.6% | 22.4% |
| Chandrasekhar-H 12 | 52% | 13.1% / 22.4% | 3.6% / 10.7% | −28.1% / −8.5% | 19.3% |
| Chandrasekhar-H 13 | 51% | 17.6% / 24.9% | 7.5% / 14.5% | −25.4% / −8.6% | 16.9% |
| MQ11 (`mq-random-11-s11`) | 72% | 9.0% / 13.0% | 6.9% / 9.9% | −5.0% / −2.1% | 1.3% |

Where the zero products sit, by run length (both primes alike):

| Row | 1 | 2–3 | 4–7 | 8–15 | 16 and more |
|---|---:|---:|---:|---:|---:|
| Eco-12 | 51% | 26% | 14% | 6% | 1% |
| Eco-13 | 54% | 23% | 11% | 4% | 7% |
| Katsura-11 | 0% | 8% | 2% | 7% | 83% |
| Katsura-12 | 1% | 10% | 1% | 11% | 78% |
| Chandrasekhar-H 13 | 12% | 7% | 15% | 32% | 35% |
| MQ11 | 40% | 26% | 15% | 6% | 6% |

## 4. Why Zeebra's runs are shorter than grobx's

grobx rules 562 of 588 zero rows on MQ11 with this test (`m33-grobx-attribution.md` §3); here the same
policy reaches 9–13% of MQ11's zero-row products. The cause is where the runs are cut.

- grobx ends a run at a reducer row that **sets a new pivot**.
- Zeebra ends one at **every reducer signature** between two targets, because each batch holds every
  reducer in one block. A reducer of signature σ changes the admissible set of every target above σ,
  whether or not any target uses its column.

In MQ11, 72% of runs hold one target.

A test over a longer stretch would still be sound in one direction. If every combination of a group is
in the span of the pivots admissible for the group's **first** target, then every row is in the span
of rows of smaller signature than its own, so its signature is a genuine syzygy signature. But that
span is not contained in each later row's own pivot span. A later target's reducer at a column
replaces the earlier target's final row there, so the engine might reduce such a row to a nonzero
element where the test says zero. The basis would still be a basis, but it would no longer be the
exact engine's computation, and `false_zeros` would no longer measure soundness. That variant is not
counted here: §6.

## 5. Decision

The rule from `signature-zero-tests.md` §7 is: proceed with a signature Monte Carlo mode where the
skippable share is at least half of the zero-row products on two families. It is met on one family,
Katsura (all four rows gross, three of four net). The decision is therefore to **defer** the
signature-engine mode. The probabilistic effort goes, as the rule directs, to conventional F4 (#1184)
and to the dispatch between the two routes. Two results carry over to that work:

- **The output check is affordable.** A one-combination check costs at most 22% of the run's
  elimination products on these rows, against 123–178% for exact certification. That makes "one test
  of the output" in place of a union bound over every test (`signature-zero-tests.md` §5.3) practical
  for whichever route takes the Monte Carlo mode.
- **A parallel schedule must not test whole runs speculatively.** If a signature mode is revisited,
  its trigger has to be sequential, or else predicted from the run's tail.

## 6. What this does not show

- **No timing.** Products stand in for time. The elimination share of wall (51–84% on M35's rows) is
  quoted, not re-measured.
- **The tests' early stop is an estimate.** A failed combination is charged to its first surviving
  column, the cheapest a zero test can stop. A dense-row implementation may spend more.
- **Not counted:** the cross-reducer test of §4, and grobx's own policy run on grobx's batches. That
  comparison is what explains the MQ11 gap; this count only shows that Zeebra's batch composition is
  the binding constraint.
- **The output check is one implementation.** It reduces by division, choosing the first divisor in
  basis order, with the strict chain criterion only. Groebner.jl's full Gebauer–Möller update may keep
  fewer pairs.

## Reproduce

```sh
export CARGO_TARGET_DIR=... RUSTC_WRAPPER="" TMPDIR=$CARGO_TARGET_DIR/tmp   # see CLAUDE.md
CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 cargo build --release \
  --features research-run-test,external-runners --example sig_f4_study --example m33_qualify
B=$CARGO_TARGET_DIR/release/examples
python3 research/1162-m35-baseline/catalog.py build --qualify $B/m33_qualify --study $B/sig_f4_study \
  --out "$TMPDIR/m35-catalog.json"    # leaves catalog-digests.json unchanged
python3 research/1296-run-test-census/run.py --study $B/sig_f4_study \
  --catalog "$TMPDIR/m35-catalog.json" --out "$TMPDIR/runs.jsonl"
gzip -n -9 < "$TMPDIR/runs.jsonl" > research/1296-run-test-census/runs.jsonl.gz
python3 research/1296-run-test-census/summarize.py > research/1296-run-test-census/tables.md
```
