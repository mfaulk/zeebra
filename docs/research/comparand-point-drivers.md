# Comparand pipelines to one verified point: what msolve and grobx return on the `T-PT1` rows (#1799)

**Verdict:** reference. grobx's lex basis reaches a verified point on every `T-PT1` row's field; msolve's parametrization reaches one only on planted MQ at GF(31). The baseline itself is frozen on the bench host (#1764 item 1, #1804).
**Status:** laptop stage done, 2026-12-09. The drivers, their outcome classes and their tests are merged with this note. The bench-host freeze of the best eligible baseline is not done here.
**Measured at:** `46b668115f06e2e491a8b5bc75955b73f0424f71`, `--release`, a macOS 15.7.3 laptop (Apple M4 Pro), unpinned, one attempt a cell, 2026-12-09. Development figures only.
**Issue:** #1799; M42 package 0, #1803 item 1.
Records: [`research/1799-point-drivers/`](../../research/1799-point-drivers/).

## 1. What each comparand returns

M41 §1 defines `T-PT1`'s clock from the frozen problem description to the first point an
independent verifier accepts. Neither comparand returns a point over GF(p), so each pipeline is the
comparand's answer plus the steps that turn it into a point, all on the clock.

- **msolve 0.11.0** returns a rational parametrization over GF(p): an eliminant w(t) in a linear
  form t and x_i = −v_i(t)/d(t). Where the last variable does not separate the points it adds a
  variable `A` for t. Its basis runs below 2³¹, but its sparse FGLM refuses p ≥ 1,515,531,529
  (`MAX_CHARACTERISTIC_ELIMINANT` in `src/grobner/external/msolve.rs`), and the parametrization
  is its only output past the basis. So it has no route to a point at 2³¹ − 1, BabyBear or
  KoalaBear, nor at any 64-bit field. Mode: its default output over GF(p), `-l 2 -t W`.
- **grobx 0.202.1** returns the reduced lex basis: F4 in grevlex, then FGLM up to quotient
  dimension 65,535 and F4 in lex above that. It runs every prime below 2⁶⁴. Mode: `order: lex`,
  `mode: raw`, `exact_reduction: true`, which is exact, the guarantee Zeebra's route has.
- **The rest of each route is the driver's**: FLINT 3.6.0's `*_roots` on the univariate
  polynomial, the other coordinates by the parametrization or by back-substitution in the lex basis
  (Gianni–Kalkbrener, so a basis not in shape position works too), the model's point mapped to the
  statement's, and the row's verifier.

| `T-PT1` family | Field | msolve | grobx | Zeebra |
|---|---|---|---|---|
| Poseidon2 R_F = 2 | Goldilocks | unsupported-field (p ≥ 2³¹) | lex basis | one point |
| Poseidon2 R_F = 2 | KoalaBear | unsupported-field (parametrization refuses p ≥ 1,515,531,529; the basis alone runs) | lex basis | one point |
| Feistel-MiMC | 2⁶⁴ − 59 | unsupported-field (p ≥ 2³¹) | lex basis | one point |
| Coupled AIR chain (R8) | BabyBear | unsupported-field (parametrization bound) | lex basis | one point |
| Planted dense MQ (control) | GF(31) | parametrization | lex basis | one point |
| Planted dense MQ (control) | 2³¹ − 1, BabyBear | unsupported-field (parametrization bound) | lex basis | one point |
| Planted dense MQ (control) | 2⁶⁴ − 59, Goldilocks | unsupported-field (p ≥ 2³¹) | lex basis | one point |

`point_pipeline.py capabilities` prints this table from the bounds the driver enforces, and the
test checks the msolve bounds against the adapter's constants. Every unsupported cell is written
as a record with outcome `unsupported-field`, never skipped. Singular is not driven: its prime
fields stop below 2³¹ and its `factorize` below 2²⁹ (`research/1351-small-prime-panel/panel.py`),
so at most it could run GF(31).

**What this means for P.** On the scored permutation rows and the AIR chain, grobx's pipeline is
the only comparand pipeline. msolve enters only on the dense control at GF(31).

## 2. The drivers and the outcome classes

`tools/external/point_pipeline.py run --arm msolve|grobx|zeebra` writes one `point-pipeline-v1`
record per attempt. Its stages are `construction`, `basis`, `conversion` (msolve's `-v 2` FGLM
steps and Zeebra's FGLM object add `operators`, `sequence` and `dependence`), `extraction`,
`reconstruction` and `check`, beside `solve`, the arm's process wall. The outcome classes are the
campaign manifest's: `verified-point`, `no-base-field-point`, `unsupported-field`, `timeout`,
`memory-stop`. `positive-dimensional`, `rejected-point` (a point the verifier refuses, a wrong
answer) and `failure` are kept apart from them. `point_pipeline.py table` puts every arm on one
stage table. How to run it is in
[`external-engines.md`](../guide/external-engines.md#a-comparands-whole-route-to-a-verified-point-t-pt1).

Zeebra's reply carries `grevlex_ns`, `fglm_ns`, `search_ns` and, with `--stages`, the FGLM
stages. The signature route's clocks and a split of the point search come from #1680 and #1803
item 2; the table copies a reply's `point_stages` object as it stands once that work lands.

## 3. Tests

`tools/test/point-pipeline-test.py`, 23 tests. The pure half runs in CI: the capability bounds,
FLINT's roots against a Python root finder, msolve's parametrizations captured from 0.11.0 (one in
the last variable, one with an added variable), back-substitution outside shape position, both
verifiers accepting a point and rejecting each one-coordinate mutation, and whole attempts against
stand-in executables reaching every outcome class: a verified point from each comparand's output, no
base-field point, a rejected point, positive-dimensional, a timeout, a memory stop and an absent
binary. The live half runs grobx on Feistel-MiMC r = 3 and Poseidon2 R_P = 1 at Goldilocks and
R_P = 0 at KoalaBear, msolve on a planted MQ system at GF(31) and its refusal at KoalaBear, and
Zeebra on two of those rows. On the laptop all 23 pass with
`ZEEBRA_REQUIRE_POINT_DRIVERS=1`.

## 4. Laptop smoke

One worker, one attempt a cell, seconds. Development figures from an unpinned laptop: they show
that every route runs end to end and which stage holds it, not standing. The full table is
[`tables.md`](../../research/1799-point-drivers/tables.md).

| Row | D | Zeebra | msolve | grobx |
|---|--:|---|---|---|
| `pt-feistel-mimc-r3@w59` | 27 | verified, 0.011 s | unsupported-field | verified, 0.020 s |
| `pt-poseidon2-rf2-rp1-s0@goldilocks` | 343 | verified, 0.252 s | unsupported-field | verified, 1.023 s |
| `pt-poseidon2-rf2-rp0-s3@koalabear` | 81 | verified, 0.191 s | unsupported-field | verified, 0.208 s |
| `pt-poseidon2-rf2-rp2-s0@koalabear` | 729 | no base-field point, 1.369 s | unsupported-field | no base-field point, 8.499 s |
| `mq-dense-8-s8@gf31` | 1 | verified, 0.030 s | verified, 0.048 s | verified, 0.037 s |
| `mq-dense-8-s8@m31` | 1 | verified, 0.035 s | unsupported-field | verified, 0.037 s |
| `mq-dense-8-s8@w59` | 1 | verified, 0.038 s | unsupported-field | verified, 0.045 s |

Every verified point's one-coordinate mutations were all rejected. The two arms that ran
`pt-poseidon2-rf2-rp2-s0@koalabear` agree that its D = 729 points include none over KoalaBear; the
campaign's KoalaBear R_P = 2 rows will need another seed or are an empty-variety result.
On `pt-poseidon2-rf2-rp1-s0@goldilocks` grobx's FGLM (0.57 s) costs more than its basis
(0.42 s); on R_P = 2 at KoalaBear its grevlex basis is 8.1 s of 8.5 s. Construction is the same
Python for every arm; it is 0.18–0.20 s on KoalaBear R_P = 0, where the 14-input statement is
generated.

## 5. Found along the way

msolve 0.11.0 misreads a term with coefficient zero. It refuses `0*x1^2` at the start of a
polynomial, and with `0*x1*x2` inside one it returned the unit ideal `[1]` on planted systems
that have a point, at p = 31, 251 and 257. Corpus records carry no zero coefficient, so no row is
affected. The test generator drops zeros, and the note is here so that the next harness does too.

## 6. Not done here

- **The baseline freeze** on development rows, at 1, 8, 16 and 32 workers, is #1764 item 1 and
  package A (#1804). grobx's `workers` and msolve's `-t` are passed through, so the drivers need
  no change for it.
- **The AIR chain row** was not run: its catalog needs the Plonky3 export
  (`tests/fixtures/air/README.md`), which is not on the laptop. The driver takes it with `--bin`
  and `--air`, and its verifier is the bound chain's lowered constraints. Those are Plonky3's
  exported symbolic constraints, not a second implementation of the permutation.
- **grobx's raw default reduction** (`exact_reduction: false`, probabilistic with no bound
  stated) is not an arm. The exact route matches Zeebra's guarantee.
