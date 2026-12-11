# Poseidon2 at KoalaBear: the basis is on the wrong engine from two workers, and a sparse cubic rule moves it (#1878)

**Verdict:** pending: conventional F4, a route Zeebra already has, takes the basis of Poseidon2 R_F = 2, R_P = 3 at KoalaBear 3.1× faster than the dispatcher's signature route at eight workers and 1.6× slower at one; a rule behind `SignatureTuning::sparse_cubic`, off by default, holds #1846's sparse high-degree rule from degree 3 at two workers and up, and on four held-out rows at 1, 2, 4 and 8 workers it put the route within 1.07 of the faster engine in all 16 cells, where the shipped dispatcher is over 1.10 in 10, by up to 3.8×; the 16- and 32-worker reads and the pinned read are the bench host's.

**Status:** laptop stage done, 2026-12-11. Development figures only: unpinned, interleaved, with
other agents' builds and this session's own test builds (at `nice 19`) running beside some cells.
**Measured at:** Zeebra `4744c98f1363c42ed468311e1bfe5fbb9026117f` (`main`; the count, tag
`measured/1878-count`) and `72ddad041cd4a3468bed62580d57adf213c44dd3` (the rule; the held-out read
and the controls, tag `measured/1878-rule`). The two differ only in the switch, which the count's
arms do not read. `examples/m34_matrix` built with `--release --features research-sigf4`,
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, rustc 1.95.0, on an Apple
M4 Pro laptop (10 performance and 4 efficiency cores, 48 GiB, macOS arm64). Records, scripts and
tables: [`research/1878-poseidon2-koalabear/`](../../research/1878-poseidon2-koalabear/).

## 1. The question

M42's integration read (#1807, `MILESTONE-SOLVING-AT-SCALE.md` §13.3) put Zeebra's default route
on the Poseidon2 point rows at KoalaBear (R_F = 2, R_P = 3, D = 2,187) at 1.45× grobx's exact lex
pipeline, with the whole deficit in the grevlex basis: 17.5 s against 7.1 s on the bench host.
#1846's `sparse_high_degree` rule, which sends the same family at Goldilocks to conventional F4,
reads nonlinear degree 5 or more; KoalaBear's S-box is cubic, so the rows stay on the signature
engine. Is a route Zeebra already has faster, or is the gap the engine's?

## 2. What was read

`m34_matrix` on each row, one process an attempt, under the discovery tier's flags
(`tools/campaign_manifest.py flags --tier discovery`), arms interleaved (repetition `i` rotates the
arm order by `i`), a 600 s kill by PID from the runner, medians:

- **adaptive**: the dispatcher as shipped (`--engine adaptive`).
- **sig**: the forced signature engine (`--engine sig`, `sig_f4_reported` on the count).
- **f4**: forced conventional F4 (`--engine f4`), the shipping route.
- **rule** (held-out only): the dispatcher with `--sparse-cubic`.

The count reads the issue's three point rows with `--task point --stages` and takes
`grevlex_ns`, the basis stage's clock, which is the number §13.3 reports; the held-out rows read
`--task gb` and take the call. Every completed attempt of a row returned one basis digest. No
attempt was killed.

## 3. The count

Basis seconds, three repetitions, `pt-poseidon2-rf2-rp3-s{0,2,3}@koalabear` (s3 is the
integration's held-out seed):

| Workers | adaptive | sig | f4 | sig ÷ f4 |
|--:|--:|--:|--:|--:|
| 1 | 12.00 / 12.06 / 12.04 | 12.08 / 12.02 / 11.97 | 18.92 / 18.91 / 18.91 | 0.63–0.64 |
| 2 | 12.90 / 12.82 / 12.73 | 12.91 / 12.75 / 12.88 | 10.06 / 10.05 / 10.05 | 1.27–1.28 |
| 4 | 10.60 / 10.48 / 10.52 | 10.50 / 10.51 / 10.50 | 5.50 / 5.51 / 5.51 | 1.91 |
| 8 | 9.95 / 9.95 / 9.95 | 9.90 / 9.96 / 9.99 | 3.21 / 3.20 / 3.20 | 3.09–3.12 |

- **A route Zeebra has is faster, by more than 1.10×, from two workers.** At eight workers
  conventional F4 takes the basis in a third of the signature route's time on all three seeds.
- **The signature engine does not scale on this row**: 12.0 s at one worker, 12.8 s at two,
  9.9 s at eight (1.2×). Conventional F4 goes from 18.9 s to 3.2 s (5.9×).
- **At one worker the signature engine wins** by 1.58×, so a rule needs a worker floor.
- The conversion after the basis is 1.6 s at eight workers on every arm; with the basis on
  conventional F4 the point pipeline is 4.9 s where the shipped route takes 11.6 s on this
  machine (2.4×). The bench host's figures, and so the ratio to grobx, are the pinned read's.

The three seeds agree within 1% in every cell, so the row's shape and not its seed decides.

## 4. The rule

`SignatureTuning::sparse_cubic`, off by default (`DispatchFeatures::sparse_cubic()`,
`ShippingReason::SparseCubic`): every nonlinear generator has degree at least
`SIGNATURE_SPARSE_CUBIC_MIN_DEGREE` (3), the input holds under one in `SIGNATURE_SPARSE_DENSITY`
(100) of a dense input's terms (the density test `sparse_high_degree` already uses), and the
caller allows at least `SIGNATURE_SPARSE_CUBIC_WORKERS` (2) workers. It is checked after
`sparse_high_degree`, so a degree-5 or degree-7 row keeps `ShippingReason::SparseHighDegree`.

The KoalaBear rows hold 0.64–0.74% of a dense input's terms. The cubic rows the signature engine
is known to win are denser: Noon-9 and Noon-10, M40's cubic guard rows, at 4.5% and 3.8%, and
Feistel-MiMC at 6.7% (6 rounds) to 2.6% (9 rounds).

**Against the other rules.** #1850's and #1858's rules read bilinear inputs, which are quadratic;
this one reads minimum nonlinear degree 3, so no input satisfies both. #1846's
`sparse_high_degree` is checked first and keeps its rows (`test_the_sparse_cubic_rule_leaves_other_shapes_alone`).
**Against M40's guard rows.** Katsura, dense MQ and Chandrasekhar-H are quadratic and Eco has
quadratic generators, so none passes the degree test; Noon passes it and fails the density test
at both guard sizes. The test pins Noon-9, Noon-10, Eco-12, Katsura-9, dense quadratics, Cyclic-7
and dense sextics unmoved at 1, 8 and 32 workers.

## 5. Held out

Declared at 2026-12-11T03:56Z, before any of these rows was timed and while the count was
still running; amended twice before the cells it changes were read
([`heldout-declared.txt`](../../research/1878-poseidon2-koalabear/heldout-declared.txt)): the
counts became 1, 2, 4 and 8 once the count showed the one-worker reversal, and rp4 was cut to one
repetition at 1 and 4 workers after its first attempt took 279 s. `rf2-rp1-s0` (19 variables) and
`rf4-rp0-s0` (50) were declared but `m34_matrix` has no KoalaBear shape at those sizes, so they
were not read.

Basis seconds (the `gb` call), medians of three repetitions (rp4 at 1 and 4 workers: one):

| Row (KoalaBear) | Workers | f4 | sig | Shipped | Rule | Regret, shipped | Regret, rule |
|---|--:|--:|--:|--:|--:|--:|--:|
| `rf2-rp2-s1` (20 variables) | 1 | 1.04 | 0.57 | 0.60 | 0.61 | 1.05 | 1.07 |
| | 2 | 0.58 | 0.58 | 0.62 | 0.58 | 1.07 | 1.01 |
| | 4 | 0.34 | 0.52 | 0.54 | 0.34 | 1.58 | 1.00 |
| | 8 | 0.23 | 0.47 | 0.49 | 0.23 | 2.16 | 1.00 |
| `rf2-rp2-s6` (20) | 1 | 1.05 | 0.58 | 0.61 | 0.61 | 1.06 | 1.05 |
| | 2 | 0.57 | 0.60 | 0.61 | 0.58 | 1.07 | 1.01 |
| | 4 | 0.34 | 0.51 | 0.55 | 0.35 | 1.59 | 1.00 |
| | 8 | 0.23 | 0.47 | 0.49 | 0.23 | 2.16 | 1.00 |
| `rf2-rp3-s1` (21) | 1 | 18.82 | 11.99 | 12.26 | 12.30 | 1.02 | 1.03 |
| | 2 | 10.06 | 12.89 | 13.11 | 10.06 | 1.30 | 1.00 |
| | 4 | 5.50 | 10.60 | 10.83 | 5.50 | 1.97 | 1.00 |
| | 8 | 3.21 | 9.98 | 10.22 | 3.21 | 3.19 | 1.00 |
| `rf2-rp4-s0` (22) | 1 | 402.3 | 274.5 | 274.7 | 274.7 | 1.00 | 1.00 |
| | 2 | 203.6 | 305.0 | 304.9 | 203.2 | 1.50 | 1.00 |
| | 4 | 114.9 | 265.6 | 265.3 | 114.4 | 2.31 | 1.00 |
| | 8 | 61.1 | 230.5 | 231.9 | 60.0 | 3.80 | 0.98 |

*Regret* is the arm's median over the faster of `sig` and `f4` at that count; *shipped* is the
dispatcher as shipped and *rule* the dispatcher with `--sparse-cubic`.

- **The rule is within 1.07 of the faster engine in all 16 cells**; the shipped dispatcher is
  over 1.10 in 10 of them, by up to 3.80×. The one cell over 1.05 is rp2-s1 at one worker
  (0.61 s against 0.57 s), where the rule keeps the signature route, the faster arm's: it is the
  dispatcher's call beside the forced arm, not a route.
- **The gap widens with the rounds.** At eight workers the signature route's loss goes 2.2× (R_P
  = 2), 3.2× (R_P = 3), 3.8× (R_P = 4). At R_P = 4 the signature engine's basis is 275 s at one
  worker and 231 s at eight (1.2×); conventional F4's is 402 s and 61 s (6.6×).
- **The one-worker reversal holds on every row** (sig ÷ f4 0.55–0.68), so the worker floor is
  needed; at two workers conventional F4 ties on rp2 (1.00–1.05) and wins on rp3 and rp4
  (1.28–1.50).
- Every arm of a row returned one basis digest; the rule's route was `Shipping(SparseCubic)` in
  every cell from two workers and `Signature` at one.

**Controls.** With the switch on, Feistel-MiMC at 6–9 rounds (w59) keeps the signature route at
one and eight workers with the same digest ([`controls.jsonl`](../../research/1878-poseidon2-koalabear/controls.jsonl)).

## 6. Equality

The equality corpus's rules arm (`equality_corpus::options(.., rules = true)`) now sets
`sparse_cubic` beside #1805's switches. `test_the_row_sized_rules_keep_every_basis_on_the_quick_corpus`
and, optimized, `..._on_the_nightly_corpus` and `test_adaptive_equals_conventional_on_the_nightly_corpus`
pass at `72ddad04`. No corpus row is a sparse cubic, so the new unit tests carry the route:
`test_entry_point_equals_shipping_f4_on_the_sparse_cubic_route` compares the basis on a sparse
cubic system in 12 variables.

## 7. Limits and what the pinned read needs

- **16 and 32 workers are not read here.** §13.3 has the shipped route at 22.9 s at both on the
  bench host; the rule's case there rests on conventional F4 scaling past eight, which this
  laptop cannot show.
- **The pinned read**: the issue's rows at 1, 8, 16 and 32 workers through #1803's forced-route
  arms and the point pipeline beside grobx, so the ratio to the frozen baseline is read with the
  rule on; and M40's guard rows with the switch set (no route should change).
- **Fitted on one family.** Every row read is Poseidon2 at KoalaBear. The rule would also move
  Noon from 23 variables (density `6 / ((n + 2)(n + 3))` falls under 1% there) and Feistel-MiMC
  from 14 rounds (0.86%), neither of which any read reaches, and any sparse quartic, of which
  none has been measured.
- **The worker floor is fitted on R_P = 2–4 only.** At R_P = 2 the two engines tie at two workers
  (0.57–0.58 s); the floor of two is the first count where conventional F4 won the fitted rows.
