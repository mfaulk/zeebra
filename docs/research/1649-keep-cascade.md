# M40 E: keeping the cascade's rows at a promotion (#1649)

**Verdict:** adopted. The cascade keeps its results when no promoted pivot survives.

**Status:** adopted by the gate, 2026-12-06. The off-arm rule **passes** (§5), and the adoption read
**passes** with the switch alone (plan §6, "E's adoption"): Z0 ÷ E at 8 workers at 2³¹ − 1 is
**1.388 on Eco-12 and 1.489 on Eco-13**, no other kernel cell is slower than 1.010× of Z0, and the
basis digests are equal on every row (§5). On Eco-12 and Eco-13 the switch keeps the batches #1637
predicted, 6 of 8 and 7 of 9, and leaves 0.006% and 0.001% of the abandoned products discarded (§4).
The switch is on at every preset.

**Measured at:** `9582a583` (tag `measured/1649-keep-cascade-e`: `main` at `f307220c`, P merged off,
plus E). §5's arm: `m34_matrix` built from a `git archive` of that commit in an empty target
directory, `--release --locked`, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, rustc 1.99.1, SHA-256
`c99125cea9054ffd686b137e05fc829bed57392ba2c883db6536c224058084ef`; Z0 `ddee8418` (tag
`measured/1651-z0`), `/buildcache/cargo-target/zb-m40/z0/m34_matrix`, SHA-256
`e8119a5108db94c17036d8da4f537bf18f90a06775fac6df1a2dd56c03d07f0b`. Both binaries `profile=release;
opt-level=3; lto=thin; codegen-units=16; incremental=false; -C target-cpu=x86-64-v3`. §3 and §4's
counts: `m34_matrix --features research-sigf4` built at `9582a583`, SHA-256
`f1f913320432cf575ac1cf813487f40175eb9ea06372101c00b17a52abb9fceb`; they equal those first taken at
`2a548970`, whose engine is the same. The default flips to on in a later commit, which changes two
`false`s and their tests, docs and comments only.

**Mode:** §5 is `tools/bench-job` in **publication mode** under the drain's reservation, CPUs
8–23, Threadripper PRO 5995WX, 2026-12-06 UTC, arm order rotated. §3 and §4 are counts, the same
on any machine.

**Plan:** [`MILESTONE-SERIAL-STAGES.md`](../MILESTONE-SERIAL-STAGES.md) §3 (B3), §4 (package E),
§6 ("E's go rule", "E's adoption", the off-arm rule, the one-worker guard).
**Go rule:** [`1637-eco-abandoned.md`](1637-eco-abandoned.md), met.
**Base:** package P was rejected at its pinned read and merged off as `f307220c` (#1676,
[`1641-cascade-band.md`](1641-cascade-band.md)). E does not need it; §5 reads E with and without it.
**Data:** [`research/1649-keep-cascade/`](../../research/1649-keep-cascade/README.md); the bench
tables are its generated [`bench-tables.md`](../../research/1649-keep-cascade/bench-tables.md).

## Outcome

| Question | Answer |
|---|---|
| Are the kept rows the serial pass's? | Yes. Bases, batches row for row and every work counter equal the switch-off cascade's, whose abandoned batches the serial pass makes; bases, batches and outcome counters equal the one-worker serial pass's (§3) |
| How many of Eco's abandoned batches are kept? | 6 of 8 on Eco-12 and 7 of 9 on Eco-13, at 2, 4 and 8 workers: #1637's count exactly (§4) |
| What is still discarded? | 30,863 of 522,651,540 products on Eco-12 and 52,063 of 4,335,936,311 on Eco-13. #1637's bound was 30,838 and 52,036; the 25 and 27 more are promoted rows tried in the two batches still abandoned (§4) |
| What does it cost where nothing is kept? | The promoted rows tried before a batch is given up: 0.08% of the counted products on Katsura-12, 0.005% on Katsura-13, 0.22% on Noon-9. Nothing on Chandrasekhar-H 13 or dense MQ-12, which promote nowhere (§4) |
| What is the switch? | `SigF4Options::keep_cascade`; `F4Reduction::signature_keep_cascade` under `GradedEngine::Adaptive`; `m34_matrix --keep-cascade` (§2) |
| Does it need the band? | No. It reads the cascade's outcomes, which are the same rows banded or not, and edits neither `claim.rs` nor `claim/band.rs` (§2) |
| Off-arm rule, six BabyBear rows, off ÷ Z0 | **Pass**: 0.983–1.000, no interval above 1.01, on the re-run of a void session (§5) |
| Adoption, Z0 ÷ E at 8 workers, 2³¹ − 1 | **Pass.** Eco-12 1.388 (1.381–1.394), Eco-13 1.489 (1.474–1.507) (§5) |
| Guard, E ÷ Z0, every kernel row at 1 worker and the others at 8 | Holds: 0.993–1.010 (§5) |
| With P's band on too | Eco-12 1.465, Eco-13 1.683, Katsura-13 1.230; guard holds (§5) |
| Eco-13, one worker ÷ eight (*workers pay*) | 0.743 at Z0; 1.106 with E; 1.249 with E and the band (§5) |
| Disposition | **Adopted**: on at every preset (§6) |

## 1. The design

The parallel cascade's target set is fixed when a batch starts. The serial pass's is not: when a
target ends as an element whose lead a reducer row of larger signature holds, that reducer row is
promoted to a target at its own signature (#961). `Engine::claim` finds from the cascade's
outcomes whether the serial pass would promote, and until now dropped the batch if so and redid
it on one thread.

With the switch on, `Engine::claim` does what the serial pass would have done with the promoted
rows, after the cascade and on the calling thread (`Engine::reduce_promoted`):

1. Walk the targets in signature order. An element takes its lead column, and the promotion test
   is the serial pass's, with the same set of signatures already taken.
2. When the least promoted signature comes before the next target's, reduce that reducer row
   against the reducers its signature admits and the cascade's elements of smaller signature.
3. If it ends zero or singular, record it and go on. If it ends as an element, stop: the batch is
   abandoned and redone as before.

If the walk ends, the cascade's outcomes are settled in signature order with the promoted rows
between them, each as the serial pass settles it: a zero row records its syzygy signature and its
products, and `targets` and `promoted_reducers` count it.

**Why the kept rows are the serial pass's.** By induction over the walk. A promoted row changes a
later target only by being a pivot for it, and only an element is a pivot or promotes. Up to the
first promoted row the cascade's outcomes are design 1's, which is the argument the fallback
already rests on. A promoted row reduced against those outcomes is therefore design 1's row. If
it is zero or singular, design 1's pivot map past it is the one the cascade used, so the outcomes
up to the next promoted row are design 1's too, and the set of promoted rows is the same.

**What "reduces to zero" is here.** The test is that no promoted row ends as an element. A
singular row is kept like a zero row; none arose on any row counted.

**What is not kept.** A batch with a promoted row that ends as an element falls back whole, as
today, although the cascade's outcomes before that row are still design 1's. #1637 found that
case on Katsura-12 in batches that hold 6.4% of its counted products, and in the first two
abandoned batches of each Eco row, which hold 0.01% of theirs. The cascade still runs to the end
of a batch it will abandon.

**Limits.** The promoted rows' bytes are added to the batch's peak. If they would cross
`max_live_bytes` the batch falls back and the redo reports the crossing as it does today. The
switch stands aside where the serial pass would settle a row without reducing it or an instrument
reads the redo: `false_zero`, `sketch_zeros` and the reuse census.

## 2. The switch and the off arm

| Arm | `SigF4Options` | `m34_matrix` |
|---|---|---|
| off (default) | `keep_cascade: false` | no flag, or `--no-keep-cascade` |
| on | `keep_cascade: true` | `--keep-cascade` |
| on, with P's band | `keep_cascade: true`, `band_cascade: true` | `--keep-cascade --band-cascade` |

Under `GradedEngine::Adaptive` the field is `F4Reduction::signature_keep_cascade`, on at every
preset; `m34_matrix --keep-cascade` and `--no-keep-cascade` set both.

**The off arm.** With the switch off the path changes in one place: at a batch the cascade
abandons, `Engine::claim` reads one option and sums the outcomes' products into
`claim_discarded_products` before it returns. A batch that promotes nothing is settled through an
iterator that is empty. `Engine::eliminate`, `claim.rs`, `claim/band.rs` and `linalg::lane` are
not edited. Whether the binary's layout moved a kernel is what the off-arm read is for.

**Counters**, in every build: `claim_promotion_kept` (batches kept),
`claim_promotion_fallbacks` (batches still abandoned), `claim_discarded_products` (the cascade's
products on abandoned batches and those of promoted rows tried before a batch was given up; none
is in `coefficient_products`), and `claim_promoted` (wall of reducing promoted rows).
`m34_matrix --engine sig --stages` prints them.

## 3. Equality

**Tests** at `9582a583` (`cargo test --features research-sigf4 --lib -- grobner::sigf4
linalg::lane`, 244 pass; `cargo test --features research-sigf4 --example m34_matrix`, 50 pass;
the abandon and cascade census suites pass):

- `tests::test_the_kept_cascade_keeps_the_batches_counters_and_basis`. Eco-8, Katsura-7,
  Chandrasekhar-H 6, dense quadratics in 6 variables and Noon-5, at 2, 4 and 8 workers: at
  2³¹ − 1, BabyBear, KoalaBear and 2⁶⁴ − 59 with every batch forced into the lane; at 2³¹ − 1
  under the default thresholds and on field rows; each with `band_cascade` off and on. Against
  the switch-off cascade: pairs, batches row for row, seventeen outcome counters, products,
  products on zero and on singular rows, lane and scan batches, band rows, peak live bytes and
  the basis, and every batch it abandons is kept or abandoned. Against the one-worker serial
  pass: pairs, batches row for row, the outcome counters and the basis. Some batch is kept at
  every field, and at 2³¹ − 1 some batch still falls back, so both paths are covered.
- `tests::test_the_kept_cascade_discards_only_what_it_abandons` and
  `tests::test_the_kept_cascade_is_off_by_default`.
- `dispatch::tests::test_signature_keep_cascade_reaches_the_dispatched_signature_engine`, and
  `m34_matrix`'s `keep_cascade_reaches_both_arms_and_keeps_the_digest`.

**Which serial pass.** The plan asks for "the basis and the work counters equal to the serial
pass's". The products of a one-worker run are not the cascade's on Eco (1.233× on Eco-13, with
or without this switch: [`m39-band-census.md`](m39-band-census.md) §4), so the work counters are
held to the switch-off cascade, in which the serial pass makes every abandoned batch, and the
outcome counters and the basis to the one-worker run as well.

**Full size**, `m34_matrix --engine sig --stages`, one attempt an arm, at 2, 4 and 8 workers with
the switch off, on, and on with `--band-cascade`. `count.py table` asserts, row by row: the basis
hash equals the one-worker run's; every counter of the rows made equals the switch-off run's at
the same worker count (products, products on zero rows, targets, zero rows, pairs, rejections,
elements, matrix sizes, interreduction); kept and still abandoned sum to the switch-off run's
abandoned; and nothing depends on the worker count or the band.

| Row | Field | Basis hash: serial = off = on | Complete |
|---|---|---|---|
| Eco-12 | 2³¹ − 1 | `2170d65c80a3…` | yes |
| Eco-13 | 2³¹ − 1 | `6f68124ace9d…` | yes |
| Katsura-12 | 2³¹ − 1 | `1e081f09a60c…` | yes |
| Katsura-13 | 2³¹ − 1 | `6ed046bfd4ee…` | yes |
| Chandrasekhar-H 13 | 2³¹ − 1 | `b75e71a8f9ef…` | yes |
| dense MQ-12 | 2³¹ − 1 | `696cc04532d6…` | yes |
| Noon-9 | 2³¹ − 1 | `f4d0af9c4958…` | yes |
| Eco-13 | BabyBear | `8ea04ac671a3…` | yes |
| Eco-13 | KoalaBear | `c50cb33e0904…` | yes |
| Eco-13 | 2⁶⁴ − 59 | `b839d54a4e40…` | yes |
| Katsura-13 | KoalaBear | `d98bc4de8031…` | yes |
| Katsura-12 | 2⁶⁴ − 59 | `bdc6785816a0…` | yes |

Eco-13's, Katsura-13's and Chandrasekhar-H 13's hashes are those of
[`1641-cascade-band.md`](1641-cascade-band.md) §3.

## 4. What is kept, and what is still discarded

Counts at 8 workers; they are the same at 2 and 4 and with `--band-cascade`.

| Row | Batches | Abandoned, off | Kept | Still abandoned | Discarded, off | Discarded, on | On ÷ off | Counted products, on = off |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| Eco-12 | 25 | 8 | 6 | 2 | 522,651,540 | 30,863 | 0.006% | 713,964,057 |
| Eco-13 | 27 | 9 | 7 | 2 | 4,335,936,311 | 52,063 | 0.001% | 5,326,690,695 |
| Katsura-12 | 12 | 5 | 0 | 5 | 93,598,176 | 94,750,372 | 101.2% | 1,460,233,372 |
| Katsura-13 | 15 | 6 | 0 | 6 | 39,683,955 | 40,295,420 | 101.5% | 11,429,971,548 |
| Chandrasekhar-H 13 | 14 | 0 | 0 | 0 | 0 | 0 | | 8,094,607,283 |
| dense MQ-12 | 12 | 0 | 0 | 0 | 0 | 0 | | 12,269,906,657 |
| Noon-9 | 17 | 6 | 0 | 6 | 8,252,153 | 8,290,603 | 100.5% | 17,448,049 |

"Discarded" is `claim_discarded_products`: products made and not counted. With the switch off
it is #1637's "uncounted" column, and it reproduces that column to the product on the three rows
#1637 counted.

**Against #1637's prediction.**

| Row | Abandoned: #1637, here | Kept: #1637, here | Discarded, off: #1637, here | Left discarded: #1637's bound, here | Promoted rows tried |
|---|--:|--:|--:|--:|--:|
| Eco-12 | 8, 8 | 6, 6 | 522,651,540, 522,651,540 | 30,838, 30,863 | 25 |
| Eco-13 | 9, 9 | 7, 7 | 4,335,936,311, 4,335,936,311 | 52,036, 52,063 | 27 |
| Katsura-12 | 5, 5 | 0, 0 | 93,598,176, 93,598,176 | 93,598,176, 94,750,372 | 1,152,196 |

#1637's bound is the cascade's products in the batches where some promoted row ends as an
element. What is left here is that and the promoted rows tried in those batches before the first
element: 25 and 27 products on Eco.

**The products that move off one thread.** On a kept batch the redo is not run. The counted
products do not change, because the cascade's rows cost what the redo's cost and the promoted
rows are counted either way; what changes is who makes them. The kept batches' products were
made twice, once by the team and once on one thread, and are now made once, by the team:
522,620,702 on Eco-12 and 4,335,884,275 on Eco-13, with the promoted rows still on one thread
(#1637 §5: 5,192,518 and 40,477,418, 1.0% and 0.9% of the redo).

**Where nothing is kept** the switch costs the promoted rows tried: 1,152,196 products on
Katsura-12, 611,465 on Katsura-13 and 38,450 on Noon-9, which are 0.08%, 0.005% and 0.22% of
those rows' counted products. The one-worker call is untouched: it runs no cascade.

**Eco's other deficit stands.** The counted products at any count above one are still 1.219 and
1.233 times the one-worker run's (713,964,057 against 585,565,039; 5,326,690,695 against
4,320,103,539). #1637 §5 and the plan's §10 say so: that is not the abandonment's.

## 5. The gate reads

Data, scripts and tables: [`research/1649-keep-cascade/`](../../research/1649-keep-cascade/).
Every arm is `m34_matrix --engine adaptive`; a ratio is the median of per-repetition ratios with a
paired-bootstrap 95% interval; flagged attempts are excluded.

**The off-arm read** (`chain.py manifest`, 7 repetitions, 84 attempts a session): E's binary
with default arguments ÷ Z0 at one worker on the six BabyBear rows of
`research/1602-main-vs-z0/chain.py`. The first session, job `43b9c7a35859`, is **void**: 27 of 84
attempts flagged, 25 of them by the clock rule in repetitions 0–3, as the machine came off package
D's 756-cell job. Its ratios were 0.977–1.004 with no interval above 1.01, and they decide
nothing. It was re-run once, as the plan allows, as job `f41e7b4ddf26`: 2 of 84 flagged, not
void.

| Row | Z0 (s) | Off ÷ Z0 (95%) |
|---|--:|--:|
| noon-10 | 5.961 | 1.000 (0.991–1.007) |
| noon-9 | 0.829 | 0.997 (0.989–1.010) |
| gen-chandrasekhar-h-12 | 2.249 | 0.986 (0.981–0.996) |
| katsura-12 | 0.950 | 0.987 (0.983–0.994) |
| eco-12 | 0.633 | 0.986 (0.962–0.991) |
| mq-full-11-s0 | 0.923 | 0.983 (0.972–0.994) |

**Pre-push rustdoc builds.** Two other agents pushed through the pre-push hook while E's jobs ran,
each compiling rustdoc for about 15 s: `feat/1354-default-engine` at 07:41:46 UTC, inside the void
session (attempt 30, flagged `compiler process(es)`), and `perf/1655-interreduction-team` at
08:42:59, whose rustdoc output was written 08:42:38–08:42:44, inside the re-run. In the re-run
the two flagged attempts are those adjacent to it: 11 (08:42:19.9–22.5, clock rule) and 12
(08:42:23.4–36.9, compiler); the job then waited until 08:43:38. Each excluded attempt takes its
pair with it, so the one unflagged attempt within 25 s of the build (10, Z0 on mq-full-11-s0,
ending 08:42:18.9) is already out of every ratio. No unflagged attempt is excluded. The adoption
job (07:52–08:24) saw no push and no compiler.

No interval lies wholly above 1.01: **the off-arm rule passes.** Both jobs carry `#1602` in their
context, the issue `chain.py` writes; they are E's.

**The adoption read** (job `31f1f3d27daf`, `manifest.py adoption`, 5 repetitions, 240 attempts,
none flagged, not void): Z0, then E's binary with `--no-keep-cascade`, `--keep-cascade`, and
`--keep-cascade --band-cascade`, at 1 and 8 workers on Eco-12 and the five kernel rows at 2³¹ − 1.

Z0 ÷ arm, above 1 faster:

| Row | E, 1 worker | E, 8 | E with the band, 1 | E with the band, 8 |
|---|--:|--:|--:|--:|
| Eco-12 | 0.994 | **1.388** (1.381–1.394) | 1.001 | **1.465** (1.223–1.481) |
| Eco-13 | 0.999 | **1.489** (1.474–1.507) | 1.001 | **1.683** (1.674–1.705) |
| Katsura-13 | 0.999 | 0.990 | 1.002 | 1.230 |
| Chandrasekhar-H 13 | 1.007 | 0.990 | 0.996 | 1.004 |
| dense MQ-12 | 0.997 | 0.999 | 1.003 | 0.999 |
| Noon-9 | 1.001 | 1.004 | 1.004 | 1.003 |

- **The gate passes on E's switch alone.** Both Eco rows clear 1.10 at 8 workers, each interval
  wholly above it. The guard is read on every kernel row at one worker and on the non-Eco kernel
  rows at eight: E ÷ Z0 is 0.993–1.010 there, the largest Katsura-13 and Chandrasekhar-H 13 at 8
  workers.
- **The effect is the switch's.** E off ÷ Z0 is 0.992–1.011 on all twelve cells; E off ÷ E on is
  1.379 and 1.495 on the Eco rows at 8 workers and 0.994–1.005 on every other cell.
- **Where nothing is kept, nothing moves.** Katsura-13 and Noon-9 abandon batches whose promoted
  rows end as elements (§4), and the switch costs them nothing measurable at 8 workers.
- **The two switches compose.** With both on, the band adds 1.127 on Eco-13 and 1.244 on
  Katsura-13 at 8 workers on top of E. On Eco-13 that is more than P read alone (1.085): with E the
  batches the band sweeps are no longer thrown away. The gate is decided on E's arm; whether the
  combined arm should count is the owner's question, not this note's.
- **Seconds** (medians, 8 workers): Eco-13 4.642 at Z0, 3.111 with E, 2.756 with both; Eco-12
  0.794, 0.572, 0.543.
- **Workers pay**, one worker ÷ eight on the same arm, ratio of medians, above 1 means eight is
  faster: Eco-13 0.743 at Z0, **1.106** with E, 1.249 with both; Eco-12 0.789, 1.096, 1.146. The
  plan's tier reads the untouched BabyBear rows at integration; these are development rows.
- Every basis digest is equal across the four arms and both worker counts.

**Bench time:** 55 of E's 90 minutes: 14 for the void off-arm session (07:38–07:52 UTC), 32 for the
adoption read (07:52–08:24) and 9 for the off-arm re-run (08:41–08:50). No corrective iteration was
spent.

## 6. What is left

- **The default.** The gate passes, so E merges adopted: `SigF4Options::keep_cascade` and
  `F4Reduction::signature_keep_cascade` are true at every preset. The commit that flips them
  changes the two defaults and nothing else the engine reads; §5's on arm is the same code with
  the flag given.
- **The 64-bit guard** reads the dispatcher at one worker at 2⁶⁴ − 59. It was not read for E: the
  dispatcher sets `parallel_cascade` only above one worker (`dispatch.rs`), so at one worker the
  switch is not reached and the run is the off arm's, which the off-arm rule passed. The
  one-worker cells of §5 agree, 0.994–1.007.
- **The combined arm.** The gate is decided on E's switch alone. With P's band on as well,
  Katsura-13 reads 1.230 at 8 workers and Eco-13 1.683; whether that arm should reopen P's
  disposition is for the owner.
- **Katsura's case.** A batch with a promoted element still runs the cascade whole and then the
  redo. Keeping the outcomes before the first promoted element, or stopping the cascade there,
  is a different build; on the rows counted it is worth at most 6.4% of Katsura-12's products
  and 0.35% of Katsura-13's.
- **The research instruments.** `research-abandon-census` and `research-cascade-census` see a
  kept batch as one the cascade did not abandon.

## Instrument retired

The research features this note names (`research-abandon-census`, `research-cascade-census`) left
the tree in #1303. `6f22e1e7` is the last commit that carried them; build from there to rerun a
figure that needs one.
