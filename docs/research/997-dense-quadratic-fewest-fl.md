# #997: fewest-terms reducers with the FL order, gated to dense quadratic grevlex input

**Verdict:** rejected as a default: `dense_quadratic_fewest_fl` stays opt-in after M45's pinned read ([`m45-s-conventional.md`](m45-s-conventional.md) §2; final table in [`m45-s-combined.md`](m45-s-combined.md) §5). Blocking row: `mq-random-10-s3`, 1.046, 1.101 and 1.062 of off at 1, 8 and 32 workers. When written: Opt-in behind `F4Reduction::dense_quadratic_fewest_fl`, awaiting the pinned A/B on the bench host. Rule v2 (§1a) admits every non-degenerate `mq-random` and `mq-full` row and refuses every control, where the work is the shipping rule's to the count. On the admitted rows the pair cuts elimination products to 0.76–0.94 of shipping, except held-out `mq-random-10-s3`, where it costs 1.10. Development wall ratios at 1 / 4 workers: MQ10 0.74 / 0.86 (GF(2³¹−1)) and 0.70 / 0.83 (GF(32003)), `mq-random-10-s3` 1.03 / 1.13, controls 0.99–1.02. Basis digests are identical on every row that completes (MQ10 under lex stops on the default limits in both arms). **Regime gate: mixed on held-out rows; dispatch gate: pass by construction.**

**Measured at:** Zeebra `25a15efb` (rule v2; tag `measured/997-dense-quadratic`). `m33_qualify` (SHA-256 `4621c38330ec25c3…`) and `small_prime_work` (`9f9efe9882a81d9c…`; v1 counts from `558c81a280d9e063…` at `afde1ec7`, tag `measured/997-dense-quadratic-v1`), built `--release`, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, rustc 1.99.1. Threadripper PRO 5995WX, unpinned, no CCD reservation, beside other sessions at load average 6–8: **development figures**. Counts are serial and machine-independent.

**Records:** [`research/997-dense-quadratic-fewest-fl/`](../../research/997-dense-quadratic-fewest-fl/README.md).

**Issue:** #997, candidate W of [`m33-msolve-attribution.md`](m33-msolve-attribution.md) §8, deferred by
#1011 ([`m34-qualification.md`](m34-qualification.md) §7) and re-labelled conditional under #1195's
convention (`docs/guide/development.md`, *Gating a performance candidate*). This is the laptop stage:
the rule behind a switch, counts and a development A/B. The pinned A/B is bench-host work.

## 1. Pre-registration

Written and committed before any count or timing in this note was read.

**Kind.** Conditional. The mechanism is the option pair `ReducerSelection::FewestTerms` +
`BatchOrder::FaugereLachartre`, unchanged; what is new is the rule that admits it.

**The rule** (`F4Reduction::admits_dense_quadratic`, frozen here). Under
`F4Reduction::dense_quadratic_fewest_fl`, conventional F4 runs the pair when all of these hold, and
the shipping rule (first-applicable, forward order) otherwise:

1. the order is grevlex;
2. the largest total degree over the generators is exactly 2;
3. nonzero generators ≥ variables that appear;
4. terms ≥ 1/4 × (nonzero generators × C(v + 2, 2)), the monomials of degree ≤ 2 in the `v`
   appearing variables, one set per generator.

Properties read: degree, generator and appearing-variable counts, and term count. Nothing reads a
family name or the variable count alone. Cost: one pass over the generators' terms.

**Development row.** MQ10 = `mq-random-10-s1` (the row M33 and #1011 read), GF(2³¹−1) and GF(32003).

**Held-out MQ rows (regime).** `mq-random-10-s2`, `mq-random-10-s3`, `mq-random-11-s1`,
`mq-random-12-s1`, `mq-full-10-s1`, `mq-full-11-s1`, at GF(2³¹−1). The rule is expected to admit
each; a held-out row it refuses is reported as such, and the regime gate is untested on it.

**Controls (dispatch gate, rule applied).** Cyclic-8 (both fields), Katsura-10, Eco-10, Noon-8;
MQ10 under grlex and lex. **Held-out non-MQ controls:** Katsura-11, Reimer-6 and `mq-planted-10`
(quadratic but sparse). The rule is expected to refuse every control, so its work there is the
shipping rule's by construction; the counts confirm it.

**What is counted.** Per row and arm, serial and machine-independent: whether the rule admits the
row, coefficient products and matrix rows over the run (`small_prime_work`, `research-work`), and
the basis digest. Arms: shipping (switch off) and the switch on.

**Development A/B.** 1 and 4 workers, `m33_qualify --engine f4` against `--engine mq-fewest-fl`,
both from one `--release` binary, interleaved and paired, reported as ratios (switch on ÷
shipping) with medians. A loaded shared host, no CCD reservation: development figures, deciding
nothing.

**Basis digests.** Identical between the arms on every row, or the rule is wrong.

## 1a. Amendment: rule v2, declared before any `mq-random` outcome was read

The v1 rule above **refused the development row**. MQ10's terms fill 0.147 of their monomials, not
the quarter v1 assumed: a third of the drawn terms are constants and a third linear, and those
merge. Every `mq-random` row reads 0.139–0.200, Katsura-10/11 0.136/0.125 and Cyclic-8 0.161 (§3),
so density alone cannot separate MQ from Katsura. Under v1 the switch therefore changed nothing on
any `mq-random` row, and no count of the mechanism on one has been read. It admitted
`mq-full-10-s1` and `mq-full-11-s1`, whose counts were read under v1 (§3).

**Rule v2** (frozen here; this is what ships):

1. the order is grevlex;
2. **every** nonzero generator has total degree exactly 2 (Katsura's linear generator, and Cyclic,
   Eco, Noon and Reimer's higher degrees, refuse);
3. nonzero generators ≥ appearing variables;
4. terms ≥ 1/10 of the monomials of degree ≤ 2, one set per generator (planted MQ, at 0.04–0.09,
   refuses).

**Held-out MQ rows under v2:** `mq-random-10-s2`, `mq-random-10-s3`, `mq-random-10-s4`,
`mq-random-11-s1`, `mq-random-11-s2`, plus `mq-full-10-s1` and `mq-full-11-s1` (read under v1).
`mq-random-12-s1` is dropped: it is the unit ideal (a constant generator; basis `{1}`, zero
products), so it measures nothing. `mq-random-10-s4` has one linear generator, so v2 is expected
to refuse it; it is kept and reported. Controls are unchanged.

## 2. What changed

`F4Reduction::dense_quadratic_fewest_fl` (off at every preset). `f4_run` resolves it once against
the generators (`F4Reduction::resolved_for`): where `F4Reduction::admits_dense_quadratic` holds,
the run uses `ReducerSelection::FewestTerms` and `BatchOrder::FaugereLachartre`; elsewhere the
group's own settings, unchanged. Under `GradedEngine::Adaptive` it applies wherever the dispatch
hands the input to conventional F4. `small_prime_work --dense-quadratic` and
`m33_qualify --engine mq-fewest-fl` select it; `small_prime_work` also reports the admission.

## 3. Counts (serial, machine-independent)

`small_prime_work`, grevlex, GF(2³¹−1) unless marked. Products are coefficient products over
every batch's forward and backward passes; rows are matrix rows summed over batches. "On" is the
switch on (rule v2); a refused row runs the shipping options, so its equality is by construction
and the run confirms it.

| Row | Role | v1 share | Admits (v2) | Products off | Products on | Ratio | Rows ratio | Basis |
|---|---|---:|---|---:|---:|---:|---:|---:|
| `mq-random-10-s1` (MQ10) | development | 0.147 | yes | 2,761,823,462 | 2,096,579,559 | **0.759** | 0.856 | 446 |
| MQ10 / GF(32003) | development | 0.147 | yes | 2,761,694,942 | 2,094,806,068 | **0.759** | 0.856 | 446 |
| `mq-random-10-s2` | held-out MQ | 0.161 | yes | 3,277,623,923 | 2,505,236,457 | **0.764** | 0.901 | 399 |
| `mq-random-10-s3` | held-out MQ | 0.200 | yes | 5,047,435,545 | 5,540,449,935 | **1.098** | 1.078 | 423 |
| `mq-random-10-s4` | held-out MQ | 0.148 | no (linear generator) | 0 | 0 | — | — | 1 |
| `mq-random-11-s1` | held-out MQ | 0.170 | yes | 61,956,687,061 | 56,417,224,267 | **0.911** | 0.954 | 891 |
| `mq-random-11-s2` | held-out MQ | 0.139 | yes | 35,153,836,522 | 28,126,078,647 | **0.800** | 0.989 | 753 |
| `mq-full-10-s1` | held-out MQ | 1.000 | yes | 2,767,140,944 | 2,597,239,197 | **0.939** | 1.000 | 426 |
| `mq-full-11-s1` | held-out MQ | 1.000 | yes | 20,376,984,524 | 18,980,362,906 | **0.931** | 1.000 | 767 |
| Cyclic-8 | control | 0.161 | no | 2,940,808,149 | 2,940,808,149 | 1.000 | 1.000 | 372 |
| Cyclic-8 / GF(32003) | control | 0.161 | no | 2,940,633,078 | 2,940,633,078 | 1.000 | 1.000 | 372 |
| Katsura-10 | control | 0.136 | no | 487,084,742 | 487,084,742 | 1.000 | 1.000 | 272 |
| Eco-10 | control | 0.097 | no | 70,640,087 | 70,640,087 | 1.000 | 1.000 | 203 |
| Noon-8 | control | 0.200 | no | 51,839,475 | 51,839,475 | 1.000 | 1.000 | 1338 |
| Katsura-11 | held-out control | 0.125 | no | 4,556,348,797 | 4,556,348,797 | 1.000 | 1.000 | 537 |
| Reimer-6 | held-out control | 0.250 | no | 39,149,680 | 39,149,680 | 1.000 | 1.000 | 95 |
| `mq-planted-10` | held-out control | 0.038 | no | 50 | 50 | 1.000 | 1.000 | 15 |

`mq-random-10-s4` (like the dropped `mq-random-12-s1`) is the unit ideal: one drawn generator is a
constant, so the run is trivial and the refusal costs nothing. Under grlex and lex the rule refuses
every row by its first clause (unit test `test_the_switch_on_refused_input_keeps_the_shipping_rule`).

**Reading.** On six of the seven non-trivial held-out MQ rows the pair cuts products by 6–24%; on
`mq-random-10-s3` it adds 10% products and 8% rows. Nothing the rule reads tells `s3` apart: its
share (0.200) is the highest of the `mq-random` rows, and every generator is quadratic. On `s3` the
matrices grow too (rows 1.08), so the loss is not only in elimination order; why fewest-terms
widens this row's closure is not established here.

## 4. Development A/B (wall, ratios)

`m33_qualify`, one binary, `--engine f4` against `--engine mq-fewest-fl`, fresh process per call,
5 pairs per cell in ABBA order, ratio = on ÷ off of the in-process call time. Unpinned on a shared
host, so the spread is wide; these decide nothing.

| Row | Order | 1 w median [min, max] | 4 w median [min, max] | Shipping s (1 w / 4 w) |
|---|---|---|---|---|
| MQ10 | grevlex | **0.738** [0.718, 0.739] | **0.855** [0.816, 0.879] | 4.48 / 1.50 |
| MQ10 / GF(32003) | grevlex | **0.704** [0.697, 0.722] | **0.834** [0.812, 0.836] | 5.83 / 1.70 |
| `mq-random-10-s2` | grevlex | **0.741** [0.728, 0.746] | **0.843** [0.823, 0.851] | 5.17 / 1.60 |
| `mq-random-10-s3` | grevlex | **1.026** [0.981, 1.067] | **1.127** [1.091, 1.141] | 8.80 / 2.65 |
| `mq-full-10-s1` | grevlex | **0.915** [0.909, 0.917] | 0.985 [0.941, 1.112] | 3.78 / 1.25 |
| Cyclic-8 | grevlex | 0.996 [0.994, 1.029] | 0.999 [0.998, 1.017] | 4.65 / 1.90 |
| Cyclic-8 / GF(32003) | grevlex | 1.001 [0.996, 1.002] | 0.995 [0.975, 1.006] | 5.75 / 2.15 |
| Katsura-10 | grevlex | 0.992 [0.931, 1.004] | 1.005 [1.004, 1.031] | 0.78 / 0.30 |
| MQ10 | grlex | 1.021 [0.959, 1.040] | 1.007 [0.992, 1.034] | 4.39 / 1.39 |

Every pair's two basis digests (`basis_m33`) are equal. The refused rows' spread (0.93–1.04) is
the host's noise floor: the two arms run identical options there. MQ10 at 4 w reads 0.86, close to
M33's 0.911 [0.894, 0.930]; the 1 w read, which M33 did not score, is larger at 0.74.

**Digests on the rows outside the A/B** (one call per arm at 4 w; seconds are single unpaired
calls, context only):

| Row | Order | Digest, both arms | Shipping s | Switch on s |
|---|---|---|---:|---:|
| `mq-random-11-s1` | grevlex | `1d70b2059832cb4b…` | 37.77 | 34.94 |
| `mq-random-11-s2` | grevlex | `c50eb84eae9ce809…` | 18.37 | 15.58 |
| `mq-full-11-s1` | grevlex | `fc620ace990ddbb1…` | 7.76 | 7.60 |
| Katsura-11 | grevlex | `9906d99eff56d054…` | 2.03 | 2.03 |
| Eco-10 | grevlex | `5fe7d44dddc932f4…` | 0.09 | 0.09 |
| Noon-8 | grevlex | `fc4293e91b365bd9…` | 0.83 | 0.83 |
| Reimer-6 | grevlex | `24dad9b1106eefc4…` | 0.07 | 0.07 |
| Katsura-10 | grlex | `ba3f057544bc7d05…` | 0.63 | 0.64 |
| MQ10 | lex | — (both arms stop on the default matrix limits) | 0.45 | 0.42 |

MQ10 under lex stops on a default limit in both arms, identically; it has no digest to compare.

## 5. Gates, as far as the laptop stage can score them

- **Dispatch gate: pass by construction.** The rule refuses Cyclic-8, Katsura-10/11, Eco-10,
  Noon-8, Reimer-6, planted MQ and every grlex or lex row; their counts are the shipping rule's
  exactly. The rule's cost is one pass over the generators' terms.
- **Regime gate: mixed.** MQ10 and five of six non-trivial held-out MQ rows gain (products 0.76–0.94;
  wall 0.70–0.92 at 1 w where measured), and `mq-random-10-s3` loses (products 1.10, wall 1.03 /
  1.13). The rule's properties do not predict the loss. Under #1195 a pinned read that confirms
  the `s3` loss would leave W opt-in on this rule; a finer property, or a per-batch fallback,
  would be a new candidate.
- **For the pinned A/B:** MQ10 and `mq-random-10-s2`/`s3` at 1 / 4 / 8 w, n = 9, plus
  `mq-random-11-s1`/`s2`, whose wall was not read here; `s3` decides whether the regime gate holds.

## 6. Uncertain

- The bilinear family (`DispatchFeatures::sparse_bilinear`'s rows) is quadratic and above the
  tenth, so the rule admits dense bilinear input. It was not measured here.
- The `mq-random` family draws its term count per generator, so its density is broad (0.139–0.200
  over seven seeds); a held-out set of seven rows is small for a loss on one of them.
