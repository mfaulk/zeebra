# #997: fewest-terms reducers with the FL order, gated to dense quadratic grevlex input

**Verdict:** pending (filled in after the read).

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
