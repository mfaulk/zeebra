# First-point orchestration under a shared wall budget (#1981)

**Verdict:** adopted as the default point entry by #2329, on the bench-host read of [`m45-s-point.md`](m45-s-point.md) (0.14–0.18 of the complete route's call on the AIR chain, at worst 1.02× on six controls), with the probe under a work limit and the projection probe removed; laptop read 12.5–19x on the AIR chain, 0.98–1.02x elsewhere.

The orchestrator matched its complete route on every row where neither cheap route applies, and a
stop now binds inside F4's setup, cutting the worst overrun of a 1 ms wall from 1.5 s to 0.13 s.

**Measured at:** `f51dd22f855b610ed7baf37bd1108fa875a31a59`; the "before" column of the overrun
table ran the same instrument against the library at `386d4000`. AMD Ryzen Threadripper PRO
5995WX, Linux, rustc 1.99.1, release, unpinned on a shared host (load average about 3.5, no CCD
reserved). The entry point itself was implemented at `20b2fe6181e3403d295488db504f0b6a5e04362e`.
[Records and reproduction](../../research/1981-first-point/README.md).
The [guide](../guide/solving-systems.md#seeking-one-point-under-a-wall-budget)
shows the opt-in entry point. Existing solver defaults are unchanged.

## What the report establishes

The propagation and fill-gated projection attempts can establish a point.
A negative result from either is inconclusive for dispatch. The final route
starts from the original generators and can distinguish the unit ideal from
a finite system with no base-field point. Exhausting time anywhere, including
during root search, cannot establish either certificate.

The projection route is #1978's fill-gated elimination at the default
`FillGate` (`max_growth = 1.0`), not blind `eliminate_affine`; a unit test pins
that a substitution blind elimination would make is refused there.

The initial allowance per probe is one fiftieth of the system budget. This is
a tuning choice.

## Where a stop binds

Each route receives its share as a clock. Propagation and the gated
elimination poll it per generator and per step, FGLM at its safe points and the
root search per step, as #2193 built them. F4 had only `max_wall_time`, read
once per batch after the first; the route's clock now also reaches F4 as a
cancel. Conventional F4 polls a cancel per generator while normalising the
input, per element while seeding the pair queue (both new here), during
symbolic preprocessing and before each elimination. The signature engine polls
it before its first batch and after each.

What can still finish late is one uninterruptible unit: the signature dispatch
scan, one matrix elimination or signature batch, one FGLM step between safe
points, or one root extraction. A late answer is discarded and its time charged.

Worst overrun of five runs past the wall the caller gave, in milliseconds:

| Row | 1–16 ms walls, before | 1–16 ms walls, after | 10–90% of a complete solve, after |
|---|---:|---:|---:|
| AIR chain 1 | 389 | 35 | 110 |
| AIR chain 2 | 1,547 | 126 | 387 |
| Dense planted MQ, GF(31), n = 10 and 14 | 0.8 (n = 10 only) | 1.3 | 11.5 |
| Poseidon2 CICO R_F = 2, R_P = 2, KoalaBear s0, s1 | 2.0 | 0.6 | 12.8 |
| Poseidon2 CICO R_F = 2, R_P = 2, Goldilocks s0 | 11.2 | 8.3 | 28.0 |

The AIR remainder at small walls is the dispatch scan over 314 and 612
variables. Mid-solve, it is a single elimination or conversion step: 387 ms is
4% of chain 2's 9.6 s solve. Off the AIR chain every overrun was under 30 ms.
The unit tests allow 100 ms in a debug build, against a setup that ran for
3.2 s before this change.

## Development read: time to a verified point

Median of five runs per arm, in rotating order, grevlex F4 then FGLM for both arms. `complete` is
the same entry point with `probe_limit` zero.

| Row | Outcome | Complete (ms) | Orchestrated (ms) | Ratio |
|---|---|---:|---:|---:|
| AIR chain 1 | point, from propagation | 1,954 | 156 | 0.080 |
| AIR chain 2 | point, from propagation | 9,555 | 504 | 0.053 |
| Dense planted MQ, GF(31), n = 8 | point | 2.71 | 2.65 | 0.978 |
| Dense planted MQ, GF(31), n = 10 | point | 7.26 | 7.28 | 1.002 |
| Dense planted MQ, GF(31), n = 14 | point | 67.4 | 67.3 | 1.000 |
| Dense MQ, GF(31), n = 10, unplanted | inconsistent | 5.32 | 5.39 | 1.014 |
| Poseidon2 KoalaBear s1, s6, s7 | point | 512–516 | 514–515 | 0.997–1.006 |
| Poseidon2 KoalaBear s0, s2, s3 (no-point seeds) | no base-field point | 512–518 | 516–521 | 1.000–1.007 |
| Poseidon2 Goldilocks s0–s3 | point | 4,516–4,536 | 4,516–4,550 | 0.998–1.005 |

On every row where neither probe applies, both probes return `Inapplicable`
in under 0.02 ms and the ratio is the spread of two identical solves. Neither
cheap route fires on a P row here, so these rows test only the regret side of
the rule. MinRank d = 3, q = 8 was not run.

## Adoption test

Compare total elapsed time through verification against the same strategy
with both probes disabled. Hold out entire families under #1995. Include
both Poseidon2 fields, dense controls, both AIR chains, planted MQ over
GF(31), MinRank at d=3 and q=8, and the no-point seeds. Require at most
1.05 times baseline time on every P row and a twofold win on one family.
Count failed probes and overruns. The development read above is not that
test: it is unpinned, on a loaded host, and not held out.
