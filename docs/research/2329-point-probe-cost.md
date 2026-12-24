# What the one-point probe costs on the AIR chain, and the two reads that were cheap to remove (#2329)

**Verdict:** adopted: the probe reduces a sparse copy of each generator and a monomial's support skips runs of zero exponents, which takes the AIR chain's point from 0.143 and 0.502 s to 0.062 and 0.173 s at heights 1 and 2 (0.43 and 0.35 of the default entry's call) with the same work count and the same verified point; what is left is two dense reads of the input, filed as #2339. Development figures, not a pinned read.
**Measured at:** `a8731311661e7d031d4dad2a2a76153b1ab6c6f9` (tag `measured/2329-probe-entry`, the default entry of #2331), `4774ce7247d1809eb13bd3bfa501bb518a9cd70c` (tag `measured/2329-probe-sparse-rows`) and `5c678e6d6446db6319efd72d0e86248a26bff1fd` (tag `measured/2329-probe-zero-runs`); `--release` builds of `m34_matrix` from a `git archive` of each commit, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, rustc 1.99.1.
**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs), 2026-12-24, under the exclusive benchlock on CPUs 8–39. **Development figures**: interleaved arms in one lock hold, five repetitions at heights 1 and 2 and three at heights 3 and 4, medians; not `tools/bench-job`.
**Records:** [`research/2329-point-probe/`](../../research/2329-point-probe/README.md), 66 replies.
**Issues:** #2329 (the point half of #2277), #2339 (what is left). The default this measures is [`m45-s-point.md`](m45-s-point.md)'s P1.

## 1. The work limit

`PointProbe::max_passes` bounds the probe by term evaluations, as a multiple of the input's term
count, and reads no clock. On the Poseidon2 AIR chain at BabyBear the probe's work is exactly two
passes at every height: one to index the generators, one reduction of each, and no root
extraction, since every generator is linear in its last unknown once the others are substituted.

| Height | Variables | Terms | Probe work | Limit (64 passes) |
|--:|--:|--:|--:|--:|
| 1 | 314 | 130,243 | 260,486 | 8,335,552 |
| 2 | 612 | 260,455 | 520,910 | 16,669,120 |
| 3 | 910 | 390,667 | 781,334 | 25,002,688 |
| 4 | 1,208 | 520,879 | 1,041,758 | 33,336,256 |

The default leaves a factor of 32 on this family. The count is the same on all three arms below:
neither change moves the meter.

## 2. Where the call's time went

The call of the default entry (arm `a`) is the probe: `point_stages.probe_ns` is the call to
within 0.1 ms on every row, and no basis is computed. The work count says two passes, but the
clock was paying for the representation. A `Monomial<N>` holds `N` exponents, so a term of the
height-1 system is 1,256 bytes with at most three of them nonzero (2.6 on average), and the probe read every
term's exponents three times: to build the incidence lists, to reduce each generator, and to
substitute the finished point into every generator. The last is the outcome rule's check and is
not optional. The harness repeats that substitution outside the call's clock and reports it as
`point_check_ns`, which gives the size of one such read: 60 ms of the 143 at height 1, 245 of
502 at height 2, 530 of 1,032 at height 3 and 917 of 1,656 at height 4.

## 3. Two changes

- **`b`, sparse rows.** The pass that builds the incidence lists also copies each generator to
  (variable, exponent) lists, and reductions read the copy. One dense read fewer.
- **`c`, runs of zeros.** `Monomial::support` skips sixteen zero exponents at a time, a test the
  compiler vectorizes, and `Monomial::eval` and the probe's copy are written on it. The two reads
  that remain cost the memory traffic and not a branch a variable. Up to sixteen variables the
  loop is the one it was.

Median call, ms. `b` was read in both sessions and agrees to 0.5%; the second is shown.

| Height | `a` | `b` | `c` | `b` ÷ `a` | `c` ÷ `a` | `point_check_ns`, `a` → `c` |
|--:|--:|--:|--:|--:|--:|--:|
| 1 | 143.1 | 116.0 | 61.8 | 0.81 | 0.43 | 59.7 → 28.4 |
| 2 | 502.1 | 369.6 | 173.3 | 0.74 | 0.35 | 245.3 → 83.4 |
| 3 | 1,032.4 | 753.4 | 325.6 | 0.73 | 0.32 | 529.7 → 157.0 |
| 4 | 1,655.7 | 1,260.6 | 517.7 | 0.76 | 0.31 | 917.1 → 247.9 |

Every reply is `found`, by `propagation`, `point_verified: true`. The complete route at the same
commit as `a` took 810 and 3,418 ms at heights 1 and 2 (one repetition each).

## 4. Against grobx

[`m45-s-point.md`](m45-s-point.md) read grobx's lex basis at 0.132 and 0.365 s at 32 threads on
heights 1 and 2, in publication mode, and the orchestrated point at 0.143 and 0.470 s. Arm `a`
here reads 0.143 and 0.502 s, so the two sessions agree at height 1 and this one is 7% slower at
height 2. Arm `c` is 0.062 and 0.173 s: 0.47 of grobx's figure at both heights, across two reads
that were not paired. That is an expectation for the integration read to confirm or correct, not
a result: the pinned comparison is M45's, on its own protocol.

## 5. What is left

In arm `c` the final substitution is still 46 to 48% of the call and the copy is most of the
rest: two streaming reads of 0.16 GB (height 1) to 2.5 GB (height 4) of exponents. The same
representation sets what is outside the call: the call's peak resident memory is 2.37, 8.22,
15.75 and 30.17 GB at heights 1 to 4, unchanged by either arm. #2339 has the two candidates, a
team for the two passes and a sparse term for wide rings, neither started.
