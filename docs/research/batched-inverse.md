# Batched-step inversion for the 254/255-bit fields (#1366)

**Verdict:** adopted. The supported wide moduli use batched-step inversion.

**Measured at:** `c408db3e`, `cargo test --release --lib time_inverse_against_the_oracle --
--ignored --nocapture`, three fresh processes, 2026-11-30 UTC, on an Apple M4 Pro laptop
(aarch64) under a load average of 6 to 12. This is a laptop reading: the deciding timings for the
gate belong on the bench host (x86-64), where they have not been taken.

## Decision

**Adopted.** `PrimeFieldElement256::inverse` takes `montgomery_256::batched_inverse`, Pornin's
optimized binary GCD (ePrint 2020/972, Algorithm 2), for any modulus of 226 to 255 bits, which
covers both provided fields. Narrower moduli, `Proth68Fr` among them, keep the binary extended
Euclid routine, which stays in the crate as the reference the new one is tested against.

How it works: 31 binary-GCD steps at a time run on 64-bit approximations of the two operands (their
low 31 bits, which are exact, and their high 33, which steer the comparisons). The accumulated
2x2 transition matrix is then applied to the full four-limb values once per batch. The
coefficients `u` and `v` are brought back into `[0, p)` by one 64-bit Montgomery reduction step
rather than a division, and the powers of two that this and the batch shifts leave behind are
removed at the end by one Montgomery multiplication against a compile-time table entry. The
routine is variable-time: it stops at the first batch that leaves `a` zero, at most 17 for a
255-bit modulus.

The width bounds are where one reduction step and one correction are enough. Above 255 bits,
`a f + b g` and the reduced `u` no longer fit in four limbs. Below 226 bits, the reduced value can
fall outside `(-p, 2p)`.

Bernstein–Yang divsteps (ePrint 2019/266), the issue's other candidate, was not prototyped,
because the first prototype cleared the gate.

## Results

ns per inversion over the same 4096 random nonzero operands, best of seven rounds within a
process; the range is over the three processes.

| Field | `ark-ff` 0.6 | binary (before) | batched (shipped) | vs binary | vs `ark-ff` |
|---|---:|---:|---:|---:|---:|
| BN254 Fr | 2178 (2178–2282) | 2064 (2053–2109) | **679** (678–693) | 3.04x | 3.21x |
| BLS12-381 Fr | 2177 (2148–2221) | 2080 (2076–2120) | **676** (675–691) | 3.08x | 3.22x |

The figures are medians of the three processes. `cargo bench --bench field_arithmetic --
isolated/inverse/p25` agrees: on 256 operands it went from 497 to 181 µs on BN254 and from 508 to
184 µs on BLS12-381 (2.7x).

## Against the gate

- **At or below `ark-ff`'s inverse on both fields:** met, at about a third of its time. `ark-ff`
  0.6 inverts by the classic binary extended Euclid, the same algorithm as the routine replaced
  here, and the two cost about the same.
- **At least 2x faster than the current routine:** met, at 3.0x to 3.1x.

## Correctness

`fields::montgomery_256::tests::test_batched_inverse_agrees_with_the_binary_inverse` checks the
batched routine against the binary one on 20,000 inputs per field. Among them are the edges
(1, 2, 3, p - 1, p - 2, p - 3), every power of two below the modulus, which is the input that needs
all `2 len(p) - 1` steps, and every run of ones. The oracle test
`fields::prime_field_256::tests::test_*_agrees_with_the_oracle` now goes through the batched
routine and checks inverse and division against `ark-ff` on 20,000 random cases per field. Both
pass in debug, so with overflow checks on, as well as in release.

## Not measured

- The bench host's x86-64 timings, which decide the gate there.
- The callers named in the issue. `batch_invert` does one inversion per batch and three
  multiplications per element, so on a 256-element batch the inversion was about a tenth of the
  work and the saving is bounded by that. Pivot normalisation in `src/linalg/` already multiplies
  by a precomputed inverse, and polynomial division inverts once per leading coefficient. Both
  are dominated by multiplication, so no end-to-end gain is claimed.
