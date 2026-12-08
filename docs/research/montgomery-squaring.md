# Dedicated Montgomery squaring for the 4-limb fields (#1365)

**Verdict:** adopted. Montgomery squaring uses the dedicated eight-limb square.

**Measured at:** `92ebf260`, `cargo run --release --example field_square`, five fresh processes,
2026-11-30 UTC, on an Apple M4 Pro laptop (aarch64) under a load average of about 6. This is a
laptop reading: the deciding timings for the gate belong on the bench host (x86-64), where they
have not been taken.

## Decision

**Adopted.** `montgomery_256::square` computes the eight-limb square with each cross product
`a[i]*a[j]` once (ten limb products where `mul` takes sixteen), then reduces it in a separate pass.
`FiniteField::square` is a new hook, `self * self` by default; `PrimeFieldElement256` overrides it
and both of `pow_limbs`'s walks call it. Every other field keeps `self * self`, so nothing else
changes.

The hook was added rather than kept private because the gate's second half, a gain on `pow`, can
only be reached through `pow_limbs`, which is a provided method of the trait.

## Results

Median of five per-process minima, ns per operation; the range is over the five processes.

| Field | Kernel | `mul_self` | `square` | `ark_square` | `ark_mul_self` |
|---|---|---|---|---|---|
| BN254 Fr | `square_chain` (latency) | 11.26 (11.25–11.27) | **10.94** (9.86–10.97) | 13.90 (12.88–14.06) | 10.69 (9.67–10.82) |
| BN254 Fr | `square_map` (throughput) | 9.84 (9.24–10.20) | **8.45** (8.38–8.55) | 8.51 (8.51–8.62) | — |
| BLS12-381 Fr | `square_chain` (latency) | 10.53 (10.19–10.58) | **9.66** (9.36–10.20) | 12.65 (12.59–12.80) | 9.92 (9.47–9.93) |
| BLS12-381 Fr | `square_map` (throughput) | 9.25 (8.83–9.28) | **8.81** (8.77–8.82) | 8.96 (8.92–9.08) | — |

`a^(p-2)`, about 254 squarings and 127 multiplications, ns per exponentiation:

| Field | `mul_self` walk | shipped `pow_limbs` | `ark_ff` `pow` |
|---|---|---|---|
| BN254 Fr | 5167 (5162–5232) | **5059** (5047–5072), 0.979x | 5066 (5059–5084) |
| BLS12-381 Fr | 5406 (5261–5413) | **5180** (5168–5197), 0.958x | 5221 (4743–5270) |

## Against the gate

- **Squaring at or below `ark-ff`'s:** met on this machine. Throughput is at parity on BN254 and
  slightly ahead on BLS12-381; latency is ahead on both, because `ark-ff`'s portable `square`
  (no `asm` here, and none exists on aarch64) loses to its own `mul` on the dependent chain.
- **A measurable gain on `pow`:** 2.1% on BN254 and 4.2% on BLS12-381, outside the run-to-run
  range of each.

Against `mul(a, a)` the squaring is 0.97x (BN254) and 0.92x (BLS12-381) on latency and 0.86x and
0.95x on throughput.

One thing the numbers say that the gate does not ask: `ark-ff`'s `mul(a, a)` is a little faster
than this squaring on the latency chain over BN254 (10.69 against 10.94). That is likely `ark-ff`'s
no-carry multiplication, which applies when the modulus leaves the top bit spare (both fields here
do) and which `montgomery_256::mul` does not use. It is a separate question from squaring, and a
candidate for the same treatment.

## Not measured

`sqrt` end to end; it is `pow_limbs` throughout, so its gain is bounded by the `pow` row's. The
bench host's x86-64 timings, which decide the gate there; if the squaring loses to `mul(a, a)` on
that target, the override is one method to delete.

## Reproducing

```text
cargo run --release --example field_square
```

Every arm is checked against `ark-ff` (square and `pow`, on 4096 random operands and 0, 1, p - 1)
before any timing. The correctness tests are `fields::prime_field_256::tests::*square*`, which
include the 2-limb `Proth68Fr` against `ark-ff` at two limbs.
