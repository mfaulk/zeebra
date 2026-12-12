# Square roots over the 4-limb fields: three exponentiations in place of five (#1894)

**Verdict:** adopted: Tonelli-Shanks now takes `a^m` and `a^((m+1)/2)` from one exponentiation and tests a non-residue candidate through the `z^m` it needs anyway. `sqrt` is 1.6 times faster on BN254 Fr and BLS12-381 Fr with the same roots and the same rng draws, and stands at 2.5 times `ark-ff` where it stood at 3.9. #1894's gate of 1.5 needs the 2-Sylow generator kept between calls, which is not done.

**Status:** development read, 2026-12-12. #1894 stays open for the cached generator.

**Measured at:** `ed8318e69cec4769360d5dd11bac3518a5a2b05c` against a base built at
`825111ec5a437a7c36a8b8026065e95f7b693d5e` (same field sources as the change's parent). Bench host,
`--release`, rustc 1.99.1, `ark-ff` 0.6.0, pinned to one core with `taskset`, no reservation, three
processes per arm. Record:
[`research/1894-sqrt-exponentiations/`](../../research/1894-sqrt-exponentiations/README.md).

## Result

`examples/field_vs_arkworks.rs`, the `sqrt` row (operands are squares, so both arms run the whole
algorithm). Median over three processes.

| Field | Base | #1894 | New / base | Zeebra / ark, base | Zeebra / ark, #1894 |
|---|--:|--:|--:|--:|--:|
| BN254 Fr | 38.96 µs | 24.25 µs | 0.62 | 3.95 | 2.47 |
| BLS12-381 Fr | 45.26 µs | 29.09 µs | 0.64 | 3.87 | 2.49 |

`pow`, `mul` and `inverse` read within 1% of the base in the same processes.

## What changed

With `q - 1 = 2^s * m`, a call on a square used about five exponentiations of 8 µs each:

| Step | Before | Now |
|---|---|---|
| `t = a^m` and `root = a^((m+1)/2)` | two | one: `w = a^((m-1)/2)`, `root = a * w`, `t = root * w` |
| a non-residue `z`, two candidates expected | a Legendre symbol each | none: a candidate's `z^m` is squared `s - 1` times, which is the same test |
| `c = z^m` | one | one per candidate, two expected |

So five became three. The same candidates are accepted in the same order, so the root and the
rng's position after the call are what they were; a test holds `sqrt` to the earlier algorithm on
five fields.

## What is left

- **The generator.** `ark-ff` reads `z^m` from its field constants and spends one exponentiation
  where Zeebra spends three. Keeping it per field takes a cache keyed by type, and Zeebra's field
  traits carry no `'static` bound to key one on, so that is an API decision. A cached generator
  would also stop a two-adic field's `sqrt` from drawing on the rng at all, which changes what a
  seeded caller sees downstream.
- **`pow`** is 1.30 times `ark-ff` on x86-64 (#1392), and every exponentiation here pays it.
