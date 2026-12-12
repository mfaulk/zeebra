# Square roots over the 4-limb fields: one exponentiation in place of five (#1894)

**Verdict:** adopted: `sqrt` on BN254 Fr and BLS12-381 Fr is 1.22 and 1.27 times `ark-ff`, where it stood at 3.9, which meets #1894's gate of 1.5. Two changes: Tonelli-Shanks takes `a^m` and `a^((m+1)/2)` from one exponentiation, and the wide fields keep a generator of the 2-Sylow subgroup as a compile-time constant. The second stops `sqrt` drawing on its rng on those fields.

**Status:** development reads, 2026-12-12.

**Measured at:** `ed8318e69cec4769360d5dd11bac3518a5a2b05c` against a base built at
`825111ec5a437a7c36a8b8026065e95f7b693d5e` (same field sources as the change's parent). Bench host,
`--release`, rustc 1.99.1, `ark-ff` 0.6.0, pinned to one core with `taskset`, no reservation, three
processes per arm. Record:
[`research/1894-sqrt-exponentiations/`](../../research/1894-sqrt-exponentiations/README.md).

## First step: three exponentiations in place of five

`examples/field_vs_arkworks.rs`, the `sqrt` row (operands are squares, so both arms run the whole
algorithm). Median over three processes.

| Field | Base | #1894 | New / base | Zeebra / ark, base | Zeebra / ark, #1894 |
|---|--:|--:|--:|--:|--:|
| BN254 Fr | 38.96 µs | 24.25 µs | 0.62 | 3.95 | 2.47 |
| BLS12-381 Fr | 45.26 µs | 29.09 µs | 0.64 | 3.87 | 2.49 |

`pow`, `mul` and `inverse` read within 1% of the base in the same processes.

## What the first step changed

With `q - 1 = 2^s * m`, a call on a square used about five exponentiations of 8 µs each:

| Step | Before | Now |
|---|---|---|
| `t = a^m` and `root = a^((m+1)/2)` | two | one: `w = a^((m-1)/2)`, `root = a * w`, `t = root * w` |
| a non-residue `z`, two candidates expected | a Legendre symbol each | none: a candidate's `z^m` is squared `s - 1` times, which is the same test |
| `c = z^m` | one | one per candidate, two expected |

So five became three. The same candidates are accepted in the same order, so the root and the
rng's position after the call are what they were; a test holds `sqrt` to the earlier algorithm on
five fields.

## The generator as a constant

**Measured at:** `934f942078988bf75245de150e4644b2ffd0db85` against its base
`5ea457bc2eb84c90ce963a31490c416aa980d016` (`main`), same host and conditions as above, three
processes per arm. Files: `raw-sylow/` in the record.

| Field | Base | Constant generator | New / base | Zeebra / ark, base | Zeebra / ark, new |
|---|--:|--:|--:|--:|--:|
| BN254 Fr | 24.36 µs | 11.94 µs | 0.49 | 2.48 | 1.22 |
| BLS12-381 Fr | 29.00 µs | 14.79 µs | 0.51 | 2.48 | 1.27 |

`pow`, `mul` and `inverse` read within 2% of the base in the same processes.

`KnownOrder::two_sylow_generator` is a hook with default `None`. The 4- and 6-limb prime fields
return `z^m` for the least non-residue `z` from 2, computed by a `const fn` per modulus
(`montgomery_256::two_sylow_generator`), so there is no cache and no `'static` bound. With it a
call is one exponentiation and the correction loop.

What a caller sees change on those fields: `sqrt` draws nothing from its rng, and it may return
the other of the two roots. A test holds it to the earlier algorithm up to sign, and to an
untouched rng. Fields without the hook (word-size primes, extensions) are held to the earlier
root and rng position exactly, as before.

## What is left

- **Word-size and extension fields** still search for a non-residue on every call. Their
  exponentiations are short, and none has a `sqrt` row against a comparand.
- **`pow`** is 1.30 times `ark-ff` on x86-64 (#1392), and every exponentiation here pays it.
