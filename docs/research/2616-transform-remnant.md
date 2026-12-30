# #2616: the transform tree's loss just past each power of two

**Verdict:** adopted. The transform tree lost just past each power of two because it chose the
transform by a product's length alone, so the small remnant node, multiplied into the `2^k` one at
the top, paid for a `2^(k+1)`-point transform. A tree product now stays on Karatsuba while its
shorter operand is below half the transform threshold, which is the rule the library's product
dispatch already applies. At `2^k + 1` points interpolation goes from 3–10% behind the flat tree to
4–9% ahead over BN254, BLS12-381, Pallas `Fr` and Goldilocks, at every `k` read from 9 to 13. With
the loss closed, the wide tier's aarch64 interpolation floor comes down from 336 to 208 points.
Results are byte-identical. These are development figures.

**Measured at:** Zeebra `7fdcbe46` (new) against `d9fdab76` (base, origin/main at the branch
point). Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0, `--release` (Thin
LTO, 16 codegen units), one worker, unpinned and unreserved, 2026-12-29. The gate's load average
ran from 4.6 to 26, because another session was building, and the confirmation's from 3.4 to 4.5.
Every ratio comes from one process with its arms interleaved. Records:
[`research/2616-transform-remnant/`](../../research/2616-transform-remnant/README.md).

**Issue:** #2616, from #2598 ([`2598-wide-dispatch-floor.md`](2598-wide-dispatch-floor.md) §3).
**Follow-ups:** #2594 (x86, where every tier dispatches and KoalaBear's floor becomes 1025).

## 1. The cause and the change

When `n = 2^k + r`, the tree pairs the first `2^k` leaves into a complete subtree and carries the
`r`-leaf remnant up beside it. At the top, `TransformKernel::mul_monic_into` (build) and
`mul_add_into` (combine) form a `(2^k + 1) × (r + 1)` product. Both decided by product length
against the threshold (128 coefficients for 8-byte and wider elements), so with `r = 1` the
combine ran four forward transforms and one inverse transform of `2^(k+1)` points. Karatsuba, blocked on
the short operand, costs about `2^k r^0.58`.

`TransformKernel::uses_transform_for(short, len)` now also asks for `short >= threshold / 2 + 1`,
which is `product::past`'s condition that the short operand's square reaches the crossover.
`mul_add_into` takes the shortest of its four operands.

## 2. Choosing the floor

A probe build ([`probe.patch`](../../research/2616-transform-remnant/probe.patch)) read the short
floor from the environment and forced the dispatch floor to 0. Medians of 3 interleaved rounds,
flat / transform tree over BN254 (`records/explore/p1`, `p4`). A floor of 1 is the base rule:

| n | 1 | 17 | 33 | **65** | 129 | 257 |
|---:|---:|---:|---:|---:|---:|---:|
| 129 | 0.770 | 0.955 | 0.956 | 0.941 | 0.952 | – |
| 257 | 0.852 | 1.035 | 1.030 | 1.030 | 0.994 | – |
| 288 | 0.946 | 0.946 | 0.991 | 1.025 | 0.999 | – |
| 513 | 0.924 | 1.063 | 1.063 | 1.071 | 1.039 | – |
| 544 | 0.986 | 0.983 | 1.024 | 1.049 | 1.039 | – |
| 1024 | 1.064 | 1.060 | 1.063 | 1.088 | 1.051 | – |
| 1056 | 0.986 | 0.988 | 1.028 | 1.055 | 1.034 | – |
| 2304 | 1.037 | – | – | 1.039 | 1.029 | 0.982 |
| 4097 | 0.960 | – | – | 1.060 | 1.047 | 1.024 |
| 8193 | 0.964 | – | – | 1.062 | 1.048 | 1.029 |

65 is best or level everywhere. A lower floor leaves remnants of 32 losing (544, 1056). A higher
one sends the tree's own balanced 64 × 64 products to Karatsuba and costs 1–4% at powers of two.
BLS12-381, Pallas and Goldilocks agree (`p2`, `p3`).

With the floor at 65 the transform tree is level with or ahead of the flat tree from about 208
points on every wide field (0.998–1.031 at 208, 1.008–1.036 at 216), and 0.97–0.99 at 192–200
(`p2`). So `INTERPOLATION_FROM[2]` goes from 336 to 208. Goldilocks still reads 0.97–0.99 from 208
to 336 (`p3`), so its floor stays at 384.

## 3. The gate

`ab.sh` alternates base and new, 3 runs each. The gate is `max(1, base flat/route) / new
flat/route`, so above 1 means the new route is slower than the better of the old route and the
flat tree. Interpolation, flat/route base → new (gate) from `records/gate-summary.txt`:

| n | BN254 | BLS12-381 | Pallas | Goldilocks |
|---:|---:|---:|---:|---:|
| 208 | 1.007 → 0.997 (1.010) | 1.004 → 0.992 (1.012) | 1.000 → 1.013 | 1.000 (flat) |
| 240 | 1.007 → 1.028 | 1.008 → 1.032 | 1.003 → 1.040 | – |
| 256 | 0.999 → 1.010 | 0.997 → 1.024 | 1.003 → 1.042 | 0.999 (flat) |
| 257 | 1.005 → 1.023 | 1.006 → 1.029 | 1.001 → 1.044 | 1.000 (flat) |
| 512 | 1.066 → 1.067 | 1.073 → 1.068 | 1.072 → 1.072 | 1.045 → 1.046 |
| 513 | 0.910 → 1.058 | 0.939 → 1.087 | 0.933 → 1.068 | 0.903 → 1.042 |
| 544 | 0.992 → 1.058 | 1.003 → 1.060 | 0.992 → 1.062 | 0.972 → 1.051 |
| 1025 | 0.940 → 1.072 | 0.954 → 1.072 | 0.944 → 1.036 | 0.933 → 1.046 |
| 1056 | 0.994 → 1.053 | 1.003 → 1.064 | 0.993 → 1.059 | 0.983 → 1.046 |
| 2049 | 0.953 → 1.059 | 0.970 → 1.053 | 0.952 → 1.051 | 0.947 → 1.047 |
| 4097 | 0.960 → 1.063 | 0.967 → 1.154 | 0.957 → 1.059 | 0.957 → 1.045 |
| 8193 | 0.963 → 1.067 | 0.970 → 1.062 | 0.964 → 1.054 | – |
| 16 384 | 1.058 → 1.074 | 1.039 → 1.059 | 1.054 → 1.058 | 1.060 → 1.053 |

Below 336 the base route was the flat tree, so a base ratio near 1 there is noise between identical
arms. In the gate run, four cells read above 1.02, at a load average up to 26: interpolation at 192
over BLS12-381 (1.021, the flat tree in both builds) and at 2048 (1.175, base 1.066 against new
0.907), BN254 at 320 (1.025), and BLS12-381 evaluation at 16 384 (1.121, a route this change does not
reach). A confirmation run at load 3.4–4.5 (`records/confirm-summary.txt`) read 2048 at 0.999–1.007,
320 at 0.997–1.006 and evaluation at 16 384 at 0.997–1.000, and put the gate at most 1.023 at
192–208: 1.020 at 208 over BLS12-381, and 1.023 at 200 over BN254, where both builds run the flat
tree. Evaluation keeps the flat tree on aarch64, and its gate is within 0.975–1.03 elsewhere.

## 4. What did not change

- **Narrow tiers on aarch64.** KoalaBear never dispatches. Goldilocks keeps 384, and at 384 and
  every power of two its gate is within 0.999–1.013.
- **x86.** The rule applies there too, keyed on each tier's threshold: 65 for 8-byte and wider
  elements and 1025 for 4-byte ones. KoalaBear's 1025 is unread, and #2594 has the bench host.
- **Results.** Both routes return the same polynomial. The tests compare the transform tree with
  the Karatsuba tree at `2^k + r` for `k` = 7 to 9 and nine values of `r`, over Goldilocks and BN254.
