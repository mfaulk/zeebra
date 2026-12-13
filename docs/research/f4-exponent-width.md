# How wide are conventional F4's temporary monomials? (#1939)

**Verdict:** reference — test six support slots on the AIR chains. Four would
overflow during pair construction. Keep the narrow controls on the current path.

**Measured at:** `d44a8541` with the private probe from `9f1016eb`, Apple M4 Pro,
macOS arm64, 2026-12-13. [Counts and replay](../../research/1939-width/README.md).
No timings or resident memory measurements.

## The pair update sets the support requirement

The [AIR attribution](1909-air-chain-attribution.md) found batches of degree at
most three. That bound misses a temporary value. When inserting a lead, the
[pair update](../../src/grobner/pairs.rs) forms and stores its least common
multiple (LCM) with each earlier lead **before** filtering coprime pairs.
Two disjoint squarefree cubics have a squarefree LCM of degree six even
when the product criterion prevents that pair reaching a matrix.

In the table, each triple gives the largest single exponent, the most
variables with nonzero exponent (support), and the largest total degree.
These are independent maxima. The chains use BabyBear. The four controls
use GF(2147483647). Products include shifts, and LCMs include candidates
that never reach elimination.

| Row | N | Input | Product | LCM | Reduced output | Overall |
|---|---:|---|---|---|---|---|
| AIR 1 | 314 | 3/3/3 | 3/3/3 | 3/6/6 | 1/1/1 | 3/6/6 |
| AIR 2 | 612 | 3/3/3 | 3/3/3 | 3/6/6 | 1/1/1 | 3/6/6 |
| AIR 3 | 910 | 3/3/3 | 3/3/3 | 3/6/6 | 1/1/1 | 3/6/6 |
| AIR 4 | 1,208 | 3/3/3 | 3/3/3 | 3/6/6 | 1/1/1 | 3/6/6 |
| Cyclic-7 | 7 | 1/7/7 | 13/7/13 | 12/7/21 | 12/5/12 | 13/7/21 |
| Katsura-11 | 11 | 2/2/2 | 12/7/12 | 11/10/20 | 11/6/11 | 12/10/20 |
| Planted MQ-12 s12 | 12 | 2/2/2 | 4/4/4 | 4/7/8 | 1/1/1 | 4/7/8 |
| Planted MQ-16 s16 | 16 | 2/2/2 | 5/5/5 | 5/8/9 | 1/1/1 | 5/8/9 |

The current chain generator uses 16 + 298h variables. Height three has
910 variables and height four supplies the 1,208-variable case requested
in #1939. All eight reduced bases matched a build without the constructor
hooks. Input and basis digests also matched [#1935](../../research/1935-f4-remainder-clocks/README.md)
on both shared chains, Katsura-11 and planted MQ-16.

## What to try

Budget a four-byte header for support length and cached degree and four bytes
per slot for a u16 variable index, a u8 exponent and padding. Six slots cost
28 bytes against 1,256 bytes for 314 u32 lanes and 2,448 for 612.
A dense byte vector with one degree byte would take 315 and 613 bytes.
These are payload calculations only. A mask, alignment of the enclosing
object, allocation and the public input and output representations all
affect resident memory.

All four narrow controls exceed six slots. At their observed maxima, even
a list sized to the observed support would need 32, 44, 32 and 36 bytes respectively,
against 8, 12, 13 and 17 for byte lanes with degree. This comparison gives
no throughput crossover. Keep the controls on u32 for the first experiment.
Test the fixed list on the wide rows with checked construction. A degree
cap on selected batches alone cannot justify skipping overflow checks.
Check support, indices, exponents and cached degree before narrowing,
including on LCMs. On refusal restart in the original representation
with the remaining budget. No wrapping or truncation.

## Coverage

The private runner uses one worker and conventional grevlex F4. It scans
input and output, and during the call observes `Monomial::new`, univariate
construction, successful multiplications, ordinary LCMs and the fused
LCM/support calculation. LCMs also appear in the constructor counts.
Quotients cannot raise any of the three maxima relative to their dividend.
Failed division scratch values are discarded. Each row runs in its own
process, with counters reset after parsing.

This is a census of the named fixtures. It gives lower bounds on what a
future representation must hold. No production type or routing rule changed.
The engine prototype, order and overflow tests, broader equality corpus,
crossover and bench-host guards remain open in #1939.
