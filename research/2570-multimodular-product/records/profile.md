# `try_multiply_multimodular` at 2^16 over 2^64 − 59, macOS `sample`

`univariate_primitives run` on the harness's `p64m59 mulfft n=65536` job (two operands of 65 537
coefficients, a product wrapped onto 2^17 points), `reps=600`–`1000`, sampled for 6–8 s at 1 ms.
Thin LTO, 16 codegen units, one worker. Shares of the samples inside
`try_multiply_multimodular_with`; the 64-bit primes from `f120a46d` (the multiplication path is
the same at `6bdbc5ad`), the small primes from the head of #2570 before its documentation edits.

| part | 64-bit primes (3) | small primes (5) |
|---|--:|--:|
| transforms (2 forward + 1 inverse per prime) | 79% | 61% |
| domain tables (`powers_of`, one per prime) | 7% | 6% |
| lift, pointwise product, output, allocation | 2% | 14% |
| Garner: mixed-radix digits | 12% (one pass) | 8% |
| Garner: reduction into `F` | (in the above) | 8% |
| call time | 18.2–18.5 ms | 8.2–8.3 ms |

Per prime, the 64-bit residue products took 1 176 (Goldilocks) and 1 605–1 609 (the two
Montgomery primes) samples of 5 075; each small-prime residue product takes about 970 of 5 789.
The first small-prime build recombined coefficient by coefficient and spent 22% in Garner, latency
bound on the chain of digits; taking a digit at a time over blocks of 256 coefficients halved it.
An indirect call per coefficient through `WordRepresentation::raw` was replaced by
`PrimeFieldElement32::raw` (2%).
