# M41 laptop controls for square MQ, planted MQ, bilinear and Katsura conversion (#1443, #1449, #1450, #1452)

**Measured at:** `4f4e5618` for the full release runner, `86e13bf1` for the conversion
diagnostics in a release build with only the control shapes. Apple silicon, macOS 15.7.3,
unreserved development attempts.

**Verdict:** reference.

The catalog generator reproduced the frozen identities for all 26 rows in these four
families. For the square-MQ rows each equation had every linear and quadratic monomial and a
nonzero constant. At both wide primes, seed zero at 14 and 16 variables also matched the
frozen wide-corpus generators term for term. No 13-variable row exists in that older corpus.
The frozen 31-bit MQ-13 digest agrees with the M36 panel's input digest.

The planted GF(31) rows have twice as many equations as variables and all linear and
quadratic monomials. The generator draws nonzero coefficients uniformly and computes each
constant by evaluating the nonconstant terms at the point drawn from seed `n`. The manifest
confirms that no field equations were adjoined. For the affine bilinear rows, every term had
degree at most one in each block under the declared split, and each equation had at least
one cross-block product. The generator uses full support and plants the constant, with the
same seeds and block order as the census.

The trials used Adaptive with eight workers, a 360 s cooperative budget and admission limits
derived from 12 GiB. The laptop has no Linux RSS counter for that option to check. The raw
replies and reproduction commands are in [the control records](../../research/1443-laptop-controls/README.md).

| Control | Task | Laptop result |
| --- | --- | --- |
| Square MQ-13 at 2³¹ − 1 | T-GB | Reduced grevlex basis with 2,708 elements. Exact msolve 0.11.0 ran out of its 240 s budget. |
| Planted MQ-18 at GF(31) | T-GB | Reduced grevlex basis with 18 elements, digest equal to exact msolve 0.11.0. Its staircase contains one standard monomial. |
| Planted MQ-18 at GF(31) | T-PT1 | Found a point. Independent substitution gave zero in all 36 original equations. |
| Affine bilinear 7 + 7 at 2³¹ − 1, seed 1 | T-GB | Reduced grevlex basis with 3,886 elements. Singular 4.4.1p5 ran out of its 120 s budget, so independent digest verification remains open. |
| Katsura-13 at 2⁶⁴ − 353 | T-GB-conv | Grevlex completed. Conversion stopped at the 20,000,000 reducer-entry limit in batched border construction. |

At Katsura-13 the explicit conversion control confirmed `D = 4096`. Adaptive built one
operator with 4,115,963 stored entries and reported `DenseOperator` before scalar Wiedemann
started. The subsequent classical operator construction hit the border limit. The same
typed stop occurred with the dimension limit derived from 12 GiB. The border limit is
separate from the dimension and operator-storage caps.

The campaign trials from MQ-14, dense planted MQ-20, bilinear 8 + 8 and Katsura-14 onward
still need the bench host. These runs establish the laptop controls without a performance
comparison or a tier promotion.
