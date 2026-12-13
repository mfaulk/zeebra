# One elimination block per permutation round (#1976)

**Verdict:** rejected. Round blocks cost 21× the grevlex point task on Poseidon2 and hit the row limit on Feistel-MiMC. The existing two-block order saved 13% on the latter fixture.

**Measured at:** `10e2dc88`, Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0
release without LTO, unpinned. The second stage adds a private comparator.
[All splits and timings](../../research/1976-blocks/tables.md) ·
[Records, code and replay](../../research/1976-blocks/README.md)

## Which boundaries are competitive?

Take the T-PT1 models in their original variable order. Consecutive blocks
contain the S-box inputs for each round, with the free inputs representing
the first round. Compare the prefix first and use grevlex within both blocks.
Run conventional F4 with its recommended matrix limits and a ten-second
cooperative wall budget. The screening cost is basis time alone, giving each
split full credit for potentially avoiding conversion. The reference is
grevlex F4 plus adaptive FGLM. All nine splits completed in three repetitions.

* **Poseidon2 RF2 RP2 seed 0, KoalaBear.** The four groups have sizes 2, 1,
  1 and 16. Splitting after 2, 3 or 4 variables took 6.74–6.89 s against
  453 ms for the reference. Each produced the same reduced polynomial set
  as grevlex, with a peak matrix of 3,774 × 4,020 and maximum column degree
  12. Matrix dimensions alone miss the time difference.
* **Feistel-MiMC r7, GF(2⁶⁴ − 59).** Each round contributes one variable.
  All six splits passed the 2× screen at 0.14–20.34 ms against 92.65 ms.
  Grevlex builds no matrix. The splits peak in area at split 4 with
  8,148 × 10,235. The maximum column degree grows from 9 to 2,187 even
  though the largest selected pair degree stays at 3. The final split
  returns the same polynomial set as the converted lex basis.

## Does a block per round help the point task?

The MiMC screen justified a private k-block prototype. Compare successive
grevlex blocks until one differs. This preserves multiplicativity and
well-ordering by the finite lexicographic product construction. A reduced
basis in this order need not be a lex basis. Repeat the reference in the
same build and charge conversion when needed, then run the same seeded
root search against the original equations.

| Model and order | Median basis | Median conversion | Median extraction | Median total |
|---|---:|---:|---:|---:|
| Poseidon2 grevlex | 207 ms | 242 ms | 10 ms | 461 ms |
| Poseidon2 four blocks | 9,402 ms | 281 ms | 10 ms | 9,693 ms |
| MiMC grevlex | 0.08 ms | 92 ms | 478 ms | 571 ms |
| MiMC split 6 | 18 ms | skipped | 477 ms | 495 ms |
| MiMC seven blocks and built-in lex | row limit | — | — | — |

Poseidon2 takes longer even before conversion. Its converted basis matches the
reference at quotient dimension 729. On MiMC, grevlex on one variable is
ordinary exponent order, so seven singleton blocks give exactly lex. Both
hit the 200,000-row cap before the first matrix was built in all eight runs
each. A refusal says nothing about the existence of a point.

For MiMC split 6 the first six variables form **one** grevlex block. In all
eight runs the reduced basis digest matched the reference lex digest at
dimension 2,187. This allowed direct extraction on this input. Even here,
root search consumes most of the call. Both fixtures have no base-field
point on the reference and every completed point route agrees. The driver
checks any point against the original generators, but neither fixture
exercises a positive return. A general route would need a standalone check
that the output permits direct extraction. The timing assumes that property
is known for this fixture and excludes the reference digest comparison.

The two-block observation belongs with [route selection in #1188](https://github.com/mfaulk/zeebra/issues/1188).
Neither family warrants a new k-block solver route.
