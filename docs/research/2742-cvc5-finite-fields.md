# cvc5's finite-field solver against Zeebra on satisfiability, witnesses and output uniqueness (#2742)

**Verdict:** adopted as an oracle for `zeebra::uniqueness`, run by hand; no adapter and no larger benchmark. On 228 questions over 56 circuits neither engine gave a wrong answer. Zeebra's gap is one of method: a single Gröbner basis stops on bit decompositions of 8 to 16 bits, which cvc5's `split` solver answers in milliseconds by a rule about bit sums. #2745 proposes propagation before the basis.

**Status:** laptop stage done, 2026-12-31. A pinned read is not warranted: the gaps are between an answer and none.

**Measured at:** Zeebra `0b0f3ac0607e3710c43ec628fea722b4040527fe`, cvc5 1.5.0 (`2a078f0`, GPL build).
Apple M4 Pro laptop, release build with thin LTO, one engine process at a time, least of three,
unpinned: every time is a **development figure**. Records, digests and recipe:
[`research/2742-cvc5-finite-fields/`](../../research/2742-cvc5-finite-fields/README.md).

## Summary

| Arm | Questions | Right | Closure only | No answer | Wrong |
|---|--:|--:|--:|--:|--:|
| Zeebra, library defaults | 228 | 146 | 17 | 65 | 0 |
| cvc5, default (`gb`) | 228 | 186 | – | 42 | 0 |
| cvc5, `--ff-solver=split` | 228 | 191 | – | 37 | 0 |

*Closure only* is §2. *No answer* is a 30 s timeout, a budget refusal or an unsupported question,
from a pass that ran eight cells at a time.

## 1. The tool

cvc5 is an SMT solver; its `QF_FF` logic decides Boolean combinations of polynomial equations over
a prime field. Only the `-gpl` release archives can: the BSD build answers "cvc5 can't solve field
problems since it was not configured with --cocoa". It therefore runs as a subprocess only
([`external-provenance-policy.md`](external-provenance-policy.md) §7).

`gb` computes one basis with CoCoA and searches it for a zero. `split` keeps two, one for the
linear and bit-sum part and one for the rest, and passes facts between them.

## 2. Which answers compare

| Question | Zeebra | cvc5 `sat` | cvc5 `unsat` |
|---|---|---|---|
| `witness`: inputs fixed, find the rest | `solve_one` | `Point` | `NoBaseFieldPoint`, `Inconsistent` |
| `invert`, `invert-none`: output fixed | `solve_one` | `Point` | the same |
| `at`: another output at this witness | `unique_at` | `Another` | `Forced`, `ForcedOverField` |
| `everywhere`: two runs, one input, two outputs | `unique_everywhere` | none | `true` |

`unique_everywhere`'s `false` is about the algebraic closure, so it is not evidence for cvc5's
`sat` and is not scored. The `extension` fixtures, `y(y² − c·x²) = 0` with `c` a non-square, show
why: Zeebra says `false`, and the true answer over the field is `unsat`.

In the other direction, `Forced` says more than cvc5's `unsat`, which covers the field only.

## 3. Fixtures and checks

Sixteen circuits are this repository's own ACIR, R1CS, AIR and halo2 fixtures, over BN254,
BabyBear, Mersenne31 and Pallas. Seven are over GF(7). The other 33 are seeded over BabyBear, BN254
and Mersenne31: bit decompositions, chains of squarings, random products, and the extension rows.
Each bug has a sound control: a missing bit constraint, a sign left free, an unchecked division.

- **`sat`:** all 332 witnesses were substituted into the original constraint rows, not the exported
  polynomials. All hold.
- **`unsat`:** of the 79 questions whose truth is `unsat`, both tools answered 61. One tool alone
  answered 14, one of them enumerated. For the remaining 13 the truth rests on the construction. Neither answered 4.
- **Truth:** every seeded second witness was checked. Every GF(7) question was enumerated. That
  enumeration caught one mislabelled fixture before the measured run, where both tools had
  contradicted the label and were right.

## 4. Where they differ

Process wall in seconds. Zeebra's process starts in about 0.01 s, and cvc5's in 0.02 to 0.03 s.

| Question | Variables | Zeebra | cvc5 `gb` | cvc5 `split` |
|---|--:|--:|--:|--:|
| `bb-bits-6/everywhere` | 7 | 0.051 | 3.843 | 0.020 |
| `bb-bits-8/everywhere` | 9 | 13.1 | timeout | 0.024 |
| `bb-bits-16/everywhere` | 17 | refused | timeout | 0.023 |
| `bb-bits-30/at` | 31 | refused | timeout | 0.022 |
| `bb-bits-31-alias/at` | 32 | timeout | timeout | timeout |
| `noir-logic/everywhere` | 39 | refused | timeout | 0.504 |
| `noir-sum/everywhere` | 28 | 0.014 | 0.311 | 0.313 |
| `bn-random-6/everywhere` | 10 | timeout | 0.629 | 0.336 |
| `bn-random-12/everywhere` | 16 | 13.5 | timeout | timeout |
| `bn-chain-8/invert-none` | 9 | 0.011 | 0.082 | timeout |
| `bn-extension/at` | 4 | 0.011 | 0.035 | timeout |
| `halo2-gadget/everywhere` | 141 | refused | timeout | timeout |

**Bit decompositions are the gap.** `split` has a rule for them: if two sums `Σ 2^i b_i` of bits
are equal and too short to wrap around the modulus, the bits are equal. The source at the pinned
release states that length condition, and the rows agree with it: 30 bits over BabyBear take
0.02 s, and 31 bits, where the rule may not fire, time out. Both single-basis engines stop on the
same rows, so this is the rule and not the basis code. `noir-logic` shows it on a compiled circuit,
since range checks lower to these sums.

**Positive dimension.** 34 of Zeebra's 65 missing answers are satisfiability questions with
infinitely many solutions, which `solve_one` refuses by contract. cvc5 answers most of them. This
matters for finding some witness of a circuit, and not for the uniqueness questions: `unique_at`
slices, and answered every seeded bug but the 31-bit one.

**Zeebra's side.** It decides that no base-field root exists where `split` searches the field
(`invert-none`, `extension/at`), and it alone proved the 12-gate circuits. On small circuits both
answer at process-start cost, and nothing there is worth timing.

## 5. What follows

1. **#2745:** propagate forced wires through defined wires and bit sums before computing a basis.
   That it would answer the rows above is a projection, not measured.
2. **cvc5 as an oracle:** #2745 should be checked against this harness. No `ExternalSolver` adapter,
   since cvc5 returns no basis.
3. **No bench-host stage.** A pinned ratio would not change either decision.
