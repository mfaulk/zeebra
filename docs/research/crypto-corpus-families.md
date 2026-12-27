# The public cryptographic corpus for M41: families, fields and the frontier rule (#1731)

**Status:** done, 2026-12-07. Reduced-round Poseidon2 at Goldilocks, KoalaBear and 2^31 − 1 and
Feistel-MiMC at 2^64 − 59 are admitted, each below a published attack. Anemoi, and every
permutation model at BabyBear and BN254, are not admitted. MQ, bilinear and MinRank gain rows at
the M41 fields. No timing is reported here. Added 2026-12-24 (#1854): seeded Feistel-MiMC rows,
and which of them have a base-field point at 6 to 9 rounds (§7). Added 2026-12-26 (#2478):
two-variable slices of every admitted model as resultant-route rows (§8).
**Verdict:** reference

M41 package K. The rows are in `research/1442-campaign/manifest.json`; the generators are
`tools/permutation_corpus.py`, `sig_f4_study --generate` and `m33_qualify`; the smoke record is
`research/1731-crypto-corpus/`. Nothing here was read from, or checked against, a private
repository: the permutation models were written from the published specifications named below.

## 1. The frontier rule

A permutation model is a constrained-input constrained-output (CICO) system: some inputs of the
permutation are fixed, some outputs are required to be zero, and the unknowns are the remaining
inputs. Solving one at full rounds is an attack on the primitive. So each model records the best
published attack on that primitive at that field, and a rung is generated only strictly below it.

- `tools/permutation_corpus.py frontier` prints the table below as JSON.
- `permutation_corpus.refusal(name, field)` is the rule in code. `record` raises on a refused
  rung, and `tools/campaign_manifest.py check` refuses a manifest that names one.
- A rung at or past the reference is **not attempted here**. A model with no reference is **not
  admitted**.

### Admitted

| Model | Field | Reference attack | Source | How the citation was checked | Rungs admitted |
|---|---|---|---|---|---|
| Poseidon2, t = 16, d = 3, CICO-2 | KoalaBear | The bounty instance R_F = 6, R_P = 4, solved by a resultant-based attack | Bak, Bariant, Boeuf, Hostettler, Jazeron, *Claiming bounties on small scale Poseidon and Poseidon2 instances using resultant-based algebraic attacks*, [ePrint 2026/150](https://eprint.iacr.org/2026/150) | Abstract page, and the [Poseidon initiative page](https://www.poseidon-initiative.info/), which gives the round numbers and lists the instance as claimed. **The paper body was not read.** | R_F ≤ 6 and R_F + R_P < 10 |
| Poseidon2, t = 16, d = 5, CICO-2 | 2^31 − 1 | The bounty instance R_F = 6, R_P = 1, same attack | ePrint 2026/150 | As above. The page also lists R_P = 4 as claimed; no write-up of it was read, so the weaker bound is the one used. | R_F ≤ 6 and R_F + R_P < 7 |
| Poseidon2, t = 8, d = 7, CICO-1 | Goldilocks | The bounty instances R_F = 6, R_P = 7, 8 and 10, solved by univariate root finding with Graeffe transforms | Zhao and Ding, [ePrint 2025/950](https://eprint.iacr.org/2025/950); Sanso and Vitto, [ePrint 2025/937](https://eprint.iacr.org/2025/937) | The initiative page lists the three as claimed in April and May 2025 and R_P = 13 as open. Both abstract pages were read; **neither names the instances it solved, and the paper bodies were not read.** | R_F ≤ 6 and R_F + R_P < 16 |
| Feistel-MiMC, exponent 3, CICO-1 | 2^64 − 59 | A root of a degree 3^17 polynomial, implemented | Bariant, Bouvier, Leurent, Perrin, *Algebraic Attacks against Some Arithmetization-Oriented Primitives*, ToSC 2022(3), 73–101, [doi:10.46586/tosc.v2022.i3.73-101](https://doi.org/10.46586/tosc.v2022.i3.73-101) | **Paper read.** Table 1 marks r = 6, 10, 14 and 18 as implemented and r = 22 as estimated. | rounds < 17 |

- **The Feistel-MiMC round count is by degree, not by the paper's r.** The paper skips the first
  round, so its r-round attack solves a polynomial of degree 3^(r−1). The reference code's
  constrained output after r rounds has degree 3^r in the free input, and this generator does not
  skip a round. The largest implemented degree is 3^17, so a rung here is admitted when its own
  degree is below that: fewer than 17 rounds.
- **2^31 − 1 is not one of the issue's four fields.** It is M41's W31 development field and a
  bounty field, so it is admitted beside KoalaBear.
- **The manifest stays far below these bounds**: R_F = 2 with R_P ≤ 5 for Poseidon2, and at most 10
  rounds of Feistel-MiMC.

### Not admitted

| Model | Field | Why |
|---|---|---|
| Poseidon2 | BabyBear | No published attack on a reduced-round instance at this field was found. The bounty instances are over KoalaBear, 2^31 − 1 and Goldilocks. |
| Poseidon2 | BN254 | None found. The 256-bit bounty instance is the original Poseidon over BLS12-381. |
| Feistel-MiMC | BabyBear, KoalaBear, Goldilocks | No published parameter set or attack. The bounty instance is over 2^64 − 59. |
| Feistel-MiMC | BN254 | circomlib publishes a parameter set (exponent 5, 220 rounds). No published reduced-round attack at this field was found. |
| Anemoi | all four | The attacks that were carried out are at one 55-bit prime, t = 2, exponent 3: 11 of 21 rounds in Bariant, Boeuf, Briaud, Hostettler, Øygarden, Raddum, *Improved resultant attack against arithmetization-oriented primitives*, CRYPTO 2025 ([HAL hal-05233805](https://hal.science/hal-05233805), read), after 7 rounds (ePrint 2024/347) and 8 rounds (Yang et al., ASIACRYPT 2024; cited from the CRYPTO 2025 paper, not read). None is at a panel field. |

"None found" is the result of a search on 2026-12-07, not a proof of absence. #1747 asks the owner
whether Anemoi is admitted at the attack's own prime, or under a field-independent reference. No
Anemoi generator was written.

## 2. Parameters and where they come from

| Model | Source | Revision | What was reproduced |
|---|---|---|---|
| Poseidon2 | [HorizenLabs/poseidon2](https://github.com/HorizenLabs/poseidon2), `poseidon2_rust_params.sage` (MIT or Apache-2.0) | `055bde3f4782731ba5f5ce5888a440a94327eaf3` | The Grain LFSR, the round constants, the external matrix and the internal diagonal. The port yields the repository's published Goldilocks t = 8 tables, and the permutation gives its known answers at Goldilocks t = 12 and BabyBear t = 24. |
| Feistel-MiMC | The 2021 bounty's reference code in [zkfriendlyhashzoo](https://extgit.isec.tugraz.at/krypto/zkfriendlyhashzoo) (MIT) | `e69d08f612f8534ef60651cb01fc326b67230ec1` | Round constants from SHAKE128 over `"FeistelMimc"` and the modulus as 16 little-endian bytes, the last constant zero. Five known answers match (22, 25, 30, 35 and 40 rounds). |

- **A reduced-round instance has its own constants.** The Grain stream is seeded with the round
  numbers, so `(R_F, R_P) = (2, 3)` is not a prefix of the full instance. This is what the
  reference script does when given those round numbers, and it is how the bounty instances were
  made.
- **One check of the reference script is not ported.** The script accepts an internal diagonal
  only if the matrix passes a minimal-polynomial condition and three subspace-trail algorithms.
  The port applies the first and not the other three. On the tables that could be compared
  (Goldilocks t = 8) the first accepted candidate is the published one. For KoalaBear and
  2^31 − 1 at t = 16 no published table was compared, so a diagonal there could differ from the
  script's if the script would have rejected the first candidate on the unported checks. The
  system is still a well-defined Poseidon2-shaped instance; whether it is bit-for-bit the
  script's is **unverified** at those two fields.
- **The KoalaBear and 2^31 − 1 instances are not the bounty instances.** The bounty used its own
  generated constants; these are the reference script's for the same (p, t, d).

## 3. The model

The S-box-input model, one unknown per S-box input that is not affine in earlier unknowns:

- The first k unknowns are the free inputs, k being the number of constrained outputs: 1 at
  Goldilocks and for Feistel-MiMC, 2 at the 31-bit fields. The other free inputs of the statement
  are fixed to `seed · j`, so two seeds are two instances of one shape. The bounty's Feistel-MiMC
  statement leaves no other input free, so its row has no seed; §7 adds one.
- Every equation has the S-box degree. The equations are the S-box definitions in order, then the
  constrained outputs.
- Poseidon2 at R_F = 2 has `k + t + R_P` unknowns: 9 + R_P at Goldilocks, 18 + R_P at the 31-bit
  fields.
- **Feistel-MiMC's input is already a grevlex Gröbner basis**: the leading terms are the pure cubes
  of distinct unknowns. The grevlex task is trivial, so its rows are conversion (`T-GB-conv`) and
  point (`T-PT1`) rows of quotient dimension 3^r.

`tools/test/permutation-corpus-test.py` checks the equations against the verifier's permutation
by forward substitution: an input and its S-box inputs satisfy the definitions, and the remaining
residuals are the constrained outputs.

## 4. The verifier

`tools/permutation_models.py verify --model MODEL --point X1,...` evaluates the permutation on the
statement's inputs and exits 0 when the constrained outputs are zero, 1 when they are not, and 2
on a request it cannot read. It shares the parameter generation with the equation generator and
none of the equation code. The committed points in `tools/test/fixtures/permutation-points.json`
are accepted, and each one with any single coordinate moved is rejected.

**A `T-PT1` row may have no base-field point.** A CICO instance with as many constraints as free
inputs has about one rational solution on average and can have none; Feistel-MiMC at r = 2, 4, 5,
6 and 7 has none, and r = 3 has two. The smoke rows were chosen to have one. For a larger row the
answer is either a point the verifier accepts or a shown empty rational variety, and which is not
known before the run. For Feistel-MiMC it is now known through 9 rounds (§7).

## 5. The other families

| Family | Issue | What #1731 adds | Split |
|---|---|---|---|
| Square dense MQ, `mq-full-N-s0` | #1443 | Twins at BabyBear, 2^64 − 59 and Goldilocks | by field |
| Planted dense MQ, m = 2n, `mq-dense-N-sN` | #1450 | Rows at 2^31 − 1, BabyBear, 2^64 − 59 and Goldilocks; a second seed of two GF(31) rungs | by field; by seed at GF(31) |
| Planted half-density MQ, `mq-half-N-sS` | #1450 | The GF(2) ladder | by seed |
| Affine bilinear, `bilinear-KxL-s1` | #1449 | Twins at BabyBear, 2^64 − 59 and Goldilocks | by field |
| MinRank, gamba `-31` fixtures | #1451 | The `-15` fixtures' integers over 2^31 − 1 | confirmation |

- **Fields:** 2^31 − 1 and 2^64 − 59 are development, BabyBear and Goldilocks confirmation, as the
  plan's §5 has them.
- **GF(2) has no full-density row.** With one nonzero coefficient, every full-density polynomial
  is the same one. `dense_mq_shaped` now refuses that and accepts GF(2) below full density, so the
  GF(2) family is the half-density planted row, which is a uniform random quadratic system with a
  planted root. The field equations `x² = x` are not added: the row is the system as generated,
  so its basis is the ideal's over GF(2) and not the Boolean one.
- **Square dense MQ is not generated at GF(31) or GF(2)** by `m33_qualify`, and no row was added.
- **`dense_mq_shaped` accepts any prime below 2^64.** It refused 2^63 and above; the sampling is
  unchanged, so every existing digest is.
- **None of the MQ rows is a Fukuoka MQ Challenge instance**, and none of the MinRank rows is a
  parameter set of a submitted scheme (`minrank-fixtures.md`).
- **R8, the circuit relation, is not in this package.** It needs a new export against a Plonky3
  checkout and the plan's two rejection checks: #1746.

## 6. Smoke

One small rung of each family and field, Zeebra (`m34_matrix`, 4 workers) beside one comparand:
Singular 4.4.1 below 2^31, certified grobx 0.202.1 above. The reduced grevlex bases are compared
by their `reduced-basis-v1` digest. Record: `research/1731-crypto-corpus/`. Nothing was timed.

| Row | Unknowns | Equations | Basis | Quotient dimension | Comparand | Bases agree | Also |
|---|---:|---:|---:|---:|---|---|---|
| `mq-full-8-s0@babybear` | 8 | 8 | 128 | 256 | Singular | yes | |
| `mq-full-8-s0@w59` | 8 | 8 | 128 | 256 | grobx | yes | |
| `mq-full-8-s0@goldilocks` | 8 | 8 | 128 | 256 | grobx | yes | |
| `mq-dense-8-s8@m31` | 8 | 16 | 8 | 1 | Singular | yes | |
| `mq-dense-8-s8@babybear` | 8 | 16 | 8 | 1 | Singular | yes | |
| `mq-dense-8-s8@w59` | 8 | 16 | 8 | 1 | grobx | yes | |
| `mq-dense-8-s8@goldilocks` | 8 | 16 | 8 | 1 | grobx | yes | |
| `mq-half-8-s8@gf2` | 8 | 16 | 8 | 1 | Singular | yes | |
| `bilinear-3x3-s1@babybear` | 6 | 6 | 28 | 20 | Singular | yes | |
| `bilinear-3x3-s1@w59` | 6 | 6 | 28 | 20 | grobx | yes | |
| `bilinear-3x3-s1@goldilocks` | 6 | 6 | 28 | 20 | grobx | yes | |
| `gamba-minrank_d_2_p_2_q_3_r_2-31` | 2 | 3 | 5 | 12 | Singular | yes | |
| `poseidon2-rf2-rp0-s0@goldilocks` | 9 | 9 | 30 | 49 | grobx | yes | |
| `poseidon2-rf2-rp0-s0@koalabear` | 18 | 18 | 71 | 81 | Singular | yes | |
| `poseidon2-rf2-rp0-s0@m31` | 18 | 18 | 273 | 625 | Singular | yes | |
| `feistel-mimc-r4@w59` | 4 | 4 | 4 | 81 | grobx | yes | lex conversion completes |
| `pt-feistel-mimc-r3@w59` | 3 | 3 | 3 | 27 | grobx | yes | point accepted; each mutation rejected |
| `pt-poseidon2-rf2-rp1-s0@goldilocks` | 10 | 10 | 78 | 343 | grobx | yes | point accepted; each mutation rejected |
| `pt-poseidon2-rf2-rp0-s3@koalabear` | 18 | 18 | 71 | 81 | Singular | yes | point accepted; each mutation rejected |

- **19 of 19 agree.** A Poseidon2 row's quotient dimension is d^(k·L), for S-box degree d, k free
  inputs and L S-box layers: 7² and 7³ at Goldilocks, 3⁴ at KoalaBear, 5⁴ at 2^31 − 1.
- **The KoalaBear point row is seed 3.** Seeds 0, 1, 2 and 5 of that shape have no base-field
  point, and seeds 3, 4 and 6 have one (§4).
- **Only the smoke rungs were run.** The larger rows are declared in the manifest with a tier and
  a task; none has a result, and which of them complete is the campaign's question.

## 7. Seeded Feistel-MiMC rows (#1854)

The bounty row `feistel-mimc-r<k>@w59` has a base-field point at 3 rounds and at no other count
from 2 to 9, and it takes no seed, so the replacement rule of
[`koalabear-point-seeds.md`](koalabear-point-seeds.md) had no next seed to give it. The 64-bit
half of the point task therefore had no row above quotient dimension 27.

**The variant.** `feistel-mimc-r<k>-s<seed>@w59`, seed from 1, fixes the second input to `seed`
where the bounty fixes it to zero: Perm(X, seed) = (Y, 0). The verifier's id is
`feistel-mimc-w59-r<k>-s<seed>`. It is the same permutation, constants and round count, and a
different statement: a point of a seeded row says nothing about the bounty instance. The
equations differ from the bounty row's in the constant terms only, so the shape, the quotient
dimension 3^k and the frontier rule (rounds < 17) are the same. The unseeded row is unchanged,
digest included, and `-s0` is not a row.

**Which rows have a point.** Counts of base-field points, by
`research/1854-feistel-mimc-seeds/root_count.py`: the degree of gcd(X^p − X, f) for the output
polynomial f of degree 3^k, computed with no Gröbner basis. Every root it found is accepted by
the verifier.

| Rounds | D = 3^k | bounty | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 729 | 0 | 1 | 1 | 1 | 2 | 1 | 0 | 0 | 1 |
| 7 | 2,187 | 0 | 1 | 0 | 1 | 3 | 2 | 0 | 1 | 1 |
| 8 | 6,561 | 0 | 2 | 1 | 1 | 3 | 0 | 1 | 1 | 2 |
| 9 | 19,683 | 0 | 1 | 1 | 0 | 0 | not counted | | | |

- **Zeebra agrees on the 13 rows it ran**, through the point pipeline's Zeebra arm: a verified
  point, the same first coordinate as a counted root, on r6 s1 and s2, r7 s1 and s3, r8 s1 and
  s2, r9 s1 and s2 and the bounty row at 3 rounds; no base-field point on r6 s6, r7 s2, r8 s5 and
  r9 s3. No other engine was run on a seeded row.
- **The distribution is the random one**, as for Poseidon2: 29 points over the 28 seeded rows
  counted, against 1 a row expected, and 7 empty rows against about 10.
- **Seed 1 has a point at every count from 6 to 9.** If seed 1 is kept as the confirmation seed,
  as the rule does for Poseidon2, the first other seed with a point is s2 at 6, 8 and 9 rounds
  and s3 at 7.

**Not done here.** No row is added to a campaign manifest: M45's is frozen, so admitting
`pt-feistel-mimc-r<k>-s<seed>@w59` rows, with their tier and split, is the next plan's step. The
bounty row at 4 to 9 rounds keeps its meaning as a time to decide that no point exists. Nothing
is timed.

## 8. Two-variable slices of the admitted models (#2478)

M47 package C. The bivariate resultant route takes two polynomials in two variables, and the CICO
systems above have more. A **slice row** (a `-slice` id) reduces a model row's statement to that
form by substitution; the generator is `tools/permutation_slice_corpus.py`, and the frontier rule
of §1 applies to the slice ids unchanged — `permutation_corpus.refusal` refuses a slice id at or
past its model's published attack, and `tools/campaign_manifest.py check` refuses a manifest that
names one. The rows are in the campaign manifest with lineage, task T-GB, on the model grid's
tiers, seeds and splits, at the rungs the build budget below admits.

**The slice, per statement.**

- **CICO-2** (Poseidon2 at KoalaBear and 2^31 − 1): the surviving unknowns are the two kept
  inputs `x1`, `x2`; the other inputs are fixed to the model's `seed · j`; the pair is the two
  constrained output words, evaluated symbolically.
- **CICO-1** (Poseidon2 at Goldilocks, Feistel-MiMC): one constrained output leaves a two-input
  slice as one equation in two unknowns, a curve, so the surviving unknowns are the free input
  `x1` and the first free output `y1`, and the pair is the constrained output word `f(x1)` and
  the reconstruction equation `y1 − out1(x1)`. The reference attacks of §1 are exactly this pair
  with `y1` eliminated; Feistel-MiMC's free output has degree 3^(r−1) after r rounds, the
  exponent of the §1 note.

**The contract** (in the terms of #1929): **point-preserving with reconstruction.** Every
auxiliary S-box variable of the model system is defined by an equation linear in itself, and
every fixed input by `x_i − c_i = 0`, so substituting them away is an exact ring isomorphism: the
slice ideal **is** the elimination ideal of the CICO system in the surviving variables, and every
slice point lifts to exactly one statement point. It is not ideal-preserving — the ring changes —
and a CICO-1 slice's `y1` coordinate is a reconstructed output, not an input: moving it is
rejected by the slice while the lifted statement is unchanged, which the tests assert.

**The verifier.** `tools/permutation_slice_corpus.py verify --row R --point X,Y` checks that the
pair vanishes and that the lifted input coordinates solve the statement, checked by the
independent permutation code of §4. The committed slice points in
`tools/test/fixtures/permutation-slice-points.json` are accepted, and each one with any single
coordinate moved is rejected, as M41 package K did for the statement points.

**The trade, and the build budget.** Substituting the auxiliary variables away buys two
variables at the price of degree: each slice polynomial is dense of degree `alpha^rounds`, about
`(d+1)(d+2)/2` terms for CICO-2 and `d+1` for CICO-1. The generator refuses a row whose
polynomials would pass its 65 536-term budget as *not built here*, so the manifest admits the
rungs below and not the rest; [#2512](https://github.com/mfaulk/zeebra/issues/2512) asks how the
higher rungs should be carried. The build itself is a one-time cost: the `rp3` and `r10` rows
take minutes of dense Python arithmetic, and `check` does not rebuild slice rows for that reason.

**The degrees.** Each admitted rung's pair, per variable, as `degrees --row` prints them; the
seeded twins (s1) share the degrees of their s0 row. `d = alpha^rounds`; every CICO-2
polynomial attains `d` in each variable, every CICO-1 `f` attains `d` in `x1` only, and its `g`
has `y1` to the first power.

| Slice rung | f: degrees in x1, x2 | g: degrees in x1, x2 |
|---|---|---|
| `poseidon2-slice-rf2-rp0-s0@koalabear` | 9, 9 | 9, 9 |
| `poseidon2-slice-rf2-rp1-s0@koalabear` | 27, 27 | 27, 27 |
| `poseidon2-slice-rf2-rp2-s0@koalabear` | 81, 81 | 81, 81 |
| `poseidon2-slice-rf2-rp3-s0@koalabear` | 243, 243 | 243, 243 |
| `poseidon2-slice-rf2-rp0-s0@m31` | 25, 25 | 25, 25 |
| `poseidon2-slice-rf2-rp1-s0@m31` | 125, 125 | 125, 125 |
| `poseidon2-slice-rf2-rp0-s0@goldilocks` | 49, 0 | 49, 1 |
| `poseidon2-slice-rf2-rp1-s0@goldilocks` | 343, 0 | 343, 1 |
| `poseidon2-slice-rf2-rp2-s0@goldilocks` | 2 401, 0 | 2 401, 1 |
| `poseidon2-slice-rf2-rp3-s0@goldilocks` | 16 807, 0 | 16 807, 1 |
| `feistel-mimc-slice-r2..10@w59` | 3^r, 0 | 3^(r−1), 1 |

**Not built here** (the degrees follow the same formula): `poseidon2-slice-rf2-rp4..5@koalabear`
(degree 729, 2 187; 266 815 and 2.4M terms a polynomial), `rf2-rp2..5@m31` (625 … 78 125; 196 251
terms and up), `rf2-rp4..5@goldilocks` (117 649, 823 543), and Feistel-MiMC past 10 rounds. The
frontier rule still refuses anything at or past the §1 reference, slice ids included.
