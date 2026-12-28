# ePrint 2026/3327, practical results on split-and-lookup hashes: what the preliminary version gives Zeebra (#2432)

**Verdict:** reference. The preliminary version reports 104 results and their wall times and defers every method to a full version, so none of its three mechanisms can be compared with Zeebra yet; nothing is built, and #2488 re-reads the paper when the methods are published.

**Measured at:** not measured here. Every timing and memory figure below is quoted from the paper
(read in the PDF, page and table given) and was taken by its authors, or by the earlier work they
cite, on their hardware. No Zeebra figure is published here. Read 2026-12-26.

M47 package P. The paper is Muzhou Li, Zhuolong Zhang, Shiyao Chen, Guowei Liu, Chenhao Jia,
Yulong Li and Meiqin Wang, *Practical Cryptanalytic Results on Split-and-Lookup ZK-Friendly Hash
Functions: Tip5, Tip4, Tip4′, and Monolith (Preliminary Version)*, IACR ePrint 2026/3327. The copy
read is the one `scripts/fetch-eprint 2026/3327` serves: 21 pages, PDF creation date 2026-12-11,
sha256 `41dcaef3df921636db90cd1def4d75f6f4f267b5b79aad6f0bbaec3189614b35`. The ePrint abstract
page answers 403 to this session, so whether a later revision exists was not checked.

Scope follows #668. Nothing here is an attack, no cipher model was written, and none of the
paper's 38 printed witnesses was verified: checking one needs an implementation of the hash, which
this repository does not carry.

## 1. What the paper is, and is not

The 21 pages are: an introduction and prior-work summary (pp. 1–2), notation tables for the seven
instances, three round-constant conventions, eleven attack settings and four hardware classes
(pp. 2–5), a one-paragraph attack overview (§3, p. 5), three result tables (pp. 6–7), references
(p. 8), and an appendix of 38 concrete witnesses in hexadecimal (pp. 8–21).

§3 is the whole of the method description. It names three ingredients and then says that their
"detailed constructions, theoretical analyses, and formal proofs are deferred to the full
version":

1. **Modelling.** "We exploit structural properties of the S&L layers, MDS matrices, and sponge
   absorption modes across all seven target instances to decouple active nonlinear components and
   substantially reduce the effective algebraic degree and dimension of the resulting systems",
   building on "the S&L skipping and linear-projection paradigms" of Liu et al. (ToSC 2024(4)) and
   Bak and Perrin (ToSC 2025(2)).
2. **Solving.** "We replace memory-intensive steps with low-memory algebraic elimination and
   root-finding pipelines tailored to prime fields."
3. **Implementation.** "We pair these models with SIMD-vectorized 64-bit and 31-bit CPU solving
   routines and multi-node parallelization over H1–H4."

That is everything the paper says about how the results were obtained. It contains no system of
equations, no variable or equation count, no degree, no algorithm name, no pseudocode, no memory
figure for any of its own results, no core-hour figure, and no link to an implementation. The
research brief's summary that #2432 quoted is accurate as far as it goes; what it could not show
is that the credited ingredients are named and not described.

The issue's six work items therefore split into two that the paper answers (the results table, and
whether an implementation is public) and four it does not (the three mechanisms and the S-box
model). §§3–6 record, for each of the four, exactly what the paper states, what Zeebra has, and why
no comparison can be drawn.

## 2. The results

### 2.1 Instances (paper Table 1, p. 3)

`p64` is Goldilocks, 2⁶⁴ − 2³² + 1; `p31` is 2³¹ − 1. `t` is the state width in words, `u` the
number of words that pass through the split-and-lookup layer each round, `N` the full round count.

| Symbol | Primitive | Field | t | u | Rate / capacity | Digest | N | Mode |
|---|---|---|---:|---:|---|---|---:|---|
| M64-8 | Monolith-64 | p64 | 8 | 4 | — | 4 words (256 b) | 6 | 2-to-1 feed-forward compression |
| M64-12 | Monolith-64 | p64 | 12 | 4 | 8 / 4 | 4 words (256 b) | 6 | sponge, IV = 0⁴ |
| M31-16 | Monolith-31 | p31 | 16 | 8 | — | 8 words (248 b) | 6 | 2-to-1 feed-forward compression |
| M31-24 | Monolith-31 | p31 | 24 | 8 | 16 / 8 | 8 words (248 b) | 6 | sponge, IV = 0⁸ |
| T4 | Tip4 | p64 | 16 | 4 | 12 / 4 | 4 words (256 b) | 5 | sponge; fixed-length IV = 1⁴, variable-length IV = 0⁴ |
| T4′ | Tip4′ | p64 | 12 | 4 | 8 / 4 | 4 words (256 b) | 5 | as T4 |
| T5 | Tip5 | p64 | 16 | 4 | 10 / 6 | 5 words (320 b) | 5 | sponge; fixed-length IV = 1⁶, variable-length IV = 0⁶ |

Every Monolith result is reported under two reduced-round constant conventions (RC-A, the first
R − 1 round vectors of the full six-round schedule followed by zero; RC-B, constants seeded with
round count R as in Liu et al.), which is part of why its count is high. The Tip results use the
official constants.

### 2.2 Settings (paper Table 3, p. 4)

| Symbol | Class | What is found |
|---|---|---|
| FF | I, standard collision | two inputs of the 2-to-1 compression function with the same digest |
| RIV | I, standard collision | a collision under the official fixed-length IV, on the full digest, on its first `k` words, or on a fixed rank-`k` linear projection of it |
| VAR | I, standard collision | a collision in the variable-length sponge: an inner collision on the capacity after one block, or a 2-block collision on a digest prefix |
| PRE_r, PRE_p | II, preimage | a message whose digest matches a nothing-up-my-sleeve target in one coordinate (r) or under a fixed rank-`k` projection (p) |
| 2PRE_p | II, second preimage | two or more messages matching a challenge message under a fixed rank-`k` projection |
| SFS | III, relaxed IV | a semi-free-start collision: the attacker chooses the shared IV |
| 3IV, PIV | III, relaxed IV | Tip5 only: collisions with three, or one or two, of the six IV words chosen freely |
| LB | IV, permutation only | a limited-birthday pair: input difference and output difference each in a subspace of codimension `k` |
| CICO | IV, permutation only | Monolith-64, `t = 12`: an input with one word zero whose output satisfies one fixed linear relation |

"64b", "128b" and so on below are the number of digest bits matched, so a "128b (rank-2)" result
matches two linear functionals of the digest, not the digest. Only the rows marked full are
collisions of the deployed digest length at the stated round count, and no preimage row is: the
widest matches 128 bits. The paper's own taxonomy says that classes III and IV are weaker than, or
are not, attacks on the hash as deployed.

### 2.3 Hardware (paper Table 4, p. 5)

| Symbol | CPU | Threads per node | RAM per node | ISA |
|---|---|---:|---|---|
| H1 | dual Intel Xeon Platinum 8480+ | 224 (112 cores) | 1 TB | AVX-512 |
| H2 | dual Intel Xeon Gold 6338 | 128 (64 cores) | 1 TB | AVX-512 |
| H3 | dual AMD EPYC 9684X | 192 (96 cores) | 1 TB | AVX-512 |
| H4 | dual AMD EPYC 7302 | 64 (32 cores) | 256 GB | AVX2 |

No GPU. In the tables below `A / B` is the paper's notation for separate single-node runs on
either class, `A + B` for one joint run across nodes, and `m × A` for `m` nodes of a class. The
**Nodes** column is derived from that notation; `H1–H3` is read as one node of each of H1, H2 and
H3, which the paper does not spell out.

### 2.4 The 104 results (paper Tables 5–7, pp. 6–7)

One row per row of the paper, 38 rows, with **#** the number of results the row stands for
(66 + 18 + 20 = 104). **Rounds** is out of the `N` of §2.1. **Prior best** is the paper's own
statement of the earlier result at the same setting, not checked here against the cited papers:
"Th." is a theoretical complexity, "Pract." a computed one. **+1** marks the rows whose round
count the paper prints in bold; the paper does not define the bold, and the marked rows are the
ones its scope paragraph (p. 2) lists as reaching one round further than earlier practical work.
Where a row is marked, the extension is one round; the paper claims no larger one.

Two columns the issue asked for are absent from every row, so they are not printed 38 times:

- **Method:** not stated for any row. The paper gives no per-result method, system size or
  algorithm (§1).
- **Memory:** not stated for any row. The only memory figures in the paper are node RAM (§2.3) and
  two figures quoted from Liu et al. (13.65 GB; a stop at 154.3 GB).

Monolith (full N = 6; each row under both RC-A and RC-B):

| Instance | Field | Rounds | Setting | # | Prior best, per the paper | Platform | Nodes | Wall time | +1 |
|---|---|---:|---|---:|---|---|---:|---|---|
| M64-8 | p64 | 3 | FF, 256b (full) | 10 | none | H4 | 1 | 4.9–7.0 s | yes |
| M64-12 | p64 | 3 | SFS, 256b (full) | 2 | Th. 2^116.7 | 4 × H4 + H2 | 5 | 2 h 14 min | yes |
| M64-8 | p64 | 5 | LB, k = 2 (generic 2^64) | 2 | none | H4 / H2 | 1 | 2.5 s | yes |
| M64-12 | p64 | 5 | LB, k = 4 (generic 2^128) | 3 | Th. 2^116.7 | 4 × H4 + H2 | 5 | 60.9–84.7 min | yes |
| M64-8 | p64 | 4 | LB, k = 3, 4 (generic ≤ 2^128) | 4 | Th. 2^60.4 | H4 | 1 | 3.4–49.5 ms | |
| M64-12 | p64 | 4 | LB, k = 7 (generic 2^224) | 2 | Th. 2^56.1 | H4 / H2 | 1 | 0.09–0.11 s | |
| M31-16 | p31 | 4 | LB, k = 7, 8 (generic ≤ 2^124) | 4 | Th. 2^76.1 | H4 | 1 | 0.12–1.84 s | |
| M31-24 | p31 | 4 | LB, k = 9..12 (generic ≤ 2^186) | 8 | Th. 2^116.8 | H2 / H4 | 1 | 1.87–102.6 s; k = 12 took 39.3 s | |
| M64-12 | p64 | 2 | PRE_p, 64b (rank-1) | 4 | Th. 2^115.6 | H2 / H4 | 1 | < 0.05 s | |
| M64-12 | p64 | 2 | PRE_p, 128b (rank-2) | 4 | Th. 2^115.6 | H2 / H4 | 1 | 2.0–10.5 min | |
| M64-12 | p64 | 2 | PRE_r, 64b (word 0) | 4 | none | H2 / H4 | 1 | 2.1–3.8 min | |
| M31-24 | p31 | 2 | PRE_p, 93b (rank-3) | 4 | none | H2 / H4 | 1 | 1.1–1.2 s | |
| M31-24 | p31 | 2 | PRE_p, 124b (rank-4) | 4 | none | H2 / H4 | 1 | 1.0–17.6 min | |
| M64-12 | p64 | 3 | CICO, 64b | 4 | none | H2 / H4 | 1 | 6.1–10.4 s | |
| M64-8 to M31-24 | both | 2 | FF / RIV, 256b / 248b (full) | 7 | Pract. (Liu et al.) | H4 | 1 | 7.4 ms–1.65 s | |

Tip4 and Tip4′ (full N = 5):

| Instance | Field | Rounds | Setting | # | Prior best, per the paper | Platform | Nodes | Wall time | +1 |
|---|---|---:|---|---:|---|---|---:|---|---|
| T4 | p64 | 3 | RIV, 256b (full) | 1 | Th. 2^66.8, more than 1 TiB | H2 + 4 × H4 | 5 | 10.9 h | yes |
| T4 | p64 | 3 | VAR, 256b (inner collision) | 1 | none | H1–H3 + 2 × H4 | 5 | 7.1 h | yes |
| T4 | p64 | 3 | RIV, 192b | 1 | out of memory at 154 GB after 47.9 h | H2 | 1 | 7.3 s | |
| T4′ | p64 | 3 | RIV, 192b | 2 | none | H2 | 1 | 14.4 min for both | |
| T4′ | p64 | 3 | SFS, 256b (full) | 1 | Pract. 108.1 s | H2 | 1 | 16.1 s | |
| T4′ | p64 | 3 | VAR, 128b (2-block) | 1 | none | H2 | 1 | < 3 s | yes |
| T4′ | p64 | 3 | VAR, 192b (2-block) | 1 | none | H2 | 1 | 33 min | yes |
| T4 | p64 | 3 | PRE_p / 2PRE_p, 128b (rank-2) | 2 | none | H2 / H4 | 1 | 95 s per seed | |
| T4′ | p64 | 3 | PRE_p / 2PRE_p, 128b (rank-2) | 2 | none | H2 / H4 | 1 | 65 s per seed | |
| T4 | p64 | 4 | SFS, 128b (rank-2) | 1 | 4-round 256b Th. 2^109.0 | H4 | 1 | 60.2 min | yes |
| T4′ | p64 | 4 | SFS, 128b (rank-2) | 2 | none | H2 + H4 | 2 | < 1.5 h for both | yes |
| T4 | p64 | 4 | SFS, 64b (word 0) | 1 | none | H4 | 1 | 87.5 min | yes |
| T4′ | p64 | 4 | SFS, 64b (rank-1) | 1 | none | H4 | 1 | 0.23 s | yes |
| T4 | p64 | 4 | RIV, 64b (rank-1) | 1 | none | H4 | 1 | 0.16 s | yes |

Tip5 (full N = 5):

| Instance | Field | Rounds | Setting | # | Prior best, per the paper | Platform | Nodes | Wall time | +1 |
|---|---|---:|---|---:|---|---|---:|---|---|
| T5 | p64 | 3 | SFS, 320b (full) | 1 | Pract. 26,235 s | H2 | 1 | 15.20 s | |
| T5 | p64 | 3 | 3IV, 256b | 2 | none | H3 + H2 + H4 | 3 | 9.7 h for both | yes |
| T5 | p64 | 3 | RIV, 192b | 3 | none | H2 | 1 | 153.9 s for all three | yes |
| T5 | p64 | 3 | VAR, 192b (2-block) | 3 | 320b Th. 2^101.1 | H2 | 1 | 406.1 s for all three | yes |
| T5 | p64 | 3 | RIV, 128b | 1 | none | H4 / H2 | 1 | 3.15 s | |
| T5 | p64 | 3 | PRE_p / 2PRE_p, 128b (rank-2) | 4 | none | H4 / H2 | 1 | 82.8–214.4 s per result | yes |
| T5 | p64 | 4 | SFS, 128b (rank-2) | 3 | none | H2 / H4 | 1 | 116.7–163.6 s | yes |
| T5 | p64 | 4 | PIV, 64b (4- and 5-way) | 2 | Pract. 2 h 38 min at capacity 5 | H4 / H2 | 1 | 43.2–43.6 s | yes |
| T5 | p64 | 2 | RIV, 320b (full) | 1 | none | H4 | 1 | 0.8 s | |

### 2.5 What the table supports

- **The range.** 7.4 ms to 10.9 h of wall time, as the abstract says. Six of the 38 rows (11 of
  the 104 results) were joint multi-node runs. They include the four longest; the 87.5 min
  single-node Tip4 row is longer than the shortest of them.
- **Full-digest results stop at three rounds.** The full-digest collisions under the official IV
  or mode are 3-round M64-8 compression (4.9–7.0 s), 3-round Tip4 (10.9 h on five nodes) and its
  inner collision in the variable-length mode (7.1 h on five nodes), and 2-round Tip5. Every
  4-round Tip row matches 64 or 128 bits of a 256- or 320-bit digest, and all but one of them
  choose some or all of the IV. The abstract says the same: no practical result on five-round Tip
  or six-round Monolith.
- **Where earlier practical work is the comparison,** the paper reports 16.1 s against 108.1 s
  (3-round Tip4′ SFS), 15.20 s against 26,235 s (3-round Tip5 SFS) and 43 s against 2 h 38 min
  (4-round Tip5 partial-IV, which the paper says earlier work did at capacity 5). The hardware
  differs and the earlier figures are quoted from the paper, so these are the authors' comparison
  and not a ratio this note vouches for.
- **The one memory datum.** 3-round Tip4 at 192 bits ran out of memory at 154.3 GB after 47.9 h
  in Liu et al. (the paper's p. 2) and takes 7.3 s on one H2 node here. The paper does not say
  what changed: a smaller model (ingredient 1) and a lower-memory solver (ingredient 2) would both
  produce that row, and a drop from two days to seconds is at least as consistent with the first.
  That is this note's reading, not a statement in the paper.
- **What cannot be read off.** Core-hours (wall time and thread counts are given, utilisation is
  not), peak memory, success probability or the number of attempts behind a "per seed" time, and
  which rows used which ingredient.

## 3. Low-memory elimination and root finding

**What the paper states.** One clause: memory-intensive steps are replaced "with low-memory
algebraic elimination and root-finding pipelines tailored to prime fields". The algorithm is not
named (Gröbner basis, resultant, linear algebra on a Macaulay matrix, something else), the system
shapes are not given, and no memory is reported. "Root-finding" implies that the pipelines end in
a univariate polynomial over the prime field; its degree is not given.

**What Zeebra holds live, for when there is something to set it against.** Read from the tree at
`a9068124`:

- *F4.* The cost is the Macaulay matrix of the current batch plus the basis. The default allowance
  is 187,500,000 live entries and 3,000,000,000 bytes ([`f4-live-budget.md`](f4-live-budget.md),
  #1186), and `f4_resumable` returns a checkpoint when a matrix or live-entry budget stops the run
  ([`f4-checkpoint-resume.md`](f4-checkpoint-resume.md), #1228). `src/grobner/memory_forecast.rs`
  forecasts a batch from its shape and is advisory: its own header records resident sizes up to
  9.4× the charged live bytes (#1759).
- *The signature engine.* Batch matrices on the same lane kernels, with the signature and syzygy
  state beside the basis (the state #1228 lists for its checkpoint).
- *The bivariate resultant route* (`src/grobner/resultant.rs`). It never forms a matrix over the
  whole system. It evaluates the Sylvester matrix at one field element per sample, takes a scalar
  determinant, and interpolates. By the module's own account a degree-`d` pair needs about `2d²`
  samples of an order-`2d` determinant, so a worker holds one scalar matrix of that order (the
  Euclidean kernel drives a remainder sequence instead) and the run holds the sample values. This
  is the low-memory elimination Zeebra already has, and it is restricted to two polynomials in two
  variables; M47 package R (#2480 to #2483) is what extends it to a route that reaches a point.
- *Root finding.* `roots`, the Graeffe route and half-GCD
  ([`graeffe-root-finding-findings.md`](graeffe-root-finding-findings.md), `docs/guide/polynomials.md`).
- *Out of core.* Nothing. #88 is open and asks for explicit I/O, not swap.

**Comparison.** None can be drawn. If the full version's elimination turns out to be a resultant
or another evaluation-interpolation scheme, the comparison is with the third bullet and with what
package R builds; if it is a Gröbner computation with a memory-saving matrix layout, it is with
the first two and with #88. The preliminary text is compatible with either.

**Disposition.** No build issue: there is no mechanism to build from. The question is carried by
#2488, which names the 7.3 s against 154.3 GB row as the first thing to explain.

## 4. SIMD field arithmetic

**What the paper states.** "SIMD-vectorized 64-bit and 31-bit CPU solving routines", on nodes of
which three classes have AVX-512 and one has AVX2 only (§2.3). It does not say which instruction
set the routines use, how an element is represented, whether reduction is delayed, or which
routine is vectorised (field multiplication, a row operation, polynomial multiplication, a
transform). "Solving routines" is the paper's phrase; it does not say "field arithmetic".

**What Zeebra has.** Read from the tree at `a9068124`:

- *2³¹ − 1.* Canonical residues with a shift-and-add reduction
  ([`field-arithmetic-specialization.md`](field-arithmetic-specialization.md) §3b, #780). In
  elimination, the 31-bit lane (`src/linalg/lane.rs`, #1183) keeps `u32` pivot values and `u64`
  cells with delayed reduction, one branchless conditional subtract per product. The band kernel
  (`src/linalg/lane/band.rs`, #1607, #2250) reduces four or eight working rows in one sweep: one
  256-bit multiply-add per four rows and pivot entry with AVX2, two 128-bit ones with NEON.
- *Goldilocks.* Canonical residues; `mul` reduces the 128-bit product by the prime's shape
  (`reduce_goldilocks` in `src/fields/prime_field_64.rs`, §7 of the same note, #781). In
  elimination, the 64-bit lane (#1408) keeps `u64` pivot values and `u128` cells, corrects by
  2¹²⁸ mod p on a carry, and reduces once per column on read. That path is scalar: a search of
  `src/` for architecture intrinsics finds none in `src/fields/prime_field_64.rs`, and the band
  kernel is for the 31-bit lane.
- *Transforms.* Packed NEON butterflies for BabyBear and KoalaBear on aarch64
  ([`1208-packed-caller.md`](1208-packed-caller.md)); the AVX2 butterflies #1208 names are that
  issue's open work.
- *AVX-512.* No kernel selects on it; the only mention in `src/` is `src/util/isa_floor.rs`,
  which reports the build's ISA level.

**Design difference, as far as it can be stated.** One, and it is on Zeebra's side of the ledger
alone: Zeebra has no vectorised Goldilocks path and no AVX-512 path, and the paper says it has
vectorised 64-bit routines on mostly AVX-512 machines. Whether that is a mechanism Zeebra lacks
depends on what the routines are, which the paper does not say.

**Disposition.** No build issue and no ratio. The issue's own rule applies: a ratio needs a
measurement, and without the authors' code only the design difference is recorded, which here is
the absence above. A vectorised 64-bit lane is not filed on the strength of one clause; if the
full version describes one, #2488 compares it with the 64-bit lane, and a build issue then has a
design to cite and a go rule to fix before measuring.

## 5. The multi-node scheme

**What the paper states.** "Multi-node parallelization over H1–H4", and the platform column of
six rows:

| Row | Platform | Nodes | Threads in total | Wall time |
|---|---|---:|---:|---|
| M64-12, 3-round SFS, 256b | 4 × H4 + H2 | 5 | 384 | 2 h 14 min |
| M64-12, 5-round LB, k = 4 | 4 × H4 + H2 | 5 | 384 | 60.9–84.7 min |
| T4, 3-round RIV, 256b | H2 + 4 × H4 | 5 | 384 | 10.9 h |
| T4, 3-round VAR, 256b inner | H1–H3 + 2 × H4 | 5 | 672 | 7.1 h |
| T4′, 4-round SFS, 128b rank-2 | H2 + H4 | 2 | 192 | < 1.5 h |
| T5, 3-round 3IV, 256b | H3 + H2 + H4 | 3 | 384 | 9.7 h |

The thread totals are sums of Table 4's per-node counts. The paper does not say what is
distributed, what is communicated, how the work is partitioned, or what the scaling was.

**An inference, labelled as one.** Every multi-node run mixes AVX-512 nodes of 1 TB with
AVX2-only nodes of 256 GB, and one mixes three CPU models from two vendors. A tightly coupled
computation (one elimination spread over nodes) would be paced by its slowest and smallest node.
The mix is what one would choose for independent sub-problems handed to whatever machine is free:
guesses of some state words, each followed by a small solve, with the first success ending the
run. If that is right, little more than a work range and a found witness crosses the network.
The paper does not confirm it.

**What Zeebra has.** One process on one node. Within it: F4's parallel reduction
(`src/linalg/concurrent.rs`), the engines' worker teams (`src/util/`), and the resultant route's
sample determinants, which are independent and spread over `ResultantOptions::concurrency` workers
by a static split (`src/grobner/resultant.rs`). #1228 places distributing a run across machines
out of scope.

**Would the same partition help at 32–64 workers on one machine?** If the inference holds, the
partition is a guess-and-solve loop over independent instances, and it scales on one machine the
way any set of independent solves does: one single-worker solve per core. That partition sits
above the algebra library, in the driver that chooses what to guess, which is the part #668 moved
out of this repository. The nearest thing inside Zeebra is the resultant route's sample split,
which already has that shape. If the inference is wrong and the elimination itself is
distributed, that would be new to Zeebra and belongs with #69 and #88.

**Disposition.** Does not apply as read: an attack-level partition over independent instances is
out of scope under #668, and Zeebra's own independent work (sample determinants) is already split
across workers. No issue is filed for a distributed elimination, because the paper gives no
evidence that it has one. #2488 checks the inference against the full version.

## 6. The lookup S-box as a Zeebra input

**What the paper states.** Table 1 gives the round components by name: `Bar64` or `Bar31`,
`Bricks` and an MDS matrix for Monolith; "4 × L8, 12 × x⁷" (Tip4, Tip5) or "4 × L8, 8 × x⁷" (Tip4′)
and an MDS matrix for the Tip family. So four words per round (eight for Monolith-31) go through
the split-and-lookup map, and in the Tip family the rest go through the seventh-power map. The
paper does not define the lookup, give its limb widths, or say how it is modelled. Its only
statement is §3's: the structure is used "to decouple active nonlinear components", following the
"S&L skipping" paradigm of the earlier papers. The phrase suggests that the lookups are avoided
and not expressed as equations. The paper does not say that either. The earlier papers that define
the paradigm (Liu et al., ToSC 2024(4); Bak and Perrin, ToSC 2025(2); Bak, Jazeron, Galissant and
Perrin, ToSC 2025(3)) were not read for this issue.

**Is a split-and-lookup S-box expressible as a Zeebra input?** Three forms, and the paper does not
say which, if any, is its own:

1. *As a polynomial map over the field.* Any map on F_p is a polynomial of degree below `p`. A
   map defined by table lookups on the limbs of a word has no reason to be of low degree, and the
   design intent of the family is that it is not. Not expressible in any useful sense.
2. *Skipped.* If the words entering the lookups are fixed to constants, each lookup is a constant
   and what remains is the power-map words and the linear layer (for Monolith, `Bricks` and the
   linear layer): a polynomial system over `p64` or `p31` of the kind the engines take today, as
   they take the admitted Poseidon2 models. Whether the paper's systems are of this form is the
   thing it does not say.
3. *As a lookup constraint.* `zeebra::halo2` lowers a lookup into a fixed table: a range table to
   bits, any other table to one selector variable per table row with one row per input and one for
   the selectors' sum (`docs/guide/r1cs.md`, *Lookups*; a table that depends on the witness is
   refused). An 8-bit S-box as an (input, output) table is then 256 selector variables per lookup.
   Reading "L8" as an 8-bit table applied to each of the eight bytes of a 64-bit word, which is
   this note's reading of the notation and not a statement in the paper, a Tip round has
   4 × 8 = 32 lookups, so 8,192 selector variables per round before the decomposition of each word
   into bytes and the check that the bytes encode a canonical residue. That is expressible and far
   outside what either engine solves: the guide's own remark is that with a 1,024-row selector
   lookup only small circuits fit the default limits.

**No instance was generated.** The issue allows recording a system's size "if a small instance is
cheap to generate from the paper's description". The paper has no description to generate from,
and writing a Tip or Monolith model from the specifications to guess at the authors' system would
be a cipher model built for an attack setting, which #668 keeps out of this repository. The
admitted corpus has no split-and-lookup family
(`crypto-corpus-families.md` (moved out in #2534)), and this note does not propose one.

**Disposition.** No issue. Form 2 needs no new importer, form 3 exists, and neither is a
workload until a full version shows which systems the authors solve (#2488).

## 7. Implementation availability

None is public as far as this reading can establish.

- The paper links no repository and makes no statement that code will be released. It says the
  results were "independently verified against zero-dependency reference implementations and
  official full-round known-answer tests" and that the hexadecimal witnesses "were exported
  programmatically"; the reference implementations are not linked either. The 66 results without
  a printed witness "will be released in the full version".
- A web search for the title on 2026-12-26 returned no repository and no copy of the paper outside
  ePrint. The ePrint abstract page could not be read (403), so a link added there would have been
  missed.
- URL, revision, licence: none to record. Nothing was cloned and
  [`external-provenance-policy.md`](external-provenance-policy.md) has no new entry.

The same search reported that the earlier paper of Liu et al. (ePrint 2024/1900) names a
repository, `github.com/IAIK/ca-tip5family-monolith`. That is a search summary: the repository was
not opened, its licence was not read, and it is that paper's code and not this one's. It is
recorded as the place to look for how the "S&L skipping" models are written, under the provenance
policy, if #2488 or a later issue needs it.

## 8. Decisions

| Mechanism | What the paper gives | Disposition |
|---|---|---|
| Low-memory elimination and root finding | one clause; no algorithm, shape or memory figure | nothing to build; re-read under #2488. Zeebra's existing low-memory elimination is the sampled resultant, extended by M47 package R; out-of-core stays with #88 |
| SIMD 64-bit and 31-bit routines | one clause; no ISA, representation or routine | no ratio and no build issue. Recorded: Zeebra's 31-bit lane has AVX2 and NEON band kernels, its Goldilocks path is scalar, nothing selects on AVX-512. Re-read under #2488 |
| Multi-node parallelism | six platform entries; no scheme | does not apply as read: an attack-level split over independent instances is outside the library (#668); distribution across machines is out of scope in #1228. Inference to be checked under #2488 |
| S-box model | component names only | no issue: skipped lookups give an ordinary system, a fixed-table lookup is already importable at 256 selectors each, and neither is a workload yet |
| Implementation | none linked, none found | nothing to record |

For M47: this paper gives package R nothing to line up against. It is counted as read, with the
methods outstanding, and #2488 is not M47 work: it waits on the authors.
