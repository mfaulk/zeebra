# #2003, laptop stage: tables

Written by `tables.py tables records.jsonl.gz`. Zeebra `8f3466667953628dd40bb756962a10621bebc650`; LinBox 1.7.1, Givaro 4.2.2, FFLAS-FFPACK 2.5.0 (OpenMP in the build: no); Apple LLVM 17.0.0 (clang-1700.6.3.2), `-std=c++17 -O3 -DNDEBUG`; rustc 1.95.0 (59807616e 2026-04-14); Darwin 24.6.0 arm64.

**Development figures, unpinned, laptop.** One-minute load before a cell: 4.1–9.8. A cell is the median of 3 fresh processes with the minimum and maximum in brackets; LinBox is one thread everywhere.

## 1. The exports

The digests are SHA-256 of the files. "Same bytes" is the operator and the reference written at one worker and at eight; "pin" is the frozen record's digest against #1963's `bases.json`; "conversion" is `fglm_to_lex`'s own last-variable polynomial against the reference's minimal polynomial.

| Row | D | p | Variables | Entries | Density | Operator bytes | Operator SHA-256 | Reference SHA-256 | Same bytes | Pin | Conversion |
|---|--:|---|--:|--:|--:|--:|---|---|---|---|---|
| `pt-poseidon2-rf2-rp3-s0@koalabear` | 2,187 | 2130706433 | 21 | 919,935 | 19.23% | 18,766,680 | `d942199388aced4f62d36de59ef625747998eba0069b0d45a8e5029088b21b32` | `d60ff012cb18230c1c1be750ae6306cbec67cc95fdf5c8a0719c13c7a58eb48e` | yes | yes | agrees |
| `pt-feistel-mimc-r7@w59` | 2,187 | 18446744073709551557 | 7 | 5,465 | 0.11% | 834,828 | `ccf6ac1477a298b14f87af58dae438dc1a88964c6896c924bd7c70f326665715` | `05fa895e10e26fd032ec6dc926293aea0de1ac23fdc2410c146d1f5a9e730b7f` | yes | yes | agrees |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | 2,401 | 18446744069414584321 | 11 | 568,579 | 9.86% | 17,748,635 | `70ff3cf3531f2214164932b3defabed971e191612646d57549491fba3136ecac` | `47f0a443b89c2bf62b67cf588da2537c2daa94a7b75c436dfe5452d2e429c1e6` | yes | yes | agrees |

## 2. Which Givaro field LinBox is exact in, and what a product costs in each

One process a cell, the mean of 50 products, against the reference's `T x` and `Tᵗ x`.

| Row | Field | Products | T x (µs) | Tᵗ x (µs) | ns an entry | CSR conversion (s) |
|---|---|---|--:|--:|--:|--:|
| `pt-poseidon2-rf2-rp3-s0@koalabear` | `Givaro::Modular<int64_t>` | exact | 680 | 700 | 0.739 | 0.315 |
| `pt-poseidon2-rf2-rp3-s0@koalabear` | `Givaro::Modular<uint64_t>` | exact | 672 | 690 | 0.730 | 0.315 |
| `pt-poseidon2-rf2-rp3-s0@koalabear` | `Givaro::Modular<RecInt::ruint128,RecInt::ruint256>` | exact | 46,460 | 44,503 | 50.5 | 0.366 |
| `pt-poseidon2-rf2-rp3-s0@koalabear` | `Givaro::Modular<Givaro::Integer>` | exact | 15,674 | 15,412 | 17.0 | 0.409 |
| `pt-feistel-mimc-r7@w59` | `Givaro::Modular<uint64_t,__uint128_t>` | **wrong** | 5.27 | 5.53 | 0.964 | 0.00178 |
| `pt-feistel-mimc-r7@w59` | `Givaro::Modular<RecInt::ruint128,RecInt::ruint256>` | exact | 260 | 260 | 47.6 | 0.00216 |
| `pt-feistel-mimc-r7@w59` | `Givaro::Modular<Givaro::Integer>` | exact | 193 | 194 | 35.3 | 0.00243 |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | `Givaro::Modular<uint64_t,__uint128_t>` | **wrong** | 406 | 428 | 0.715 | 0.205 |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | `Givaro::Modular<RecInt::ruint128,RecInt::ruint256>` | exact | 24,110 | 24,065 | 42.4 | 0.244 |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | `Givaro::Modular<Givaro::Integer>` | exact | 9,844 | 9,894 | 17.3 | 0.283 |

`smoke.py` (a matrix with a known minimal polynomial at D = 60, every value from Python's integers) exited 0:

```text
koalabear  Givaro::Modular<int64_t>                             as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: exact
koalabear  Givaro::Modular<uint64_t>                            as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: WRONG
koalabear  Givaro::Modular<uint64_t,__uint128_t>                as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: WRONG
koalabear  Givaro::Modular<RecInt::ruint128,RecInt::ruint256>   as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: exact
koalabear  Givaro::Modular<Givaro::Integer>                     as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: exact
m31        Givaro::Modular<int64_t>                             as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: exact
m31        Givaro::Modular<uint64_t>                            as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: WRONG
m31        Givaro::Modular<uint64_t,__uint128_t>                as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: WRONG
m31        Givaro::Modular<RecInt::ruint128,RecInt::ruint256>   as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: exact
m31        Givaro::Modular<Givaro::Integer>                     as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: exact
goldilocks Givaro::Modular<uint64_t,__uint128_t>                as documented  products: WRONG
goldilocks Givaro::Modular<RecInt::ruint128,RecInt::ruint256>   as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: exact
goldilocks Givaro::Modular<Givaro::Integer>                     as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: exact
w59        Givaro::Modular<uint64_t,__uint128_t>                as documented  products: WRONG
w59        Givaro::Modular<RecInt::ruint128,RecInt::ruint256>   as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: exact
w59        Givaro::Modular<Givaro::Integer>                     as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: exact
w353       Givaro::Modular<uint64_t,__uint128_t>                as documented  products: WRONG
w353       Givaro::Modular<RecInt::ruint128,RecInt::ruint256>   as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: exact
w353       Givaro::Modular<Givaro::Integer>                     as documented  products: exact, scalar: exact, block sequence: exact, massey-rec w=1: exact, coppersmith: exact, massey-rec w>1: exact
```

## 3. LinBox against Zeebra's direct evaluation

Counts are over every timed LinBox process of the row. A generator counts when its determinant has degree D, equals Zeebra's minimal polynomial after dividing by the leading coefficient, and the generator annihilates every recorded term.

| Row | T x | Tᵗ x | Scalar sequence | Block sequences | Scalar minimal polynomial | Independent projections of degree D | Generators |
|---|---|---|---|---|---|---|---|
| `pt-poseidon2-rf2-rp3-s0@koalabear` | 15 of 15 | 15 of 15 | 3 of 3 | 12 of 12 (24,996 terms) | 3 of 3 | 24 of 24 | 36 of 36 |
| `pt-feistel-mimc-r7@w59` | 15 of 15 | 15 of 15 | 3 of 3 | 12 of 12 (24,996 terms) | 3 of 3 | 24 of 24 | 36 of 36 |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | 15 of 15 | 15 of 15 | 3 of 3 | 12 of 12 (27,408 terms) | 3 of 3 | 6 of 6 | 36 of 36 |

Sequence length, `BlockMasseyDomain::left_minpoly_rec`: terms, and whether they determine the generator.

| Row | w | 2⌈D/w⌉ − 1 | 2⌈D/w⌉ | 2⌈D/w⌉ + 1 (HNRS) |
|---|--:|---|---|---|
| `pt-poseidon2-rf2-rp3-s0@koalabear` | 1 | 4,373: **not** (degree 2,186) | 4,374: determined | 4,375: determined |
| `pt-poseidon2-rf2-rp3-s0@koalabear` | 2 | 2,187: **not** (degree 2,186) | 2,188: determined | 2,189: determined |
| `pt-poseidon2-rf2-rp3-s0@koalabear` | 4 | 1,093: **not** (degree 2,184) | 1,094: determined | 1,095: determined |
| `pt-poseidon2-rf2-rp3-s0@koalabear` | 8 | 547: **not** (degree 2,184) | 548: determined | 549: determined |
| `pt-feistel-mimc-r7@w59` | 1 | 4,373: **not** (degree 2,186) | 4,374: determined | 4,375: determined |
| `pt-feistel-mimc-r7@w59` | 2 | 2,187: **not** (degree 2,186) | 2,188: determined | 2,189: determined |
| `pt-feistel-mimc-r7@w59` | 4 | 1,093: **not** (degree 2,184) | 1,094: determined | 1,095: determined |
| `pt-feistel-mimc-r7@w59` | 8 | 547: **not** (degree 2,184) | 548: determined | 549: determined |

Planted sequences (`matrix_generator --dump`, 16 held-out terms): LinBox's generator against Zeebra's and against the planted matrix.

| Field | w | D | LinBox field | Method | Terms read | Degree sum D | Zeebra's row degrees | det ∝ Zeebra's | det ∝ planted |
|---|--:|--:|---|---|--:|---|---|---|---|
| m31 | 1 | 40 | `int64` | massey-rec | 80 | yes | yes | yes | yes |
| m31 | 1 | 40 | `int64` | coppersmith | 90 | yes | yes | yes | yes |
| m31 | 4 | 67 | `int64` | massey-rec | 34 | yes | yes | yes | yes |
| m31 | 4 | 67 | `int64` | coppersmith | 44 | yes | yes | yes | yes |
| m31 | 8 | 200 | `int64` | massey-rec | 50 | yes | yes | yes | yes |
| m31 | 8 | 200 | `int64` | coppersmith | 60 | yes | yes | yes | yes |
| goldilocks | 4 | 67 | `integer` | massey-rec | 34 | yes | yes | yes | yes |
| goldilocks | 4 | 67 | `integer` | coppersmith | 44 | yes | yes | yes | yes |
| goldilocks | 8 | 200 | `recint` | massey-rec | 50 | yes | yes | yes | yes |
| goldilocks | 8 | 200 | `recint` | coppersmith | 60 | yes | yes | yes | yes |
| wide353 | 2 | 51 | `recint` | massey-rec | 52 | yes | yes | yes | yes |
| wide353 | 2 | 51 | `recint` | coppersmith | 62 | yes | yes | yes | yes |

## 4. One operator application

Microseconds. Zeebra's forward product is `MultiplicationOperator::apply` in the export (the median of 21). Zeebra's sequence figure is its stage clock divided by its products: transpose products, with the dot products of the other variables' moments inside the clock. LinBox's are the mean of 200 `apply` calls, and the scalar sequence's time a term. The ratio is LinBox's `T x` over Zeebra's one-worker sequence step.

| Row | Entries | Zeebra T x | Zeebra, sequence step, 1 worker | 8 workers | LinBox T x | LinBox Tᵗ x | LinBox, scalar sequence step | LinBox ÷ Zeebra | LinBox field |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `pt-poseidon2-rf2-rp3-s0@koalabear` | 919,935 | 464 | 795 [792–797] | 147 [146–148] | 680 [655–680] | 698 [676–699] | 675 [650–677] | 0.855 | `Modular<int64_t>` |
| `pt-feistel-mimc-r7@w59` | 5,465 | 7.25 | 7.07 [6.86–7.07] | 7.05 [6.89–7.07] | 195 [194–200] | 194 [189–197] | 153 [152–155] | 27.5 | `Modular<Integer>` |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | 568,579 | 423 | 791 [791–806] | 212 [141–258] | 9,950 [9,923–10,328] | 9,968 [9,965–10,352] | 9,918 [9,889–9,937] | 12.6 | `Modular<Integer>` |

## 5. Stages

Seconds. **The columns are not the same work on the two sides.** Zeebra's row is a whole conversion to the lex basis: its sequence clock also takes the moments of the other variables, its reconstruction is the recurrence and every other variable's parametrisation, and its certificate proves the result. LinBox's rows stop at a recurrence or a matrix generator of one sequence, which is neither a lex basis nor certified. "Build" is the operator from the frozen basis for Zeebra, and reading the export and filling a CSR matrix for LinBox. "Stage sum" is `fglm_ns` for Zeebra and build, sequence and generator for LinBox. Zeebra's process wall includes reading the frozen basis; a LinBox block process runs both generators and the verification, so its wall and its peak RSS are the process's, repeated on both of its lines.

### `pt-poseidon2-rf2-rp3-s0@koalabear`, D = 2,187

| Arm | Threads | Build | Applications | Sequence | Recurrence, generator, or reconstruction | Certificate | Stage sum | Process wall | Peak RSS (MiB) |
|---|--:|--:|--:|--:|---|---|--:|--:|--:|
| Zeebra, scalar route | 1 | 0.0580 [0.0535–0.0587] | 4,373 | 3.48 [3.46–3.49] | 0.0278 [0.0277–0.0278] | 0.00283 [0.00277–0.00290] | 3.60 [3.58–3.62] | 5.12 [5.06–6.38] | 2,008 [2,008–2,009] |
| Zeebra, scalar route | 8 | 0.0545 [0.0532–0.0553] | 4,373 | 0.643 [0.637–0.647] | 0.0275 [0.0273–0.0277] | 0.00286 [0.00278–0.00286] | 0.764 [0.761–0.768] | 2.09 [2.05–2.10] | 2,008 [2,008–2,009] |
| LinBox, scalar: `BlackboxContainer`, `MasseyDomain` | 1 | 0.407 [0.406–0.415] | 4,375 | 2.95 [2.85–2.96] | 0.00621 [0.00618–0.00621] (recurrence only) | not supplied | 3.37 [3.26–3.38] | (with the projections of §6) | 131 [124–131] |
| LinBox, block w = 1: `BlockMasseyDomain::left_minpoly_rec` | 1 | 0.409 [0.409–0.411] | 4,374 | 3.27 [3.25–3.28] | 0.477 [0.469–0.485] (generator only) | not supplied | 4.16 [4.13–4.18] | 5.80 [5.79–5.83] | 135 [122–138] |
| LinBox, block w = 1: `BlockCoppersmithDomain::right_minpoly` | 1 | 0.409 [0.409–0.411] | 4,383 | 3.28 [3.26–3.29] | 0.412 [0.408–0.415] (generator only) | not supplied | 4.10 [4.08–4.11] | 5.80 [5.79–5.83] | 135 [122–138] |
| LinBox, block w = 2: `BlockMasseyDomain::left_minpoly_rec` | 1 | 0.411 [0.407–0.412] | 4,376 | 3.20 [3.18–3.21] | 0.630 [0.618–0.634] (generator only) | not supplied | 4.25 [4.21–4.25] | 5.78 [5.73–5.79] | 148 [136–148] |
| LinBox, block w = 2: `BlockCoppersmithDomain::right_minpoly` | 1 | 0.411 [0.407–0.412] | 4,394 | 3.22 [3.20–3.22] | 0.178 [0.176–0.183] (generator only) | not supplied | 3.81 [3.78–3.81] | 5.78 [5.73–5.79] | 148 [136–148] |
| LinBox, block w = 4: `BlockMasseyDomain::left_minpoly_rec` | 1 | 0.409 [0.407–0.416] | 4,376 | 3.21 [3.20–3.21] | 0.953 [0.949–0.961] (generator only) | not supplied | 4.57 [4.57–4.58] | 6.43 [6.40–6.45] | 161 [156–171] |
| LinBox, block w = 4: `BlockCoppersmithDomain::right_minpoly` | 1 | 0.409 [0.407–0.416] | 4,412 | 3.24 [3.23–3.24] | 0.116 [0.113–0.116] (generator only) | not supplied | 3.76 [3.75–3.77] | 6.43 [6.40–6.45] | 161 [156–171] |
| LinBox, block w = 8: `BlockMasseyDomain::left_minpoly_rec` | 1 | 0.411 [0.410–0.412] | 4,384 | 3.34 [3.32–3.36] | 1.79 [1.78–1.81] (generator only) | not supplied | 5.53 [5.52–5.57] | 8.48 [8.43–8.53] | 201 [195–209] |
| LinBox, block w = 8: `BlockCoppersmithDomain::right_minpoly` | 1 | 0.411 [0.410–0.412] | 4,456 | 3.39 [3.38–3.41] | 0.132 [0.132–0.134] (generator only) | not supplied | 3.94 [3.92–3.96] | 8.48 [8.43–8.53] | 201 [195–209] |

### `pt-feistel-mimc-r7@w59`, D = 2,187

| Arm | Threads | Build | Applications | Sequence | Recurrence, generator, or reconstruction | Certificate | Stage sum | Process wall | Peak RSS (MiB) |
|---|--:|--:|--:|--:|---|---|--:|--:|--:|
| Zeebra, scalar route | 1 | 0.00119 [0.00110–0.00156] | 4,373 | 0.0309 [0.0300–0.0309] | 0.0435 [0.0424–0.0439] | 0.00720 [0.00691–0.00740] | 0.0841 [0.0810–0.0842] | 0.129 [0.127–0.131] | 12.4 [10.9–14.8] |
| Zeebra, scalar route | 8 | 0.00106 [0.00103–0.00109] | 4,373 | 0.0309 [0.0301–0.0309] | 0.0435 [0.0425–0.0437] | 0.00722 [0.00701–0.00723] | 0.0833 [0.0813–0.0836] | 0.128 [0.116–0.129] | 12.3 [12.2–14.5] |
| LinBox, scalar: `BlackboxContainer`, `MasseyDomain` | 1 | 0.00574 [0.00559–0.00575] | 4,375 | 0.670 [0.667–0.680] | 0.191 [0.190–0.201] (recurrence only) | not supplied | 0.865 [0.864–0.887] | (with the projections of §6) | 11.6 [11.4–11.7] |
| LinBox, block w = 1: `BlockMasseyDomain::left_minpoly_rec` | 1 | 0.00559 [0.00551–0.00564] | 4,374 | 5.28 [5.28–6.06] | 12.2 [12.2–12.3] (generator only) | not supplied | 17.5 [17.4–18.4] | 34.1 [33.9–35.7] | 33.5 [32.4–35.4] |
| LinBox, block w = 1: `BlockCoppersmithDomain::right_minpoly` | 1 | 0.00559 [0.00551–0.00564] | 4,383 | 5.29 [5.29–6.08] | 2.29 [2.28–2.30] (generator only) | not supplied | 7.58 [7.58–8.38] | 34.1 [33.9–35.7] | 33.5 [32.4–35.4] |
| LinBox, block w = 2: `BlockMasseyDomain::left_minpoly_rec` | 1 | 0.00564 [0.00552–0.00569] | 4,376 | 4.60 [4.60–4.60] | 8.08 [8.06–8.18] (generator only) | not supplied | 12.7 [12.7–12.8] | 25.8 [25.8–25.9] | 52.1 [50.2–56.2] |
| LinBox, block w = 2: `BlockCoppersmithDomain::right_minpoly` | 1 | 0.00564 [0.00552–0.00569] | 4,394 | 4.62 [4.62–4.62] | 2.48 [2.48–2.51] (generator only) | not supplied | 7.11 [7.10–7.14] | 25.8 [25.8–25.9] | 52.1 [50.2–56.2] |
| LinBox, block w = 4: `BlockMasseyDomain::left_minpoly_rec` | 1 | 0.00549 [0.00549–0.00562] | 4,376 | 4.52 [4.47–4.55] | 6.43 [6.38–7.25] (generator only) | not supplied | 11.0 [10.9–11.8] | 25.2 [24.7–25.9] | 87.5 [83.8–88.0] |
| LinBox, block w = 4: `BlockCoppersmithDomain::right_minpoly` | 1 | 0.00549 [0.00549–0.00562] | 4,412 | 4.56 [4.51–4.59] | 3.41 [3.41–3.46] (generator only) | not supplied | 7.97 [7.92–8.06] | 25.2 [24.7–25.9] | 87.5 [83.8–88.0] |
| LinBox, block w = 8: `BlockMasseyDomain::left_minpoly_rec` | 1 | 0.00551 [0.00550–0.00580] | 4,384 | 4.60 [4.60–4.62] | 6.48 [6.44–6.56] (generator only) | not supplied | 11.1 [11.0–11.2] | 30.4 [30.3–30.7] | 159 [131–159] |
| LinBox, block w = 8: `BlockCoppersmithDomain::right_minpoly` | 1 | 0.00551 [0.00550–0.00580] | 4,456 | 4.68 [4.67–4.70] | 5.32 [5.25–5.36] (generator only) | not supplied | 10.0 [9.93–10.0] | 30.4 [30.3–30.7] | 159 [131–159] |

### `pt-poseidon2-rf2-rp2-s0@goldilocks`, D = 2,401

| Arm | Threads | Build | Applications | Sequence | Recurrence, generator, or reconstruction | Certificate | Stage sum | Process wall | Peak RSS (MiB) |
|---|--:|--:|--:|--:|---|---|--:|--:|--:|
| Zeebra, scalar route | 1 | 0.0204 [0.0203–0.0216] | 4,801 | 3.80 [3.80–3.87] | 0.0481 [0.0475–0.0487] | 0.00351 [0.00341–0.00351] | 3.88 [3.88–3.95] | 4.55 [4.52–4.63] | 748 [747–749] |
| Zeebra, scalar route | 8 | 0.0215 [0.0203–0.0235] | 4,801 | 1.02 [0.679–1.24] | 0.0476 [0.0474–0.0484] | 0.00340 [0.00339–0.00342] | 1.10 [0.762–1.32] | 1.75 [1.37–2.00] | 748 [748–749] |
| LinBox, scalar: `BlackboxContainer`, `MasseyDomain` | 1 | 0.353 [0.352–0.363] | 4,803 | 47.6 [47.5–47.7] | 0.230 [0.230–0.234] (recurrence only) | not supplied | 48.2 [48.1–48.3] | (with the projections of §6) | 136 [135–137] |
| LinBox, block w = 1: `BlockMasseyDomain::left_minpoly_rec` | 1 | 0.352 [0.349–0.358] | 4,802 | 53.8 [53.7–54.2] | 14.1 [14.1–14.1] (generator only) | not supplied | 68.2 [68.2–68.6] | 93.8 [93.8–94.3] | 146 [142–152] |
| LinBox, block w = 1: `BlockCoppersmithDomain::right_minpoly` | 1 | 0.352 [0.349–0.358] | 4,811 | 53.9 [53.8–54.3] | 2.73 [2.73–2.74] (generator only) | not supplied | 57.0 [56.9–57.4] | 93.8 [93.8–94.3] | 146 [142–152] |
| LinBox, block w = 2: `BlockMasseyDomain::left_minpoly_rec` | 1 | 0.356 [0.355–0.360] | 4,804 | 53.5 [53.1–54.2] | 9.20 [9.16–10.0] (generator only) | not supplied | 63.0 [62.6–64.6] | 85.3 [84.5–86.7] | 169 [167–173] |
| LinBox, block w = 2: `BlockCoppersmithDomain::right_minpoly` | 1 | 0.356 [0.355–0.360] | 4,822 | 53.7 [53.3–54.4] | 2.98 [2.97–3.01] (generator only) | not supplied | 57.1 [56.6–57.8] | 85.3 [84.5–86.7] | 169 [167–173] |
| LinBox, block w = 4: `BlockMasseyDomain::left_minpoly_rec` | 1 | 0.349 [0.349–0.352] | 4,808 | 53.9 [53.6–55.9] | 7.16 [7.11–7.17] (generator only) | not supplied | 61.4 [61.1–63.4] | 85.0 [84.7–87.4] | 190 [188–203] |
| LinBox, block w = 4: `BlockCoppersmithDomain::right_minpoly` | 1 | 0.349 [0.349–0.352] | 4,844 | 54.3 [54.0–56.3] | 4.17 [4.14–4.34] (generator only) | not supplied | 58.9 [58.5–61.0] | 85.0 [84.7–87.4] | 190 [188–203] |
| LinBox, block w = 8: `BlockMasseyDomain::left_minpoly_rec` | 1 | 0.356 [0.353–0.375] | 4,816 | 54.1 [53.4–57.6] | 6.97 [6.95–7.03] (generator only) | not supplied | 61.4 [60.7–65.0] | 92.2 [91.3–96.3] | 265 [247–265] |
| LinBox, block w = 8: `BlockCoppersmithDomain::right_minpoly` | 1 | 0.356 [0.353–0.375] | 4,888 | 54.9 [54.2–58.4] | 6.31 [6.28–6.34] (generator only) | not supplied | 61.5 [60.9–65.1] | 92.2 [91.3–96.3] | 265 [247–265] |

## 6. Independent scalar projections

Column `i` of the left block against column `i` of the right, each a scalar sequence of `2D + 2` terms with its own Berlekamp–Massey; every one has degree D (§3). Eight of them on one thread cost eight scalar sequences (the product of the median below), against about one for a block of width 8, whose terms are the same applications shared.

| Row | Projections a process | Clocked | Sequence, each (s) | Massey, each (s) | The first projection (s) | Eight, one thread (s) | Block sequence, w = 8 (s) |
|---|--:|--:|--:|--:|--:|--:|--:|
| `pt-poseidon2-rf2-rp3-s0@koalabear` | 8 | 24 | 2.96 [2.86–2.96] | 0.00623 [0.00608–0.00643] | 2.95 [2.85–2.96] | 23.7 | 3.34 [3.32–3.36] |
| `pt-feistel-mimc-r7@w59` | 8 | 24 | 0.751 [0.665–0.770] | 0.193 [0.190–0.197] | 0.670 [0.667–0.680] | 6.01 | 4.60 [4.60–4.62] |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | 2 | 6 | 47.6 [47.3–48.5] | 0.231 [0.226–0.239] | 47.6 [47.5–47.7] | 381 | 54.1 [53.4–57.6] |

## 7. The generator alone, on planted sequences

Seconds, one thread, the same sequence on both sides: `matrix_generator` plants a `w × w` generator of determinant degree D and both engines recover it from `2⌈D/w⌉` terms (Coppersmith reads 10 more of the 16 held out). Every LinBox generator here has determinant proportional to Zeebra's and to the planted matrix's at three points.

| Field | LinBox field | w | D | Zeebra quadratic | Zeebra divided | LinBox `PM_Basis` | LinBox Coppersmith |
|---|---|--:|--:|--:|--:|--:|--:|
| goldilocks | `integer` | 1 | 600 | 0.00255 [0.00225–0.00297] | 0.00172 [0.00168–0.00179] | 3.45 [3.41–3.52] | 0.172 [0.172–0.176] |
| goldilocks | `integer` | 1 | 1,200 | 0.00818 [0.00806–0.0103] | 0.00434 [0.00420–0.00467] | 6.97 [6.92–7.08] | 0.688 [0.676–0.698] |
| goldilocks | `integer` | 1 | 2,401 | 0.0310 [0.0306–0.0328] | 0.0105 [0.0105–0.0108] | 14.1 [13.9–14.2] | 2.72 [2.68–2.74] |
| goldilocks | `integer` | 2 | 600 | 0.00285 [0.00281–0.00328] | 0.00369 [0.00363–0.00371] | 2.14 [2.09–2.16] | 0.195 [0.193–0.199] |
| goldilocks | `integer` | 2 | 1,200 | 0.0106 [0.0103–0.0119] | 0.0101 [0.00999–0.0105] | 4.38 [4.29–4.43] | 0.752 [0.745–0.770] |
| goldilocks | `integer` | 2 | 2,401 | 0.0398 [0.0397–0.0404] | 0.0282 [0.0280–0.0285] | 9.11 [9.02–9.24] | 3.01 [2.98–3.03] |
| goldilocks | `integer` | 4 | 600 | 0.00370 [0.00362–0.00417] | 0.00816 [0.00816–0.00853] | 1.53 [1.52–1.57] | 0.285 [0.273–0.294] |
| goldilocks | `integer` | 4 | 1,200 | 0.0138 [0.0135–0.0143] | 0.0251 [0.0248–0.0257] | 3.31 [3.25–3.36] | 1.07 [1.04–1.08] |
| goldilocks | `integer` | 4 | 2,401 | 0.0538 [0.0536–0.0540] | 0.0763 [0.0753–0.0786] | 7.07 [7.02–7.23] | 4.13 [4.05–4.22] |
| goldilocks | `integer` | 8 | 600 | 0.00720 [0.00695–0.00764] | 0.0189 [0.0187–0.0194] | 1.40 [1.38–1.41] | 0.447 [0.440–0.451] |
| goldilocks | `integer` | 8 | 1,200 | 0.0263 [0.0256–0.0278] | 0.0624 [0.0611–0.0625] | 3.10 [3.03–3.15] | 1.68 [1.66–1.68] |
| goldilocks | `integer` | 8 | 2,401 | 0.102 [0.102–0.103] | 0.192 [0.191–0.197] | 6.94 [6.79–7.04] | 6.38 [6.29–6.47] |
| m31 | `int64` | 1 | 1,200 | 0.00679 [0.00653–0.00737] | 0.00407 [0.00405–0.00423] | 0.204 [0.201–0.208] | 0.127 [0.127–0.130] |
| m31 | `int64` | 1 | 2,401 | 0.0249 [0.0246–0.0263] | 0.0113 [0.0110–0.0113] | 0.493 [0.482–0.513] | 0.505 [0.495–0.512] |
| m31 | `int64` | 1 | 4,802 | 0.0970 [0.0955–0.104] | 0.0311 [0.0304–0.0345] | 1.20 [1.18–1.23] | 1.99 [1.97–2.07] |
| m31 | `int64` | 1 | 9,604 | 0.389 [0.389–0.395] | 0.0853 [0.0849–0.0876] | 2.84 [2.84–2.93] | 8.11 [7.89–8.20] |
| m31 | `int64` | 2 | 1,200 | 0.00922 [0.00915–0.0105] | 0.00925 [0.00914–0.00927] | 0.258 [0.253–0.269] | 0.0549 [0.0534–0.0582] |
| m31 | `int64` | 2 | 2,401 | 0.0373 [0.0361–0.0432] | 0.0286 [0.0281–0.0289] | 0.652 [0.638–0.664] | 0.225 [0.214–0.225] |
| m31 | `int64` | 2 | 4,802 | 0.143 [0.141–0.169] | 0.0828 [0.0807–0.0828] | 1.64 [1.62–1.69] | 0.851 [0.835–0.873] |
| m31 | `int64` | 2 | 9,604 | 0.571 [0.568–0.685] | 0.234 [0.233–0.234] | 4.03 [3.96–4.03] | 3.38 [3.30–3.38] |
| m31 | `int64` | 4 | 1,200 | 0.0109 [0.0106–0.0111] | 0.0221 [0.0215–0.0239] | 0.371 [0.367–0.377] | 0.0371 [0.0367–0.0379] |
| m31 | `int64` | 4 | 2,401 | 0.0431 [0.0422–0.0443] | 0.0690 [0.0679–0.0706] | 0.979 [0.965–1.01] | 0.140 [0.140–0.146] |
| m31 | `int64` | 4 | 4,802 | 0.170 [0.169–0.176] | 0.213 [0.212–0.218] | 2.55 [2.55–2.62] | 0.541 [0.538–0.563] |
| m31 | `int64` | 4 | 9,604 | 0.663 [0.652–0.666] | 0.636 [0.624–0.641] | 6.43 [6.34–6.44] | 2.12 [2.09–2.14] |
| m31 | `int64` | 8 | 1,200 | 0.0186 [0.0183–0.0198] | 0.0534 [0.0534–0.0552] | 0.672 [0.660–0.690] | 0.0440 [0.0432–0.0440] |
| m31 | `int64` | 8 | 2,401 | 0.0726 [0.0710–0.0743] | 0.171 [0.166–0.171] | 1.84 [1.81–1.89] | 0.161 [0.157–0.163] |
| m31 | `int64` | 8 | 4,802 | 0.286 [0.285–0.330] | 0.541 [0.532–0.546] | 4.79 [4.78–4.96] | 0.612 [0.611–0.627] |
| m31 | `int64` | 8 | 9,604 | 1.13 [1.10–1.20] | 1.64 [1.61–1.65] | 12.0 [11.8–12.0] | 2.34 [2.34–2.40] |

Local exponent in D between the two largest dimensions of each cell:

| Field | w | Zeebra quadratic | Zeebra divided | LinBox `PM_Basis` | LinBox Coppersmith |
|---|--:|--:|--:|--:|--:|
| goldilocks | 1 | 1.92 | 1.27 | 1.01 | 1.98 |
| goldilocks | 2 | 1.91 | 1.47 | 1.06 | 2.00 |
| goldilocks | 4 | 1.96 | 1.60 | 1.09 | 1.95 |
| goldilocks | 8 | 1.95 | 1.62 | 1.16 | 1.93 |
| m31 | 1 | 2.00 | 1.46 | 1.25 | 2.03 |
| m31 | 2 | 2.00 | 1.50 | 1.29 | 1.99 |
| m31 | 4 | 1.96 | 1.58 | 1.33 | 1.97 |
| m31 | 8 | 1.98 | 1.60 | 1.33 | 1.93 |

## 8. D = 16,807, `pt-poseidon2-rf2-rp3-s0@goldilocks`: an estimate

Nothing at D = 16,807 was run here. **Measured** on the laptop, on `pt-poseidon2-rf2-rp2-s0@goldilocks` (D = 2,401, the same family and field): LinBox's product costs 17.5 ns an entry in `Modular<Givaro::Integer>`, 12.6 times Zeebra's sequence step on the same operator. **Quoted** from the bench host: 27,059,270 stored cells, a one-member sequence of 1,545.4 s and certificate of 542.3 s, a reconstruction of 0.9 s, today's conversion of 2,090.8 s on one member and 196.75 s on 32 workers, and #1964's modelled block conversion of 120.9–123.0 s on 32 workers. **Extrapolated:**

| Quantity | Value | How |
|---|---|---|
| Applications, scalar | 33,615 | `2D + 1`, counted |
| LinBox scalar sequence, one thread (s) | 19,430 | the measured ratio 12.6 times the bench host's one-member sequence, 1,545.4 s |
| the same, by entries (s) | 14,610 | 17.5 ns an entry on the laptop, 27,059,270 cells at the smaller row's fill of 0.918 entries a cell, 33,615 applications |
| LinBox block sequence, any width, one thread (s) | ≥ 19,430 | the same applications, one column after another, plus the dense projections |
| Lex-basis recovery and certificate, one member (s) | 543 | LinBox supplies neither: Zeebra's 0.9 s and 542.3 s, quoted |

The generator, from the planted sequences of §7 at Goldilocks, scaled by its own local exponent; and the whole conversion it would give on one thread: the sequence by ratio, the generator, and the two quoted stages LinBox does not supply.

| w | LinBox generator | Measured at D | Seconds | Exponent | At D = 16,807 (s), extrapolated | Zeebra's, #1964, quadratic / divided (s), quoted | Conversion through LinBox, one thread (s), extrapolated |
|--:|---|--:|--:|--:|--:|--:|--:|
| 1 | `PM_Basis` | 2,401 | 14.1 | 1.01 | 101 | – | 20,074 |
| 1 | Coppersmith | 2,401 | 2.72 | 1.98 | 129 | – | 20,102 |
| 2 | `PM_Basis` | 2,401 | 9.11 | 1.06 | 71.2 | – | 20,044 |
| 2 | Coppersmith | 2,401 | 3.01 | 2.00 | 147 | – | 20,120 |
| 4 | `PM_Basis` | 2,401 | 7.07 | 1.09 | 59.3 | 2.57 / 1.31 | 20,032 |
| 4 | Coppersmith | 2,401 | 4.13 | 1.95 | 184 | 2.57 / 1.31 | 20,157 |
| 8 | `PM_Basis` | 2,401 | 6.94 | 1.16 | 66.8 | 4.83 / 4.08 | 20,040 |
| 8 | Coppersmith | 2,401 | 6.38 | 1.93 | 271 | 4.83 / 4.08 | 20,244 |

Beside it: Zeebra's conversion on one member is 2,090.8 s, so the route through LinBox is 9.55 times that before its generator is added.
