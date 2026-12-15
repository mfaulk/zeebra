# Forecast: point-task conversion at D = 117,649 (#2154, M44 G)

**Verdict:** rejected: the R_P = 4 conversion is infeasible in M44 and should not be attempted. If Goldilocks Poseidon2 R_F = 2, R_P = 4 has D = 117,649 and keeps R_P = 3's operator shape, no modeled route converts inside four hours. Today's scalar Wiedemann route needs 12.3 h (9.1–15.4 h) with its forward certificate and 9.2 h (6.8–11.5 h) with the moment certificate. Even at a 140 GB/s streaming floor its sequence alone takes 4.4 h. An eight-vector block Wiedemann would take 6.0 h (4.5–7.5 h). The dense routes take about 22 h. Memory fits 256 GiB only if the conversion stops copying the graded basis: 296 GiB (252–345) today, 164 GiB (138–192) with a borrowed basis. The graded basis call itself forecasts 360 GiB (316–407) at R_P = 3's peak per operator entry. Calibration error at D = 16,807: memory coefficients predicted from D = 2,401 land within −2.7% to +4.4%, the operator and product-count formulas are exact, and the synthetic product is 11% slower than the real one in the same session.

**Measured at:** `9d4b0bfd` (records, model and probe; tag `measured/2154-forecast`). The library is `main` at `b7ed49be` plus the ignored timing test `point_operator_scaling_timing` (`a0424e90`). Threadripper PRO 5995WX (64 cores, 502 GB), rustc 1.99.1, `--release`, `CARGO_INCREMENTAL=0`, 2026-12-15. **Development figures:** unpinned, no reservation, beside other sessions (load average 66–112 of 128 threads). Time forecasts scale archived pinned stages by ratios read within this one session. Archived figures come from `9b61b171` (M43 Z0 and V) and `49757a2a` (M42 S), as `model.py` records. Neither commit's stage code differs from `b7ed49be` on this route.

**Records:** [`research/2154-forecast/`](../../research/2154-forecast/README.md) (`runs.jsonl`, `timing.csv`, `model.py`, which prints every table below).

**Issue:** #2154, for #2160 (the R_P = 3 point on the bench host), #1966 and #1778.

## 1. The scenario, and what is not assumed

The Goldilocks rows give D = 7⁴ = 2,401 at R_P = 2 with 11 variables and D = 7⁵ = 16,807 at R_P = 3 with 12. The R_P = 4 row has 13 variables, all of degree 7. Its Bézout bound is 7¹³, so it does not bound D near 7⁶. **D = 117,649 is a conjecture from two points.** Every forecast is therefore also given as a function of D (§5). The criterion in §6 reads quantities that the R_P = 4 graded basis and its operator read-off (about 77 s) report before any sequence product.

The operator shape is the second assumption. The last variable's operator has k fully dense columns, and every other column is a unit vector. k is 258 at D = 2,401 and 1,610 at 16,807, a growth of 6.24 for a 7× step. The central scenario repeats that growth, giving k = 10,047. The low and high scenarios take 5.5 and 7.0, giving k = 8,855 and 11,270.

## 2. Formula checks on the measured rows

The probe recomputes the graded basis for both rows and converts it twice, once with each certificate.

| Row | D | Dense columns k | Cells = kD | Operator bytes, 8kD + 24D | Measured | Products 2D − 1 | Measured | Lex equal across certificates |
|---|--:|--:|--:|--:|--:|--:|--:|---|
| R_P = 2 | 2,401 | 258 | 619,458 | 5,013,288 | 5,013,288 | 4,801 | 4,801 | yes |
| R_P = 3 | 16,807 | 1,610 | 27,059,270 | 216,877,528 | 216,877,528 | 33,613 | 33,613 | yes |

The R_P = 3 operator has 24,421,474 entries, which equals M43's count for the same row (`last-operator-memory.md`). Both rows read every border column off the basis with zero normal forms. #1778's border closure, 26× its output at D = 8,192, therefore does not arise on this family while the staircase stays readable. If the R_P = 4 staircase is not readable, the closure would hold about 26 × 8.8 GiB = 230 GiB on top of the basis. That case is infeasible without #1778's fix.

## 3. Memory per operator entry

All heap figures come from the repository's tracking allocator and count requested bytes. E is the number of stored operator entries.

| Row | E | Tail terms / E | Graded basis live / E (bytes) | Basis call peak / E | Conversion peak above the basis / E | Operator + Krylov / E |
|---|--:|--:|--:|--:|--:|--:|
| R_P = 2 | 566,436 | 1.107 | 113.6 | 315.3 | 150.4 | 16.2 |
| R_P = 3 | 24,421,474 | 1.085 | 116.8 | 317.4 | 144.1 | 10.1 |

Using R_P = 2's coefficients to predict R_P = 3 gives 0.973 of the measured graded basis, 1.044 of the conversion peak and 0.993 of the basis call peak. At R_P = 3 the conversion's 3.52 GB peak above the basis is mostly the `basis.to_vec()` copy in [`quotient_algebra.rs`](../../src/grobner/fglm/quotient_algebra.rs) (2.85 GB). The operator accounts for 0.22 GB, the Krylov workspace for 0.03 GB and indexes for about 0.42 GB. The moment certificate leaves the peak unchanged (3.51 GB). Without the copy the conversion would add 27.3 bytes per entry, not 144.1. At N = 13 a term grows from 56 to 64 bytes, so the forecast multiplies every per-entry coefficient by 64/56. The low and high cases widen by the R_P = 2 → R_P = 3 prediction error.

## 4. Per-product time

The sequence takes 2D − 1 transpose products and the forward certificate takes D forward products. Each is a pass over the operator. A synthetic Goldilocks operator of the same shape (k dense columns, the rest unit vectors) was timed at both sizes in one session. Each figure is the median of three products after a warm-up.

| D | Team | Transpose (ms) | Forward (ms) | Block of 8, per vector (ms) | Transpose ns/cell | Operator streamed (GB/s) |
|--:|--:|--:|--:|--:|--:|--:|
| 16,807 | 1 | 56.85 | 41.65 | 38.95 | 2.100 | 3.8 |
| 16,807 | 16 | 8.38 | 6.70 | 4.89 | 0.309 | 25.9 |
| 16,807 | 32 | 6.51 | 7.37 | 3.47 | 0.240 | 33.3 |
| 117,649 | 1 | 3,795.86 | 2,130.37 | 1,736.13 | 3.211 | 2.5 |
| 117,649 | 8 | 718.10 | 235.61 | 225.46 | 0.607 | 13.2 |
| 117,649 | 16 | 385.75 | 256.81 | 198.61 | 0.326 | 24.5 |
| 117,649 | 32 | 225.32 | 163.87 | 144.35 | 0.191 | 42.0 |

The team-8 row at D = 16,807 is in `timing.csv`. At team 16 in the same session, the probe's real R_P = 3 sequence took 7.54 ms a product against the synthetic 8.38 ms (real/synthetic 0.90). The forecast widens its time range by this 11% in each direction. A 9.5 GB operator does not fit in cache. At 32 members the product streams it at 42 GB/s under this load. That rate is under a third of the 204.8 GB/s peak of the machine's eight DDR4-3200 channels, so a quiet box should do better. The 140 GB/s streaming floor used below is an assumption, not a reading. An eight-vector block reads the operator once for eight vectors, but it gains only 1.56× per vector at 32 members because the multiply-adds then bound it.

## 5. Forecast at D = 117,649

Each stage scales an archived pinned R_P = 3 stage by three factors: the product-count ratio, the synthetic per-product ratio at the same team, and the scenario's cell ratio. The table shows the fastest team, which was 32. Reconstruction and extraction scale as D² from R_P = 3's 0.92 s and 2.88 s. The read-off scales with cells from 1.77 s.

| Quantity | low | central | high |
|---|--:|--:|--:|
| Dense columns k | 8,855 | 10,047 | 11,270 |
| Operator entries E (10⁹) | 0.94 | 1.07 | 1.20 |
| Operator (GiB) | 7.8 | 8.8 | 9.9 |
| Graded basis live (GiB) | 113.7 | 132.6 | 152.9 |
| Graded basis call peak at R_P = 3's peak per entry (GiB) | 315.5 | 360.4 | 407.0 |
| Scalar sequence, 2D − 1 products | 6.7 h | 9.1 h | 11.4 h |
| Sequence at a 140 GB/s streaming floor | 3.9 h | 4.4 h | 5.0 h |
| Forward certificate, D products | 2.3 h | 3.1 h | 3.9 h |
| Reconstruction, extraction, read-off | 254 s | 263 s | 273 s |

| Strategy | Conversion time, low / central / high | Peak with the graded basis (GiB), low / central / high | ≤ 4 h | ≤ 256 GiB |
|---|--:|--:|---|---|
| Scalar Wiedemann, forward certificate (default) | 9.1 h / 12.3 h / 15.4 h | 252 / 296 / 345 | no | low only |
| Scalar Wiedemann, moment certificate (#1965) | 6.8 h / 9.2 h / 11.5 h | 252 / 296 / 345 | no | low only |
| Moments, conversion borrows the basis (no `to_vec`) | 6.8 h / 9.2 h / 11.5 h | 138 / 164 / 192 | no | yes |
| Block Wiedemann, 8 vectors, borrowed (not built) | 4.5 h / 6.0 h / 7.5 h | 138 / 164 / 192 | no | yes |
| Classical walk: sparse operator, dense echelon, 32 ideal workers | 21.7 h | 225 / 245 / 266 | no | not at high |
| Explicit dense operator and echelon, 32 ideal workers | 21.7 h | 320 / 339 / 359 | no | no |

- **Dense routes.** One dense eight-byte matrix of side 117,649 takes 103 GiB. The walk needs an echelon of that size, and an explicit route needs two. The time is the D³ scaling of Katsura-13's walk (105.3 s on one thread at D = 4,096, `m43-v-adoption.md` §2.3), divided by 32 ideal workers. Both routes fail the time limit by more than 5×.
- **Matrix-free last operator (#1966).** It drops the 8.8 GiB operator, 3% of today's 296 GiB. Each product would then read 64-byte tail terms in place of 8-byte cells, about 8× the bytes. At the 140 GB/s floor the sequence would take at least 8 × 4.4 h. It does not help at this dimension.
- **Block Wiedemann** charges 8× the scalar reconstruction for its matrix recurrence. No block moment certificate exists, so the figure leaves certification out. It is still over four hours at the low end.
- **The basis.** These forecasts cover conversion only. The point task also needs the R_P = 4 graded basis, which M43's campaign did not finish in four hours (stopped at 53.4 GiB). The basis's final live size (133 GiB central) and, if F4's peak per entry holds, its call peak (360 GiB) are each a larger obstacle than conversion memory.

## 6. Feasibility criterion

The largest dimension that fits in the central scenario: entries grow as D^1.94 (k as D^0.94), a sequence as D^2.94, the walk as D³ and its echelon as D².

| Strategy | Largest D, conversion ≤ 4 h | Largest D, peak ≤ 256 GiB |
|---|--:|--:|
| Scalar Wiedemann, forward certificate (default) | 80,274 | 109,133 |
| Scalar Wiedemann, moment certificate | 88,647 | 109,133 |
| Moments, borrowed basis | 88,647 | 148,188 |
| Block Wiedemann, 8 vectors, borrowed | 102,468 | 148,181 |
| Classical walk | 66,997 | 120,369 |
| Explicit dense | 66,997 | 102,256 |

The criterion does not assume D. Read D, k and E from the graded basis and the operator read-off. Attempt the conversion only if both conditions hold:

- **Time:** (2D − 1) · 8kD bytes ÷ 42 GB/s + 300 s ≤ the four hours minus the basis time. 42 GB/s is the rate this session read at 32 members. At D = 117,649 with a free basis, this needs k ≤ 2,700, a quarter of the forecast. At the 140 GB/s floor it needs k ≤ 8,900.
- **Memory:** (116.8 + 144.1) × (64/56) × E ≤ 256 GiB today, so E ≤ 0.92 × 10⁹. With a borrowed basis, (116.8 + 27.3) × (64/56) × E ≤ 256 GiB, so E ≤ 1.67 × 10⁹. The basis call's own peak must also fit.

## 7. What follows

- **#2160 (the R_P = 3 point on the bench host).** Run `m34_matrix --moment-certificate` beside Z0 at 16 and 32 workers. At R_P = 3 the probe's forward certificate took 139 s and the moment certificate 0.1 s, with an equal lex basis. The archived certificate is 66–73 s of Z0's 325.4 s at 32 workers. Removing it is about the 20% that G's target asks for, before any other change. `--wiedemann-workers 32` does not help at this size: M43 V read the 32-member team 1.09× slower than 16 (sequence 125.9–135.7 s against 129.8–144.1 s). At D = 117,649 the synthetic product does gain from 32 members (§4). Do not schedule an R_P = 4 conversion. If an R_P = 4 graded basis ever completes, apply §6 to its read-off first.
- **#1966.** Not worth building at either dimension. The operator is 6% of the R_P = 3 conversion peak and 3% of the R_P = 4 forecast. The lever is the copied basis: borrowing it in `QuotientAlgebra` cuts the R_P = 4 forecast from 296 GiB to 164 GiB and the R_P = 3 conversion peak from 3.52 GB to about 0.67 GB. This is the experiment `last-operator-memory.md` already named. Re-scope #1966 to that experiment, or file it separately.
- **#1778.** It does not arise on this family while read-off covers every border column (§2).
- **Beyond M44.** Conversion at this size is bound by streaming the operator. A route under four hours needs fewer passes, as in block Wiedemann with a block certificate and more than eight vectors, or fewer bytes per pass. A faster product kernel alone cannot do it.
