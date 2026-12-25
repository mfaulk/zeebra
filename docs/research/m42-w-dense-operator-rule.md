# M42 W: the Wiedemann route's routing rule, from operation counts (#1233)

**Verdict:** adopted: `DenseOperatorRule::OperationCount` is the default ([`m42-w-adoption.md`](m42-w-adoption.md)). When written: `DenseOperatorRule::OperationCount` is built behind a switch, off by default. On development reads it meets W's adoption gate on every conversion row when the sequence runs on a team, and misses it on Katsura-13 when the team is off. The shipped rule misses it on Katsura-13 by 2.6–3.2× and on Katsura-14 by not completing.

**Status:** rule and development reads done, 2026-12-10. The pinned read and the default flip wait for package A's Z0 and for package S's team (`FglmOptions::wiedemann_workers`) to be adopted.

**Measured at:** Zeebra `18fffae5` (tag `measured/1233-dense-operator-rule`), `--release` with `research-sigf4`, built with `CARGO_INCREMENTAL=0` in an empty target directory. Threadripper PRO 5995WX (64 cores, 502 GB), 2026-12-10. **Development figures**: `taskset` to 8 or 16 cores from CPU 8, no CCD reserved, other agents building and measuring (load average 6–49 before a cell), one attempt a cell. Katsura-14's classical figures are quoted from M41 F at `8548a407`.
Records: [`research/1233-dense-operator-rule/`](../../research/1233-dense-operator-rule/).

## 1. The question

`ConversionStrategy::Adaptive` declines a last operator as `DenseOperator` when its stored cells plus unit columns, `c`, exceed `D² / 4`. That cut was set when both conversion routes built all `N` multiplication operators (#1039). Since #1239 the Wiedemann route builds one, and since #1802 its scalar sequence can run on a team. Katsura sits at `c / D²` = 0.29–0.30, so it is declined, and M41 F's dense ladder ran the classical walk: 36.7 GiB at D = 4,096, and no completion inside the discovery tier at D = 8,192.

## 2. The counts

Both routes are counted in operations of length `D` (a row operation of the classical span, or `D` cells of an operator–vector product), following #1017.

| Term | Count | Threads |
|---|---|---|
| Wiedemann, scalar sequence | `2D − 1` transpose products, `c` cells each | the team (#1802) |
| Wiedemann, certificate | `D` products, `c` cells each | one |
| Classical, the walk | `R · D`, with `R` = 0.503–0.527 `D²` on every dense row | one |
| Classical, the other `N − 1` operators | not known before they are built | the border batch's workers |

**Katsura-13 at 2⁶⁴ − 353** (D = 4,096, N = 13), counted and timed here:

- `c` = 4,887,884, so `c / D²` = 0.291 (Katsura-14: 19,305,851 and 0.288). The other twelve operators hold 124.9 million cells, 25.6 times the last.
- Wiedemann: 8,191 + 4,096 products, 6.01 × 10¹⁰ cell operations, 0.874 `D³`.
- Classical: `R` = 8,435,437 = 0.503 `D²`, so 3.46 × 10¹⁰, 0.503 `D³`. The Wiedemann walk does 1.74 times the classical walk's operations, as #1017 found on smaller rows.

**The team.** On Katsura-13 the sequence took 63.9–65.6 s on one thread, 9.8–10.1 s on 8 members and 8.3–12.3 s on 16: 6.3–6.7× and 5.2–7.9×. On Katsura-14 it took 510 s, 70–71 s and 77–84 s: 7.1–7.3× and 6.0–6.6×. #1802 measured 2.0× on 4 and 3.9× on 8 on a laptop. The rule takes a member as half a thread, so the sequence's `2c` becomes `4c / team`. That understates 8 members here and overstates 16.

**The other operators.** The classical arm's operator stage, in units of the same run's walk:

| Row | Field | Border workers | Operators (s) | Walk (s) | Operators, in `D³` | Credit, in `D³` |
|---|---|--:|--:|--:|--:|--:|
| Katsura-13 | 2⁶⁴ − 353 | 1 | 199.6 | 100.7 | 1.00 | 0.87 |
| Katsura-13 | 2⁶⁴ − 353 | 4 | 56.5 | 100.6 | 0.28 | 0.22 |
| Katsura-13 | 2⁶⁴ − 353 | 8 | 50.3–53.4 | 113.8–126.4 | 0.21–0.22 | 0.11 |
| Katsura-13 | 2⁶⁴ − 353 | 16 | 27.2–29.3 | 113.2–118.2 | 0.12–0.13 | 0.055 |
| Katsura-14 | 2⁶⁴ − 353 | 8 | 460.6 | 797.8 | 0.29 | 0.12 |
| `katsura-11` | 65537 | 16 | 0.38 | 0.62 | 0.31 | 0.047 |
| `katsura-12` | 65537 | 16 | 2.93 | 5.57 | 0.27 | 0.051 |
| `pquad-10-1` | 65537 | 16 | 0.13 | 0.61 | 0.11 | 0.035 |
| `pquad-11-1` | 65537 | 16 | 0.80 | 4.88 | 0.083 | 0.035 |

The 1- and 4-worker rows of Katsura-13 and the Katsura-14 row are M41 F's (`m41-f-conversion-ladder.md` §3). The credit is `(N − 1) · c / (4 · b)` for `b` border workers: a quarter of the last operator's cells for each other operator. It is 0.15–0.88 of what each of the nine rows paid, so on these rows it never charges the classical route for more than it spent.

## 3. The rule

`Adaptive` under `DenseOperatorRule::OperationCount` declines when

```
c · w(team)  >  D² / 2  +  (N − 1) · c / (4 · b),      w(1) = 3,   w(t) = 1 + 4 / t  for t ≥ 2
```

- `team` is the team the sequence will run on: `wiedemann_workers`, capped at the available parallelism and at one member per 50,000 cells (#1802's `product_workers`).
- `b` is the border batch's workers, capped at the available parallelism, and 1 unless the construction is `BatchedBorder`.
- It is evaluated in integers (`operation_count_declines` in `src/grobner/fglm/wiedemann.rs`). The `D < 128` branch is unchanged.

As a cut on `c / D²` for Katsura-13's N = 13:

| Team | Border workers | Declines above |
|--:|--:|--:|
| 1 | 16 | 0.178 |
| 1 | 8 | 0.190 |
| 1 | 1 | never |
| 8 | 8 | 0.444 |
| 8 | 16 | 0.381 |
| 16 | 16 | 0.471 |

With no credit the cuts are 1/6, 1/3 and 0.40 at teams of 1, 8 and 16, and 1/2 in the limit. The shipped 0.25 sits between the one-thread cut and the team's.

**The rule assumes one rate for both walks, and the rates differ by field.**

| Row | Sequence (ns per cell) | Certificate (ns per cell) | Classical walk (ns per element) |
|---|--:|--:|--:|
| Katsura-13, 2⁶⁴ − 353 | 1.60–1.64 | 2.05–2.20 | 3.28–3.66 (2.91 reserved, M41 F) |
| Katsura-14, 2⁶⁴ − 353 | 1.61 | 2.04–2.13 | 2.88 (M41 F) |
| `katsura-11`, 65537 | 1.16 | 0.73 | 1.14 |
| Poseidon2 R_P = 2, KoalaBear | 1.22 | 0.41 | 0.50 |

At 65537 the rates agree and the count predicts the times. At 2⁶⁴ − 353 a product cell costs about half a walk element, so the count overcharges the Wiedemann route there; at KoalaBear a cell costs twice an element, and it undercharges it. The rule carries no rate term: one would be a constant per field and machine, and the team's margin makes it unnecessary on the conversion rows.

## 4. What the rule decides, against the faster route

Conversion seconds (`fglm_ns`), the faster forced route in bold.

| Row | D | `c / D²` | Team | Border workers | Quarter rule | Operation count | Classical | Wiedemann | Regret of the count |
|---|--:|--:|--:|--:|---|---|--:|--:|--:|
| Katsura-13, 2⁶⁴ − 353 | 4,096 | 0.291 | 8 | 8 | classical | Wiedemann | 180.4 | **52.4** | 1.00 |
| Katsura-13, 2⁶⁴ − 353 | 4,096 | 0.291 | 16 | 16 | classical | Wiedemann | 146.6 | **55.4** | 0.94 |
| Katsura-13, 2⁶⁴ − 353 | 4,096 | 0.291 | 1 | 8 | classical | classical | 180.4 | **110.8** | 1.49 |
| Katsura-13, 2⁶⁴ − 353 | 4,096 | 0.291 | 1 | 16 | classical | classical | 146.6 | **107.7** | 1.33 |
| Katsura-14, 2⁶⁴ − 353 | 8,192 | 0.288 | 8 | 8 | classical | Wiedemann | 1,260.5 (selected tier, M41 F) | **397.1** | 1.04 |
| Katsura-14, 2⁶⁴ − 353 | 8,192 | 0.288 | 16 | 16 | classical | Wiedemann | no completion (M41 F) | **412.8** | 1.00 |
| `katsura-11`, 65537 | 1,024 | 0.300 | 1 | 16 | classical | classical | 1.060 | **1.043** | 1.02 |
| `katsura-12`, 65537 | 2,048 | 0.297 | 1 | 16 | classical | classical | 8.755 | **8.682** | 1.01 |
| `pquad-10-1`, 65537 | 1,024 | 0.246 | 1 | 16 | Wiedemann | classical | **0.787** | 0.898 | 1.00 |
| `pquad-11-1`, 65537 | 2,048 | 0.226 | 1 | 16 | Wiedemann | classical | **5.801** | 5.961 | 1.00 |
| Poseidon2 R_P = 2, KoalaBear | 729 | 0.226 | 2 | 8 | Wiedemann | classical | **0.2535** | 0.2542 | 1.06 |
| Poseidon2 R_P = 2, Goldilocks | 2,401 | 0.107 | 8 | 8 | Wiedemann | Wiedemann | 10.94 | **3.33** | 0.97 |
| Feistel-MiMC 9 rounds, 2⁶⁴ − 59 | 19,683 | 0.0001 | 1 | 8 | Wiedemann | Wiedemann | not run | **7.30** | 1.05 |

- Regret is the count's own arm over the faster forced arm; below 1.00 is run-to-run spread on an unreserved machine.
- **With the team the count is right on every row.** On Katsura-13 it turns a 2.6–3.2× loss into the faster route.
- **With the team off it declines Katsura-13 at 2⁶⁴ − 353 and loses 1.33–1.49×.** That is §3's rate difference: 0.874 `D³` of products against 0.56–0.61 `D³` of walk and credit is a loss by count, and a win at half the rate.
- At 65537 the two routes tie on Katsura (#1039's 1,273–2,260 ms operator stage on `katsura-11` is 382–403 ms on this tree, so #1017's predicted 1.7–2.6× is not there), and the count takes the classical walk on `pquad-10-1`, where the quarter rule loses 1.09–1.14×.
- The KoalaBear row is the one the count moves the wrong way, by 1.06 on a 0.25 s conversion.
- The `pquad` and `katsura` rows at 65537 are `lex_pipeline`'s forced arms (`small_prime.py`), whose sequence is on one thread. It has no count arm, so their regret is the route the count picks over the faster one.

## 5. Equality

- **Unit test** (`the_dense_operator_rule_changes_the_route_and_not_the_basis`): on Katsura-8 at 2³¹ − 1 (D = 128) the quarter rule declines and the count keeps the operator; both rules and both forced routes return one lex basis.
- **Rows.** Every arm of a row returned the same `basis_sha256`:

| Row | D | Arms | Lex digest | Point |
|---|--:|---|---|---|
| Katsura-7, 2⁶⁴ − 353 | 64 | default, classical, Wiedemann, count | `7af01f219af7` | |
| Feistel-MiMC 6 rounds | 729 | the same four | `42b35ea9cba6` | |
| Feistel-MiMC 3 rounds, point | 27 | the same four | `806003322675` | found, verified, four of four |
| Poseidon2 R_P = 2, KoalaBear, seed 1, point | 729 | the same four | `eb797a0b8279` | found, verified, four of four |
| Poseidon2 R_P = 2, Goldilocks, point | 2,401 | the same four | `c0479e569253` | found, verified, four of four |
| Feistel-MiMC 9 rounds | 19,683 | default, Wiedemann, count, at 8 and 16 | `1938565ad9b3` | |
| Katsura-13 | 4,096 | all six, at 8 and 16 | `0db8cc0c4398` | |
| Katsura-14 | 8,192 | Wiedemann and count at 8 and 16, serial Wiedemann at 16 | `ae892d2f132f` | |

"Verified" is `tools/permutation_models.py` accepting the point on the original statement and rejecting every one-coordinate mutation of it, as in M41 F. A verified point does not certify a complete solution list.

## 6. Both routes forced on the conversion rows

`m34_matrix --task lex --stages` under the discovery tier (30 minutes, 64 GiB). Arms: **default** is the library as shipped (quarter rule, sequence on one thread); **classical** and **Wiedemann** force the route; **count** is `adaptive` under the operation count. Wiedemann and count run the sequence on a team of the cell's workers; **serial** leaves it on one thread. Seconds; peak RSS in GiB. Katsura-13's default cells carried the team flag, which the quarter rule declines before reading (the records' README).

| Row | Workers | Arm | Route | Call | Basis | Conversion | Operators | Sequence | Certificate | Walk | Peak RSS |
|---|--:|---|---|--:|--:|--:|--:|--:|--:|--:|--:|
| Katsura-13 | 1 | Wiedemann | Wiedemann | 126.6 | 20.6 | 106.0 | 0.3 | 63.9 | 41.0 | | 1.36 |
| Katsura-13 | 8 | default | classical (`DenseOperator`) | 172.6 | 3.5 | 169.1 | 50.3 | | | 118.2 | 21.1 |
| Katsura-13 | 8 | classical | classical | 183.6 | 3.2 | 180.4 | 53.4 | | | 126.4 | 20.6 |
| Katsura-13 | 8 | Wiedemann | Wiedemann | 55.7 | 3.2 | 52.4 | 0.3 | 9.8 | 41.6 | | 1.36 |
| Katsura-13 | 8 | count | Wiedemann | 55.8 | 3.2 | 52.5 | 0.3 | 10.1 | 41.4 | | 1.36 |
| Katsura-13 | 8 | Wiedemann, serial | Wiedemann | 114.1 | 3.3 | 110.8 | 0.3 | 65.6 | 44.1 | | 1.36 |
| Katsura-13 | 8 | count, serial | classical (`DenseOperator`) | 167.9 | 3.2 | 164.7 | 50.4 | | | 113.8 | 21.1 |
| Katsura-13 | 16 | default | classical (`DenseOperator`) | 144.8 | 2.5 | 142.3 | 27.2 | | | 114.2 | 36.6 |
| Katsura-13 | 16 | classical | classical | 148.9 | 2.2 | 146.6 | 27.8 | | | 118.2 | 35.6 |
| Katsura-13 | 16 | Wiedemann | Wiedemann | 57.6 | 2.1 | 55.4 | 0.3 | 12.3 | 42.1 | | 1.36 |
| Katsura-13 | 16 | count | Wiedemann | 54.3 | 2.1 | 52.1 | 0.3 | 8.3 | 42.8 | | 1.36 |
| Katsura-13 | 16 | Wiedemann, serial | Wiedemann | 111.2 | 3.4 | 107.7 | 0.3 | 64.6 | 42.0 | | 1.36 |
| Katsura-13 | 16 | count, serial | classical (`DenseOperator`) | 146.1 | 2.5 | 143.6 | 29.3 | | | 113.2 | 36.1 |
| Katsura-14 | 8 | classical, selected tier (M41 F) | classical | 1,286.3 | 25.8 | 1,260.5 | 460.6 | | | 797.8 | 116.7 |
| Katsura-14 | 8 | Wiedemann | Wiedemann | 423.4 | 26.1 | 397.1 | 1.1 | 70.3 | 323.1 | | 5.22 |
| Katsura-14 | 8 | count | Wiedemann | 438.7 | 25.9 | 412.6 | 1.1 | 71.4 | 337.4 | | 5.22 |
| Katsura-14 | 16 | Wiedemann | Wiedemann | 429.3 | 16.3 | 412.8 | 1.0 | 76.7 | 332.6 | | 5.22 |
| Katsura-14 | 16 | count | Wiedemann | 444.6 | 32.4 | 411.8 | 1.1 | 84.3 | 323.9 | | 5.22 |
| Katsura-14 | 16 | Wiedemann, serial | Wiedemann | 862.3 | 16.7 | 845.4 | 1.0 | 510.0 | 331.9 | | 5.22 |
| Feistel-MiMC 9 | 8 | default | Wiedemann | 7.8 | 0.0 | 7.8 | 0.03 | 3.6 | 2.3 | | 0.04 |
| Feistel-MiMC 9 | 8 | Wiedemann | Wiedemann | 7.3 | 0.0 | 7.3 | 0.03 | 3.3 | 2.2 | | 0.04 |
| Feistel-MiMC 9 | 8 | count | Wiedemann | 7.7 | 0.0 | 7.7 | 0.03 | 3.4 | 2.3 | | 0.04 |
| Feistel-MiMC 9 | 16 | default | Wiedemann | 7.8 | 0.0 | 7.8 | 0.03 | 3.5 | 2.3 | | 0.04 |
| Feistel-MiMC 9 | 16 | Wiedemann | Wiedemann | 7.8 | 0.0 | 7.8 | 0.03 | 3.6 | 2.3 | | 0.04 |
| Feistel-MiMC 9 | 16 | count | Wiedemann | 7.9 | 0.0 | 7.9 | 0.03 | 3.6 | 2.3 | | 0.04 |

- **Katsura-13.** The Wiedemann route converts in 52–55 s against 142–180 s, and in 1.36 GiB against 21–37 GiB. It builds one operator of 4.9 million cells where the classical walk builds thirteen of 130 million. On one worker it is a 126.6 s call; M41 F read the classical walk's at 319.5 s.
- **The certificate is now the Wiedemann route's largest stage**: 41–44 s on one thread at every count on Katsura-13 and 323–337 s on Katsura-14, 76–82% of the conversion once the sequence is on a team (#1828).
- **Katsura-14 converts inside the discovery tier on the Wiedemann route**: 397–413 s and 5.2 GiB at 8 and 16 workers, against 1,260 s and 117 GiB for the classical walk under the selected tier and no completion under the discovery tier at any count (M41 F). With the sequence on one thread it takes 845.4 s. Its default and classical arms were not run here.
- The sequence takes 510.0 s on one thread at D = 8,192, 70–71 s on 8 members and 77–84 s on 16: the second eight add nothing there.
- **Feistel-MiMC 9 rounds.** Its operator has 36,083 cells, under the team's 100,000-cell gate, so every arm is the same computation and the spread (7.3–7.9 s) is the machine's. The classical walk was not run: at `R` = 0.50 `D²`, which Feistel-MiMC 6 rounds measured, it is 3.8 × 10¹² row operations, two to four hours at this field's rates, against the tier's 30 minutes. That is a projection.
- Not read: Katsura-15, and any arm at 32 workers.

## 7. Verdict against W's adoption gate

The gate (plan §6): on every conversion row the default conversion route is within 1.10× of the faster forced route, and no row's conversion is slower than 1.02× of Z0. Conversion seconds over the faster forced arm's:

| Row | Workers | Shipped default | Count, team on | Count, team off |
|---|--:|--:|--:|--:|
| Katsura-13 | 8 | 3.23 | 1.00 | 3.14 |
| Katsura-13 | 16 | 2.57 | 0.94 | 2.59 |
| Katsura-14 | 8 | does not complete (M41 F) | 1.04 | not run: it takes the shipped route |
| Katsura-14 | 16 | does not complete (M41 F) | 1.00 | not run: it takes the shipped route |
| Feistel-MiMC 9 | 8 | 1.06 | 1.05 | 1.05 |
| Feistel-MiMC 9 | 16 | 0.99 | 1.00 | 1.00 |

- **The shipped rule fails the gate** on both Katsura rows.
- **The operation count with the team on meets the 1.10× half on every row**, on development reads.
- **With the team off it fails on Katsura-13**, at the shipped rule's own figure, because it then takes the shipped rule's route, and it would on Katsura-14 for the same reason. Against the serial Wiedemann arm the loss on Katsura-13 is 1.33–1.49×.
- **Katsura-14 inside the discovery tier**, M42's *conversion fits* tier, is met by the Wiedemann route at 8 and 16 workers with the team (397–413 s, 5.2 GiB) and without it (845 s). The default reaches it only with the flip.
- **The 1.02×-of-Z0 half cannot be read**: package A has not frozen Z0.
- Lex digests are unchanged on every row (§5).

So W's adoption depends on S's: the default flip is `dense_operator_rule: OperationCount` together with a `wiedemann_workers` default of 8 or more.

## 8. What the pinned read needs

1. Package A's Z0, for the 1.02× half and as the commit both arms are built beside.
2. S's team adopted, or the read taken with `--wiedemann-workers` at the cell's count and the flip held until it is.
3. `m34_matrix --task lex --stages` through `tools/bench-job` in publication mode on reserved CCDs, on Katsura-13, Katsura-14 and Feistel-MiMC 9 rounds at 8 and 16 workers: the default, `--conversion classical` and `--conversion wiedemann`. Katsura-14's classical arm needs the selected tier (117 GiB at 8 workers) or is quoted.
4. One digest per row across the arms.
5. A speed claim follows the speed-claim rule (nine clean pairs on a held-out row); with fewer it is a single read.

## 9. Limits

- One attempt a cell on an unreserved machine. Ratios near 1.00 are not resolved; the route-level ratios (1.3× and up) are far outside the spread seen (the same computation read 7.3–7.9 s).
- The credit for the other operators is a lower bound fitted to nine rows of two families. A family whose other operators are cheaper than a quarter of the last one's cells each would be over-credited.
- The rate difference in §3 is measured on three fields and not explained here.
- `c / D²` between 0.18 and 0.47 changes route with the team size and the border workers, so the route on such a row depends on the machine's available parallelism. The lex basis does not.
