# M42 W: the pinned adoption read of the operation-count rule (#1233)

**Verdict:** adopted: `FglmOptions::recommended()` routes a dense last operator by `DenseOperatorRule::OperationCount` (#1835). On the re-read (§4), with #1864 fixed and the Wiedemann team at its default of 16, the default is within 1.00 of the faster forced route on every row read (Katsura-13 at 0.30, 0.11 and 0.10 of Z0 at 1, 8 and 16 workers; Katsura-14 in 123 s), the sparse row converts at 1.00 of Z0 on nine pairs at 1 and at 8 workers, and every lex digest is Z0's. The first read (§1–§3) deferred it: the sparse row then read 1.08× of Z0, which was the certificate's one-thread path (#1864), not the rule.
**Status:** adopted, 2026-12-12. First read 2026-12-10 on a Wiedemann team of 8; re-read 2026-12-12 on the default team of 16 after #1882 fixed #1864. The rule and its development reads are in [`m42-w-dense-operator-rule.md`](m42-w-dense-operator-rule.md); this note is the read its §8 asks for, against the gate in [`MILESTONE-SOLVING-AT-SCALE.md`](../MILESTONE-SOLVING-AT-SCALE.md) §6.
**Measured at:** Zeebra `49757a2ae30d95b3b1a4c54a4f17f839178e9d16` (`main` at `b0ee9d31` with #1835's commit), `--release`, against the frozen Z0 binary (`610eb940`, tag `measured/1804-z0`). Threadripper PRO 5995WX (64 cores, 502 GB), 2026-12-10, `tools/bench-job` attempts on whole CCDs (CPUs 40–55) with the SMT siblings idle. **Dev mode beside other sessions.** Each arm is paired with the Z0 binary inside its job; absolute seconds are not quiet-box figures. The re-read (§4) is at `d291ebe5bb4cf575e88914adea2a03c16c4c5233` (#1835's commit on `main` at `17054353`, which has #1882) with `main` itself read at `fc1c40f5c914c65f468c7278d824519f0d3ee662` (#1882's commit on `6f22e1e7`), the same build recipe and Z0 binary, 2026-12-12, CPUs 24–39 (CCDs 3–4), dev mode beside other sessions.
Records: [`research/1233-w-adoption/`](../../research/1233-w-adoption/); Katsura-13's are package S's, [`research/1779-s-adoption/`](../../research/1779-s-adoption/).
**Issue:** #1233. Pull request #1835.

## 1. The read

`m34_matrix --task lex --stages` on package A's conversion rows with the discovery tier's limits. Arms: the Z0 binary; `default`, the candidate's preset (`DenseOperatorRule::OperationCount`) with `--wiedemann-workers 8`; and each route forced on the candidate (`--conversion wiedemann`, `--conversion classical`).

| Row | Workers | Arm | Conversion (s) | ÷ Z0 | Route | Peak RSS (GiB) |
|---|--:|---|--:|---|---|--:|
| `conv-katsura-13@wide64` (D = 4,096) | 8 | Z0 | 154.6 | – | `Classical` | 21.1 |
| same | 8 | `default` | 18.1 | 0.117 (3 pairs) | `Wiedemann` | 1.4 |
| same | 8 | forced Wiedemann | 18.2 | 0.117 | `Wiedemann` | 1.4 |
| same | 8 | forced classical | 155.0 | 1.002 | `Classical` | 20.9 |
| same | 16 | Z0 | 146.1 | – | `Classical` | 37.6 |
| same | 16 | `default` | 18.9 | 0.132 (3 pairs) | `Wiedemann` | 1.4 |
| same | 16 | forced Wiedemann | 19.9 | 0.136 | `Wiedemann` | 1.4 |
| same | 16 | forced classical | 144.3 | 0.953 | `Classical` | 36.2 |
| `conv-katsura-14@wide64` (D = 8,192) | 8 | Z0 | stopped at the 64 GiB RSS limit after 48 s | – | – | over 64 |
| same | 8 | `default` | 121.3 (1 attempt) | – | `Wiedemann` | 5.2 |
| same | 8 | forced Wiedemann | 121.2 | – | `Wiedemann` | 5.2 |
| same | 8 | forced classical | stopped at the 64 GiB RSS limit after 45 s | – | – | over 64 |
| `feistel-mimc-r9@w59` (D = 19,683, sparse) | 1 | Z0 | 7.70 | – | `Wiedemann` | – |
| same | 1 | `default` | 8.17 | 1.067 (3 pairs) | `Wiedemann` | – |
| same | 8 | Z0 | 8.04 | – | `Wiedemann` | – |
| same | 8 | candidate, team 1 | 8.59 | 1.076 [0.998, 1.090] (9 pairs) | `Wiedemann` | – |
| same | 8 | candidate, team 8 | 8.57 | 1.082 [0.993, 1.107] (9 pairs) | `Wiedemann` | – |
| same | 1 and 8 | forced classical | not finished in 40 s | – | – | – |

One lex digest a row across every arm that completed: `0db8cc0c4398`, `ae892d2f132f`, `1938565a`.

**The rule does what it was built for.** On Katsura-13 the shipped rule sends the row to the classical walk (155 s); the new rule sends it to the Wiedemann route (18 s), which is the faster forced route. On Katsura-14 the default converts in 121 s at a 5.2 GiB peak; the Z0 binary and the forced classical walk are both stopped at the tier's 64 GiB.

**The sparse row's 1.08 is not the rule.** The route there is Wiedemann at Z0 and now. The sequence reads 3.69 s against 3.75 s; the certificate reads 2.89 s against 2.31 s, 1.26× on nine pairs, and the same with the team at 1 and at 8, since the operator's 36,083 cells are under the team gate. Of the merges since Z0 that touch the conversion, only #1838 (#1828) touches the certificate's product. It is #1864.

**#1835's preset assertion** was run both ways: `the_dense_operator_rule_changes_the_route_and_not_the_basis` fails against the old preset (`left: QuarterDense`, `right: OperationCount`) and passes on the candidate.

## 2. Verdict against the gate

| Gate | Result | Deciding figure |
|---|---|---|
| Default route within 1.10× of the faster forced route on every conversion row | met where read | Katsura-13 1.00 at 8 and 0.95 at 16; Katsura-14 1.00 at 8; sparse row 1.00 at 1 and 8, classical unfinished |
| No conversion slower than 1.02× of Z0 | **not met** | `feistel-mimc-r9@w59`: 1.076 at 8 workers on nine pairs, 1.067 at one on three |
| Conversion equality | met | one lex digest a row |

Deferred, not rejected: the clause that fails does so with and without the rule. When #1864 is fixed the sparse row is read again, and the rule with it on a team of 16.

## 3. Limits

- Not read: one worker on Katsura-13 and -14, 16 workers on Katsura-14 and the sparse row, and every 32-worker cell (CCDs 1–4 were held by package A's jobs). At one worker the team is capped at one and the rule's count changes; that cell matters and is open.
- Katsura-14 is one attempt an arm. Three pairs elsewhere, nine on the sparse row at 8 workers. Dev mode beside other sessions.
- The read is on a team of 8. The default is now 16, on which Katsura-13 converts in 0.70 of its time on 8 ([M42 S](m42-s-adoption.md)).

## 4. The re-read, with #1864 fixed and the team at 16

#1882 fixed #1864: a one-thread forward product no longer cuts the team's column blocks first, and the certificate on the sparse row went from 1.31 of Z0's time to 1.01 (27 pairs; that PR carries the read). Package S's default, `wiedemann_workers = 16`, is on `main`. The candidate is #1835's commit rebased onto both, read with the preset's own defaults: no `--wiedemann-workers` on any arm.

| Row | Workers | Arm | Conversion (s) | ÷ Z0, paired | Route | Peak RSS (GiB) |
|---|--:|---|--:|---|---|--:|
| `conv-katsura-13@wide64` | 1 | Z0 | 333.6 | – | `Classical` | 4.4 |
| same | 1 | `default` | 100.1 | 0.300 (1 pair) | `Wiedemann` | 1.4 |
| same | 1 | forced Wiedemann | 102.9 | 0.309 | `Wiedemann` | 1.4 |
| same | 1 | forced classical | 330.8 | 0.992 | `Classical` | 3.6 |
| same | 8 | Z0 | 160.3 | – | `Classical` | 20.9 |
| same | 8 | `default` | 18.3 | 0.114 [0.113, 0.116] (3 pairs) | `Wiedemann` | 1.4 |
| same | 8 | forced Wiedemann | 18.3 | 0.115 | `Wiedemann` | 1.4 |
| same | 8 | forced classical | 157.6 | 0.997 | `Classical` | 20.6 |
| same | 16 | Z0 | 138.5 | – | `Classical` | 36.8 |
| same | 16 | `default` | 13.2 | 0.095 [0.094, 0.097] (3 pairs) | `Wiedemann` | 1.4 |
| same | 16 | forced Wiedemann | 13.2 | 0.095 | `Wiedemann` | 1.4 |
| same | 16 | forced classical | 136.3 | 0.984 | `Classical` | 35.6 |
| `conv-katsura-14@wide64` | 8 | `default` | 122.9 (1 attempt) | – | `Wiedemann` | 5.2 |
| same | 8 | forced Wiedemann | 123.8 | – | `Wiedemann` | 5.2 |
| `feistel-mimc-r9@w59` | 1 | Z0 | 7.74 | – | `Wiedemann` | – |
| same | 1 | `main` | 7.68 | 1.003 [0.968, 1.044] (9 pairs) | `Wiedemann` | – |
| same | 1 | `default` | 7.64 | 0.999 [0.952, 1.028] (9 pairs) | `Wiedemann` | – |
| same | 8 | Z0 | 7.59 | – | `Wiedemann` | – |
| same | 8 | `main` | 7.65 | 1.009 [0.962, 1.019] (9 pairs) | `Wiedemann` | – |
| same | 8 | `default` | 7.69 | 1.004 [0.970, 1.021] (9 pairs) | `Wiedemann` | – |

Seconds are medians; a ratio is the median of the per-repetition pairs with the smallest and largest pair in brackets. One lex digest a row across every arm: `0db8cc0c4398`, `ae892d2f132f`, `1938565ad9b3`, the first read's.

| Gate | Result | Deciding figure |
|---|---|---|
| Default route within 1.10× of the faster forced route on every conversion row | met | Katsura-13: 0.97 at 1 worker, 1.00 at 8 and 16; Katsura-14: 0.99 at 8; the sparse row takes the Wiedemann route in every arm |
| No conversion slower than 1.02× of Z0 | met | the sparse row: 0.999 at 1 worker and 1.004 at 8, nine pairs each; Katsura-13 at 0.30, 0.11 and 0.10 |
| Conversion equality | met | one lex digest a row |

**The one-worker cell §3 left open is read.** With one border worker the count still sends Katsura-13 to the Wiedemann route, which converts in 100 s where the classical walk takes 331 s.

**Limits of the re-read.**

- Katsura-14's Z0 and forced-classical arms were not run again: both stopped at the tier's 64 GiB in the first read (§1), and nothing since changes the classical walk's memory.
- Not read: Katsura-14 at 1 and 16 workers, the sparse row at 16, and every 32-worker cell.
- Katsura-13 at one worker and Katsura-14 are one attempt an arm; three pairs on Katsura-13 at 8 and 16; nine on the sparse row. None of the Katsura cells is a speed claim: each is read against the gate's bound.
- Dev mode beside other sessions' builds and one other session's benchmark; absolute seconds are not quiet-box figures.
