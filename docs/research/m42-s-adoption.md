# M42 S: the pinned adoption read of the Wiedemann team and the dependence team (#1779)

**Verdict:** adopted: `wiedemann_workers = 16` in `FglmOptions::recommended()`. On the held-out row (D = 16,807) the scalar sequence takes 0.141 of its one-thread time on eight threads and 0.093 on sixteen, against the gate's 0.50, with the same lex basis; sixteen is 0.68–0.70 of eight on both rows read. `dependence_workers` is deferred: on Katsura-13 the forced classical walk converts in 0.37–0.52 of Z0's time with it, but its gate asks for every conversion row and only this one was read (#1845).
**Status:** read done, 2026-12-10. The count, the build and the development reads are in [`m42-s-dependence-stage.md`](m42-s-dependence-stage.md); this note is the read its §6 and §7 ask for, against the gate in [`MILESTONE-SOLVING-AT-SCALE.md`](../MILESTONE-SOLVING-AT-SCALE.md) §6.
**Measured at:** Zeebra `49757a2ae30d95b3b1a4c54a4f17f839178e9d16` (`main` at `b0ee9d31` with #1835's commit, which adds the routing rule and changes nothing the sequence or the walk runs), `--release`, and the frozen Z0 binary (`610eb940`, tag `measured/1804-z0`). Threadripper PRO 5995WX (64 cores, 502 GB), 2026-12-10, every cell a `tools/bench-job` attempt on whole CCDs with the SMT siblings idle. **Dev mode beside other sessions**: package A's jobs held CCDs 1–4, and these cells ran on CCDs 5–6 beside them. A ratio is paired inside one job on one lane; absolute seconds are not quiet-box figures.
Records: [`research/1779-s-adoption/`](../../research/1779-s-adoption/).
**Issue:** #1779. The default changes in the pull request that carries this note.

## 1. The scalar sequence on the held-out row

Row `pt-poseidon2-rf2-rp3-s1@goldilocks` (Poseidon2 R_F = 2, R_P = 3; D = 16,807; an operator of 27,059,270 cells; 33,613 products). No development read of S's or W's touched it. `m34_matrix --task point --stages --engine f4 --conversion wiedemann --workers 8` with the discovery tier's limits and a two-hour wall for the one-thread arm, so the two arms differ in `--wiedemann-workers` alone:

| Binary | `wiedemann_workers` | Sequence (s) | Certificate (s) | Conversion (s) | Lex digest |
|---|--:|--:|--:|--:|---|
| `49757a2a` | 1 | 1,545.4 | 542.3 | 2,090.8 | `8c27a44e224f` |
| `49757a2a` | 8 | 217.5 | 90.7 | 311.2 | `8c27a44e224f` |
| Z0 | 8 | 217.3 | 547.3 | 767.7 | `8c27a44e224f` |

- **Sequence at 8 ÷ one thread: 0.141.** The gate is 0.50 at the fastest count, on a held-out row with D ≥ 4,096 whose one-thread sequence is at least 60 s. It is met at 8, so it is met at the fastest count whatever that is.
- **One pair.** The one-thread arm is 40 minutes a repetition. This is a single read in the speed-claim rule's sense: it decides a gate it clears by 3.5×, and it is not a claim that the factor is 7.1.
- The products (33,613), the attempts (1) and the basis digest are the same at both counts. The point task returned `point: none` in both arms; the conversion ran in full, and the extraction after it is not what is read here.
- **The Z0 binary** on a team of 8 reads the same sequence, 217.3 s, with the same products and digest. Its certificate is on one thread (547.3 s): #1828, which put the certificate on the same team, merged after Z0. On `main` the switch therefore moves the whole conversion, 311.2 s against 2,090.8 s.
- The read keeps the basis's workers at 8 in both arms. The rules' note proposed one process a count with the team equal to the workers; fixing the workers isolates the team, and the basis stage reads 314.5 s and 315.7 s in the two arms.

**Eight against sixteen**, the same row at 16 workers, one pair:

| `wiedemann_workers` | Sequence (s) | Certificate (s) | Conversion (s) | Basis (s) | Lex digest |
|--:|--:|--:|--:|--:|---|
| 8 | 211.5 | 84.1 | 299.3 | 188.4 | `8c27a44e224f` |
| 16 | 144.1 | 76.2 | 223.2 | 173.4 | `8c27a44e224f` |

The second eight take the sequence to 0.68 of the first eight's time (0.093 of one thread) and the conversion to 0.75. A team of 8 reads 217.5 s at 8 workers and 211.5 s at 16, so that pair's noise is about 3%.

Katsura-13 at 16 workers, forced Wiedemann, three pairs: a team of 16 converts in 12.9 s against 18.3 s on 8, **0.700** (pairs 0.707, 0.700, 0.698); sequence 7.2 s against 10.5 s, certificate 4.7 s against 6.9 s; the Z0 binary 129.4 s in the same job; one lex digest.

## 2. Katsura-13, both teams

`conv-katsura-13@wide64` (D = 4,096, package A's conversion row and a development row for S and W), `--task lex --stages`, three repetitions, each arm paired with the Z0 binary in the same job. `default` is W's rule with `--wiedemann-workers 8`, the team these cells were read on before §1 chose 16.

| Workers | Arm | Conversion (s) | ÷ Z0 (3 pairs) | Operators (s) | Dependence (s) | Sequence (s) | Certificate (s) | Peak RSS (GiB) | Route |
|--:|---|--:|---|--:|--:|--:|--:|--:|---|
| 8 | Z0 | 154.6 | – | 48.1 | 106.1 | – | – | 21.1 | `Classical` |
| 8 | forced classical | 155.0 | 1.002 | 48.4 | 106.0 | – | – | 20.9 | `Classical` |
| 8 | forced classical, `dependence_workers` 8 | 79.7 | 0.515 | 48.4 | 30.7 | – | – | 20.6 | `Classical` |
| 8 | forced Wiedemann, team 8 | 18.2 | 0.117 | 0.3 | 17.4 | 10.4 | 6.7 | 1.4 | `Wiedemann` |
| 8 | `default` | 18.1 | 0.117 | 0.3 | 17.3 | 10.4 | 6.7 | 1.4 | `Wiedemann` |
| 16 | Z0 | 146.1 | – | 27.1 | 117.6 | – | – | 37.6 | `Classical` |
| 16 | forced classical | 144.3 | 0.953 | 27.1 | 112.9 | – | – | 36.2 | `Classical` |
| 16 | forced classical, `dependence_workers` 16 | 53.4 | 0.365 | 27.0 | 25.8 | – | – | 35.6 | `Classical` |
| 16 | forced classical, `dependence_workers` 8 | 58.0 | 0.422 | 26.7 | 30.7 | – | – | 35.5 | `Classical` |
| 16 | forced Wiedemann, team 8 | 19.9 | 0.136 | 0.3 | 19.2 | 11.3 | 7.6 | 1.4 | `Wiedemann` |
| 16 | `default` | 18.9 | 0.132 | 0.3 | 18.1 | 10.9 | 7.0 | 1.4 | `Wiedemann` |

Every arm returns the lex digest `0db8cc0c4398`, Z0's.

- **The dependence team** takes the walk's dependence stage from 106 s to 31 s at 8 and from 118 s to 26 s at 16, and the conversion to 0.515 and 0.365 of Z0's. The second eight add 16% (30.7 s to 25.8 s).
- **The Wiedemann route on a team of 8** converts the same row in 18–20 s. With #1835's rule the row never reaches the classical walk, so on this row the dependence team changes nothing a default caller runs.

## 3. Verdict against the gate

| Gate | Result | Deciding figure |
|---|---|---|
| Scalar sequence at its fastest count ≤ 0.50 of one thread, held-out row, D ≥ 4,096, one-thread sequence ≥ 60 s | met | 0.141 at 8 (217.5 s of 1,545.4 s) and 0.093 at 16 (144.1 s), D = 16,807, one pair each |
| Conversion equality | met | one lex digest per row across every arm and Z0 |
| `dependence_workers`: conversion on no row slower than 1.02× of Z0 | **not decided** | Katsura-13 only: 0.515 at 8, 0.365 at 16. Katsura-14 and the sparse rows were not read with it, nor one worker |

**`wiedemann_workers = 16`.** The gate is met at 8 and at 16. The rules' note said the read would propose 8 unless 16 was faster by more than the read's noise: 16 is 0.68 of 8 on the held-out row's sequence (one pair, noise about 3%) and 0.700 of 8 on Katsura-13's conversion (three pairs within 0.01), so it is 16. The development reads that found the second eight added nothing at D = 8,192 predate #1828, which put the certificate on the team. Every Katsura-13 cell of §2 and package W's read ran on 8; W's rule prices the sequence by the team, and its read is to be taken again on 16. The team is capped at the available parallelism, as the border batch's 16 workers already are. The two classical presets keep 1: they never take the route. A member needs 50,000 of the operator's cells, so a small operator stays on the calling thread at any setting, and the team is capped at the available parallelism.

**`dependence_workers` stays 1.** Its read is one row, where it wins; the gate is every conversion row. The remaining reads, the team that outlives a reduction and the walk's team term in W's rule are #1845.

## 4. Limits

- Dev mode beside other sessions; one pair on the held-out row and three on Katsura-13. Bounds against a gate, not speed claims.
- No 32-worker cell: package A's job held CCDs 1–4 from 13:26 UTC to past 17:00. The gate is met at 8 and does not need one; a team of 32 was not read.
- The held-out row is one family at one field. Katsura-13 is a development row and is here for the conversion's equality and its standing against Z0, not for the gate.
- The one-thread arm ran under a two-hour wall, outside the discovery tier, as the rules' note said it would have to.
