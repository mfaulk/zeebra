# The Wiedemann certificate's products on the sequence's team (#1828)

**Verdict:** adopted: `wiedemann_workers = 16` is the default ([`m42-s-adoption.md`](m42-s-adoption.md)). When written: built behind `FglmOptions::wiedemann_workers`, the switch the sequence's team already uses, off (1) in every preset until M42's baseline is frozen. Each forward product of the certificate and of the closure test is split into the sequence's column blocks, every member scattering its columns into its own buffer and the calling thread summing them. The split replaces #1779's row blocks in `MultiplicationOperator::apply_on`, which the classical walk's dependence stage also calls (#1837): counted side by side at 8 members it is 1.2–1.3× faster on Katsura-shaped operators and 2× on Poseidon2's. On laptop development reads the certificate takes 3.4 s at 8 workers against 21.3–22.2 s on one thread at D = 4,096 (6.3×), and 27.9–57.8 s against 195.5 s at D = 8,192 (3.4–7.0×, the spread the machine's load), with every lex digest and counter unchanged.

**Status:** laptop stage done, 2026-12-10. The issue's done-when (the certificate at its fastest count at most half its one-thread time on a row with D ≥ 4,096) is met on Katsura-13 and Katsura-14 on development reads. The pinned bench-host read and Poseidon2 R_P = 3 (about 34 GiB for its basis) are not taken here.

**Measured at:** Zeebra `1c899ba7` (before) and `019a9d88` (after; tag `measured/1828-certificate-team-prerebase`, its library is `90861116`'s, both from before the rebase onto #1837), the three-way count at `1af47d9d` (the last commit carrying #1779's row split, on `62303c0f`), and the post-rebase check at `7bb27415`; development figures: Apple M-series laptop (10 performance and 4 efficiency cores, 48 GB), macOS arm64, `--release` with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` and `research-sigf4`, unpinned, with other agents building and measuring on the machine (load average 7–27 before a cell). One attempt a cell. Not bench-host figures.
Records: [`research/1828-certificate-team/`](../../research/1828-certificate-team/).

## 1. The question

Since #1802 the Wiedemann route's scalar sequence runs its `2D − 1` transpose products on a team. Its certificate, `shape_relations_vanish_controlled`, raises powers of the last operator, `D` forward products on the calling thread, and on the bench host it was 76–81% of a dense conversion once the sequence was on a team (#1233, `m42-w-dense-operator-rule.md` §6). `apply` scatters each column into the output, so the column-block split the transpose product uses does not apply directly. It needs either a row-major copy of the operator, whose transpose product is the forward product, or one output buffer per member, summed. While this was read, #1837 (#1779's dependence stage) landed a third: blocks of output rows, each member walking every column and keeping the entries that fall in its rows.

## 2. The count

`forward_team_timing` (an ignored test in `src/grobner/fglm/multiplication.rs`) times one product on random operators shaped like the conversion rows: Katsura-13 and -14's at 2⁶⁴ − 353 (29% of the columns dense, the rest unit vectors) and Poseidon2 R_P = 2's at Goldilocks (a quarter unit vectors, 316 entries in the others). Median of five; four runs, two at `019a9d88` and two at `1af47d9d` with the row split added, which agree within 0.03 ns a cell and, but for one Katsura-13 read at 8 (4.9×), within 0.2× of a speedup ([`count.csv`](../../research/1828-certificate-team/count.csv)). The second run of each pair is shown.

| Operator | D | Cells | Transpose (ns/cell) | Forward (ns/cell) | Operator (MB) | Row-major copy (MB) |
|---|--:|--:|--:|--:|--:|--:|
| Katsura-13-like | 4,096 | 4,795,246 | 1.29 | 1.06 | 38.4 | 76.8 |
| Katsura-14-like | 8,192 | 18,913,020 | 1.30 | 1.05 | 151.5 | 302.8 |
| Poseidon2-R_P=2-like | 2,401 | 533,369 | 1.30 | 1.10 | 8.6 | 8.6 |

Speedup of the forward product over the serial `apply`:

| Operator | Split | 2 | 4 | 8 | 10 | 14 |
|---|---|--:|--:|--:|--:|--:|
| Katsura-13-like | summed buffers | 1.96× | 3.79× | 6.89× | 5.25× | 6.26× |
| Katsura-13-like | row-major copy | 1.45× | 2.84× | 5.35× | 4.09× | 4.85× |
| Katsura-13-like | row blocks (#1779) | 1.85× | 3.32× | 5.35× | 4.11× | 4.25× |
| Katsura-14-like | summed buffers | 1.98× | 3.87× | 7.57× | 5.67× | 7.34× |
| Katsura-14-like | row-major copy | 1.48× | 2.91× | 5.64× | 6.81× | 5.28× |
| Katsura-14-like | row blocks (#1779) | 1.93× | 3.62× | 6.34× | 4.86× | 5.63× |
| Poseidon2-R_P=2-like | summed buffers | 1.82× | 3.02× | 3.86× | 3.87× | 3.17× |
| Poseidon2-R_P=2-like | row-major copy | 1.43× | 2.43× | 3.41× | 2.81× | 2.94× |
| Poseidon2-R_P=2-like | row blocks (#1779) | 1.20× | 1.73× | 1.98× | 1.67× | 1.38× |

- **Summed buffers are the cheaper split at every count, but for one read of the copy at 10 on Katsura-14 (6.81× against its other run's 4.42×), and cost no operator bytes.** The extra work is `blocks · D` additions a product, about 0.7% of Katsura-13's cells at 8 members, and `blocks · D` cells of buffers (256 KB at D = 4,096 and 8 members). The row-major copy doubles a dense operator's bytes, since a row of a 29%-dense operator is held sparse at 16 bytes an entry where the dense columns hold 8, and its gathered dot products are slower than the dense columns' sequential scatter.
- **Row blocks are the slower split of the two that cost no memory.** Every member visits every column: on Katsura's operator, mostly unit columns, that is `D` visits a member to find the few in its rows, and on Poseidon2's sparse columns a binary search per column a member, which caps it at 2×. Summed buffers were 1.03–1.5× faster on the Katsura shapes at every count and 1.5–2.3× on Poseidon2's. One forward product on a team was wanted rather than two, so `apply_on` keeps #1779's signature and callers and takes the summed split.
- **On this machine the forward product is not the slower one.** It runs at 1.05–1.10 ns a cell against the transpose product's 1.29–1.30; the conversion rows agree (Katsura-13 at one worker: 21.3 s for 4,096 products of 4.89 million cells is 1.06 ns, the sequence's 51.3 s for 8,191 is 1.28). The bench host's 2.0–2.2 ns against 1.6 (#1828's issue) is not reproduced on arm64 and is left to the bench-host read.
- Beyond 8 members the laptop's efficiency cores join and the gain falls back, as it did for the transpose product (#1779).

## 3. What changed

`MultiplicationOperator::apply` is now `scatter_range` over all the columns. `apply_on(v, workers)`, #1779's entry point, cuts the columns into `transpose_blocks(workers)` (by stored cells, as the sequence's products are), runs `scatter_range` for each block on one member of `util::team::run` into a zeroed buffer of `D`, and sums the buffers in block order on the calling thread; one block, or a field that cannot prove `Send + Sync`, is `apply`. #1779's `apply_rows` and its row-block job are gone. `shape_relations_vanish_controlled` and `annihilates_one` take the sequence's team size, `product_workers(wiedemann_workers, cells)`, so the gate of 50,000 cells a member applies unchanged; the shape-form path outside Wiedemann passes 1.

Field addition is exact, so every product is the serial one. `the_certificate_on_a_team_is_the_serial_certificate` was written first and failed (no member spawned for the certificate); it checks the lex basis and every statistic at 1, 2, 4 and 8 workers on a shape row and on a row not in shape position (`y² = 1`, which takes the closure test and falls back to the classical walk), and a tampered relation failing the certificate at every count. `forward_on_a_team_in_every_field` checks the summed product in every field, and #1779's `test_apply_on_a_team_is_the_serial_product` and dependence-stage tests pass with its census counting column blocks.

## 4. End to end

`m34_matrix --task lex --stages --conversion wiedemann` under the discovery tier's flags, `--workers` and `--wiedemann-workers` both the cell's count. Seconds; certificate share is of the conversion. Every cell, in the order run, is in [`tables.md`](../../research/1828-certificate-team/tables.md). The after reads were taken at `019a9d88`, before the rebase onto #1837; its kernel is the final one (the rebase moved the block cut into `apply_on`, same blocks), and the post-rebase check is below the table.

| Row | D | Build | Workers | Conversion | Sequence | Certificate | Share | Lex basis SHA-256 |
|---|--:|---|--:|--:|--:|--:|--:|---|
| Katsura-13, 2⁶⁴ − 353 | 4,096 | before | 8 | 53.9 | 32.0 | 21.4 | 40% | `0db8cc0c4398…` |
| | | before | 8 | 30.2 | 7.5 | 22.2 | 73% | `0db8cc0c4398…` |
| | | after | 1 | 73.1 | 51.3 | 21.3 | 29% | `0db8cc0c4398…` |
| | | after | 2 | 38.1 | 26.5 | 11.1 | 29% | `0db8cc0c4398…` |
| | | after | 4 | 20.0 | 13.7 | 5.9 | 29% | `0db8cc0c4398…` |
| | | after | 8 | 11.3 | 7.5 | **3.4** | 30% | `0db8cc0c4398…` |
| | | after | 10 | 14.7 | 9.6 | 4.6 | 31% | `0db8cc0c4398…` |
| Katsura-14, 2⁶⁴ − 353 | 8,192 | before | 8 | 293.7 | 95.2 | 195.5 | 67% | `ae892d2f132f…` |
| | | after | 8 | 203.3 | 149.6 | **51.7** | 25% | `ae892d2f132f…` |
| | | after | 10 | 133.9 | 74.3 | 57.8 | 43% | `ae892d2f132f…` |
| Poseidon2 R_P = 2, Goldilocks | 2,401 | before | 1 | 5.1 | 3.9 | 1.1 | 22% | `c0479e569253…` |
| | | before | 8 | 2.0–5.9 | 0.8–4.3 | 1.1–1.5 | 25–54% | `c0479e569253…` |
| | | after | 1 | 5.2–7.8 | 4.0–5.9 | 1.1–1.8 | 21–23% | `c0479e569253…` |
| | | after | 4 | 1.7 | 1.2 | 0.4 | 24% | `c0479e569253…` |
| | | after | 8 | 1.3–5.5 | 0.8–3.8 | 0.4–1.6 | 27–29% | `c0479e569253…` |
| | | after | 10 | 1.5 | 1.0 | 0.4 | 28% | `c0479e569253…` |

- **Katsura-13**: the certificate goes from 21.3–22.2 s on one thread to 3.4 s on 8 members, 6.3–6.5×, and the conversion at 8 from 30.2 s (the cleaner before read) to 11.3 s. The certificate's share falls from 73% to 30%.
- **Katsura-14**: 195.5 s to 51.7 s at 8 (3.8×) and 57.8 s at 10, read under load 14–20, and 27.9 s at 8 (7.0×) after the rebase at load 9. The conversion goes from 293.7 s to 96.2–203.3 s.
- **The laptop stalls a team now and then.** The first Katsura-13 before read's sequence took 32.0 s on 8 members against 7.5 s in the second, and one Poseidon2 after read at 8 took 3.8 s for its sequence and 1.6 s for its certificate against 0.8 and 0.4 in the others. Both arms show it, in both stages, so it is the machine's; the table keeps every cell.
- **Poseidon2 R_P = 2**: the certificate goes from 1.1–1.5 s to 0.4 s at 4–10 members. Its operator is 619,458 cells, so `product_workers` gives it at most 12 members.

**After the rebase onto #1837** (`7bb27415`, `apply_on` now the one forward product on a team), read at load 8–9:

| Row | Build | Workers | Conversion | Sequence | Certificate | Share | Lex basis SHA-256 |
|---|---|--:|--:|--:|--:|--:|---|
| Katsura-13 | final | 8 | 11.5 | 7.5 | 3.5 | 30% | `0db8cc0c4398…` |
| Katsura-13 | before | 8 | 30.3 | 8.0 | 21.7 | 72% | `0db8cc0c4398…` |
| Katsura-13 | final | 8 | 13.0 | 8.5 | 4.0 | 31% | `0db8cc0c4398…` |
| Poseidon2 R_P = 2 | final | 8 | 1.5 | 1.0 | 0.4 | 25% | `c0479e569253…` |
| Katsura-14 | final | 8 | 96.2 | 66.5 | **27.9** | 29% | `ae892d2f132f…` |

They match the pre-rebase build's, and Katsura-14's certificate, read here at a quieter load, is 7.0× its one-thread time, the count's figure for its shape.

- The lex digest, the route and `wiedemann_products` are the same in every cell of a row, and peak RSS moves by under 0.1 GiB (1.53–1.60 GiB on Katsura-13, 5.65–5.72 on Katsura-14).

## 5. What it changes elsewhere

`DenseOperatorRule::OperationCount` (#1233) still charges the certificate's `D` products at one thread. With the certificate on the team that overstates the Wiedemann route's cost, so the rule can decline the route where it is now the faster one; it declines it no more often than before this change. Whether to count the certificate on the team is for the pinned read, where the rule is calibrated.

## 6. What is left

- The pinned bench-host read: Katsura-13 and -14 at 8 and 16 workers on reserved CCDs, with the certificate's rate on x86 against the bench host's 2.0–2.2 ns a cell.
- The dependence stage's reads (`m42-s-dependence-stage.md`) were taken with the row split; its products now take the summed one, which the count puts at 1.03–2.3× faster, and its pinned read should be taken on this code.
- Poseidon2 R_P = 3 at Goldilocks (D = 16,807), whose basis needs about 34 GiB; not run on the laptop.
- The adoption, with the sequence's team, at M42's baseline (plan §6).
