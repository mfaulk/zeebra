# The Wiedemann scalar sequence's product on a team (#1779)

**Verdict:** adopted: `wiedemann_workers = 16` is the default ([`m42-s-adoption.md`](m42-s-adoption.md)). When written: built behind a switch, off by default; adoption waits for M42's frozen baseline (plan §6, S's adoption). Each transpose product of the scalar sequence is split into contiguous column blocks of about equal work, one per team member, at 50,000 operator cells a member; the sequence, the lex basis and every counter are the serial path's.

**Status:** laptop stage done, 2026-12-09. Poseidon2 R_F = 2, R_P = 2 at Goldilocks: the sequence goes from 3.8 s on one worker to 0.84–1.2 s on 4–14, lex digest and product count unchanged. The R_P = 3 read on the bench host (the issue's done-when) is not taken here.

**Measured at:** Zeebra `14089a4b` (built from its working tree before a lint attribute and doc comments were added; the code measured is the same), development figures: Apple M-series laptop (10 performance and 4 efficiency cores, 48 GB), macOS arm64, `--release` with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, unpinned, with other agents compiling on the machine (load average 10–27 on 14 cores). Not bench-host figures.

## What changed

`MultiplicationOperator::apply_transpose` computes each output entry as one column's dot product with the input, so its entries are independent. `transpose_blocks(workers)` cuts the columns once per sequence into at most `workers` contiguous ranges of about equal cost (a column costs its stored cells, and at least one), and `apply_transpose_on` runs each range on one member of `util::team::run`, the calling thread included, and concatenates. Every entry is the arithmetic of the serial path, so the result is bit-identical at every count. `FglmOptions::wiedemann_workers` (1, off, in every preset until M42's adoption read) asks for the team; `product_workers` caps it at the available parallelism and at one member per `CELLS_PER_WORKER` = 50,000 operator cells.

## The gate

`transpose_team_timing` (an ignored test in `src/grobner/fglm/multiplication.rs`) times the product on random Goldilocks operators shaped like the Poseidon2 rows, a quarter of the columns unit vectors. Median of five, the cleaner of three runs:

| D | Cells | 1 worker (ms) | 2 | 4 | 8 | 14 |
|--:|--:|--:|--:|--:|--:|--:|
| 2,401 | 107,348 | 0.146 | 1.52× | 2.04× | 1.60× | 0.91× |
| 2,401 | 533,537 | 0.70 | 1.82× | 3.13× | 3.86× | 3.48× |
| 4,096 | 1,414,273 | 1.86 | 1.93× | 3.58× | 4.91× | 5.41× |
| 8,192 | 2,912,793 | 3.93 | 1.96× | 3.75× | 5.29× | 6.17× |
| 8,192 | 5,661,551 | 7.57 | 1.97× | 3.82× | 7.11× | 6.48× |
| 16,807 | 23,054,973 | 31.8 | 1.93× | 3.38× | 4.27× | 4.07× |

A member is a thread spawned per product, tens of microseconds. More members than one per 25,000–50,000 cells gave the gain back (107 thousand cells peak at 4, 534 thousand at 8), so a member needs 50,000 cells and an operator under 100,000 stays on one thread. The other two runs, taken under heavier load, are noisier (the 23-million-cell row read 7.6× and 3.4× at 8) but put the gain in the same place. The largest row is about the size of the R_P = 3 operator (24.4 million entries); on the bench host it is 44 ms a product on one thread.

## End to end

`m34_matrix --task point --stages --engine adaptive` on `pt-poseidon2-rf2-rp2-s0@goldilocks` (D = 2,401, 566,436 operator entries), with `wiedemann_workers` equal to `--workers` (at the measured commit `--workers` set both; the merged harness takes `--wiedemann-workers N`):

| Workers | Sequence (s) | Conversion (s) | Products | Lex basis SHA-256 | Point |
|--:|--:|--:|--:|---|---|
| 1 | 3.81 | 4.97 | 4,801 | `c0479e569253…` | found |
| 4 | 1.20 | 2.36 | 4,801 | `c0479e569253…` | found |
| 8 | 0.84 | 2.00 | 4,801 | `c0479e569253…` | found |
| 14 | 1.15 | 2.33 | 4,801 | `c0479e569253…` | found |

The certificate (about 1.07 s) is now the larger part of this row's conversion; it applies the operator forward and was not changed.

## What is left

- The bench-host read: Poseidon2 R_P = 3 at Goldilocks at 16 workers inside the discovery tier, which needs about 34 GiB and was not run on the laptop.
- The dependence stage (#1779 item 2) was not counted. `IncrementalSpan::reduce_in_place` applies each accepted row to one `D`-cell register in turn, about 8,000 cells a row at D = 4,096, so a team per row would pay a spawn for microseconds of work; it would need a persistent team or a blocked elimination, not this change's per-product team.
