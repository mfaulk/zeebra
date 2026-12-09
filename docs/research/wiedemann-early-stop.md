# Stopping the Wiedemann sequence early on a stable short recurrence (#1274)

**Verdict:** adopted — budgeted early stop enabled by default

**Status:** Implemented (step 3 of #1264). Default on; it changes no returned basis.
**Measured at:** `db54f3ce` (this change) against `44e869d7` (`main` before it, which has #1264),
with `examples/lex_pipeline.rs`, arms `adaptive` and `wiedemann`, `--budget lifted`. The first,
unbudgeted version is `55c82330`.
**Machine:** M4 Pro laptop (macOS, arm64), unpinned (no `taskset`), no RSS, one worker, n = 7 per
build and arm (n = 5 for the unbudgeted run), the two builds alternating within each repetition.
Both builds used release with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`.
**Records:** `research/1274-wiedemann-early-stop/` (`ab.jsonl.gz`, `ab-unbudgeted.jsonl.gz`, the
driver `ab.py`, and `summarize.py`, which prints the tables below).

## The mechanism

After #1264, a derogatory last operator costs one projection: `2D − 1` transpose products, then a
closure test `p_u(T)·1 = 0` in `m` forward products. On `cyclic-7` (D = 924, m = 203) the
sequence's linear complexity is settled after about `2m` terms, yet it ran to `2D`.

`reconstruct` now runs Berlekamp–Massey on the prefix at doubling checkpoints, 64, 128, 256 and so
on. When a prefix of `k` terms has a recurrence `p` of degree `L < D` with `2L + 16 ≤ k`, it runs
the same closure test on `p`. A closed recurrence ends the attempt with the #1264 verdict. Any
polynomial of degree below `D` that annihilates `1` proves `dim K[T]·1 < D`, whether or not it is
the projection's final recurrence, so the early stop adds no new way to reject a basis. A
recurrence that does not close is remembered, so the next checkpoint does not test it again, and
the sequence continues.

`FglmStatistics::wiedemann_prefix_recurrences` counts the prefix runs.

## The budget

The prefix runs cost every row, and the shape rows are the common case. Below the half-GCD
crossover (3,072 for 8-byte fields), a prefix run is classical, about `k²/4` operations. The
doubling runs up to `k` cost about `k²/3`. On the shape rows' last operators, about `1.2 D` cells,
one product costs about as much as one classical Berlekamp–Massey term, so unbudgeted checkpoints
cost as much as a large share of the sequence:

| row | arm | D | prefix runs | conversion ms base | unbudgeted | ratio |
|---|---|---:|---:|---:|---:|---:|
| `wd-4-6` | wiedemann | 1,296 | 6 | 13.9 | 17.1 | 1.23 |
| `wd-4-8` | wiedemann | 4,096 | 7 | 70.0 | 83.0 | 1.18 |
| `wdsq-4-6` | wiedemann | 2,592 | 7 | 47.3 | 60.1 | 1.27 |
| `wdcu-3-8` | wiedemann | 1,536 | 6 | 18.0 | 20.8 | 1.16 |

So checkpoints stop at the largest `k` with `k²/3 ≤ 2D · cells / 50`. That keeps the prefix
runs to a fiftieth of the sequence's product work by this classical count; half-GCD runs are
cheaper. The rule uses only `D` and the operator's cell count, so it is machine independent. On
`cyclic-7` (18,216 cells) it allows checkpoints up to 1,421 and the stop at 512 survives. On
`wd-4-6` (1,512 cells) it allows checkpoints up to 485.

## Before and after

Conversion medians are in ms, with `scalar` the Wiedemann stages (sequence, reconstruction and
certificate). *vs pre-#1264* is the new product count over `3 × (2D − 1)` on derogatory rows and
`2D − 1` on shape rows. Products are machine independent; times are this laptop's.

| row | arm | D | products base → new | vs pre-#1264 | prefix runs | scalar ms base | new | conversion ms base | new | ratio | digests equal |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `cyclic-6` | adaptive | 156 | 359 → 359 | 0.38 | 1 | 0.3 | 0.3 | 1.4 | 1.4 | 1.00 | yes |
| `cyclic-6` | wiedemann | 156 | 359 → 359 | 0.38 | 1 | 0.3 | 0.3 | 1.4 | 1.4 | 0.99 | yes |
| `cyclic-7` | adaptive | 924 | 2,050 → 714 | 0.13 | 4 | 42.6 | 12.3 | 89.9 | 59.5 | 0.66 | yes |
| `cyclic-7` | wiedemann | 924 | 2,050 → 714 | 0.13 | 4 | 42.7 | 12.4 | 90.0 | 59.4 | 0.66 | yes |
| `wdns-4-6` | adaptive | 2,592 | 6,479 → 6,479 | 0.42 | 4 | 21.1 | 21.2 | 482.3 | 482.9 | 1.00 | yes |
| `wdns-4-6` | wiedemann | 2,592 | 6,479 → 6,479 | 0.42 | 4 | 21.1 | 21.3 | 489.0 | 485.4 | 0.99 | yes |
| `wdnr-4-6` | adaptive | 2,592 | 6,479 → 6,479 | 0.42 | 4 | 21.1 | 21.5 | 488.9 | 485.2 | 0.99 | yes |
| `wdnr-4-6` | wiedemann | 2,592 | 6,479 → 6,479 | 0.42 | 4 | 21.3 | 21.6 | 493.1 | 494.5 | 1.00 | yes |
| `wd-4-6` | adaptive | 1,296 | 2,591 → 2,591 | 1.00 | 3 | 13.0 | 12.9 | 13.6 | 13.4 | 0.98 | yes |
| `wd-4-6` | wiedemann | 1,296 | 2,591 → 2,591 | 1.00 | 3 | 12.9 | 13.0 | 13.5 | 13.5 | 1.00 | yes |
| `wd-4-8` | adaptive | 4,096 | 8,191 → 8,191 | 1.00 | 5 | 70.6 | 71.3 | 71.7 | 72.4 | 1.01 | yes |
| `wd-4-8` | wiedemann | 4,096 | 8,191 → 8,191 | 1.00 | 5 | 70.4 | 71.3 | 71.5 | 72.4 | 1.01 | yes |
| `wdsq-4-6` | adaptive | 2,592 | 5,183 → 5,183 | 1.00 | 5 | 48.0 | 48.7 | 48.8 | 49.5 | 1.01 | yes |
| `wdsq-4-6` | wiedemann | 2,592 | 5,183 → 5,183 | 1.00 | 5 | 48.1 | 49.1 | 48.9 | 49.9 | 1.02 | yes |
| `wdcu-3-8` | adaptive | 1,536 | 3,071 → 3,071 | 1.00 | 4 | 18.0 | 18.4 | 18.4 | 18.8 | 1.02 | yes |
| `wdcu-3-8` | wiedemann | 1,536 | 3,071 → 3,071 | 1.00 | 4 | 18.1 | 18.3 | 18.6 | 18.8 | 1.01 | yes |
| `katsura-9` | adaptive | 256 | 0 → 0 | — | 0 | 0.0 | 0.0 | 19.8 | 19.6 | 0.99 | yes |
| `katsura-9` | wiedemann | 256 | 511 → 511 | 1.00 | 3 | 19.1 | 19.5 | 21.0 | 21.2 | 1.01 | yes |
| `katsura-10` | adaptive | 512 | 0 → 0 | — | 0 | 0.0 | 0.0 | 124.5 | 124.0 | 1.00 | yes |
| `katsura-10` | wiedemann | 512 | 1,023 → 1,023 | 1.00 | 4 | 139.5 | 139.9 | 147.1 | 147.3 | 1.00 | yes |

- **`cyclic-7`.** It stops at the 512-term checkpoint, plus `m` = 203 closure products: 714
  products, 0.35 of #1264's count and 0.13 of the pre-#1264 count (#1264 predicted about 0.12). The
  scalar stages fall from 42.6 to 12.3 ms, and the conversion takes 0.66 of its time.
- **`cyclic-6`.** With m = 48, a stop needs `2m + 16` = 112 terms, after the 64-term checkpoint.
  The budget allows checkpoints only up to 122, so 128 is skipped and it runs as before. At 1.4 ms
  there is nothing to win.
- **`wdns`/`wdnr-4-6`.** Here m = 1,296 = D/2, so the recurrence settles at about 2,600 terms. The
  budget stops checkpoints at 512, and these rows run as before. The unbudgeted version stopped them
  at 4,096 of 5,183 terms and saved nothing measurable, because the classical walk after the
  fallback is about 96% of the conversion.
- **Controls.** The shape rows' product counts are unchanged. Their conversion ratios are 0.98–1.02,
  against 1.16–1.27 unbudgeted. The largest, `wdsq-4-6` at 1.01–1.02 (0.7–1.0 ms), is about the
  budget's predicted 2% at most. Adaptive declines `katsura-9/10` (`DenseOperator`) before any
  attempt.
- **Digests.** Every row's `m33-basis-v1` digest is the same in both builds and every repetition.

## Not done

- **A cheaper prefix test.** The budget gives up the early stop where the recurrence settles past
  about `sqrt(D · cells / 8)` terms. A test that cost the shape rows less than a classical prefix
  run would let it reach `wdns`-like rows. Those rows are dominated by the classical walk anyway.
- **Bench-host times.** The figures above are laptop development figures. Product counts transfer
  between machines; times against grobx's lex route belong to the bench host (#1039).
