# #2479: the first corpus of homogeneous m = n quadratic systems

**Measured at:** `78cb040e` (the generator's commit; `sig_f4_study` release binary SHA-256
`c241a0739fa1fe84c65385614ca3b73164c500f7b4e89ed4b94c9709acab189d`), 2026-12-26, on a macOS 15.7.3
arm64 laptop (Apple M4 Pro, 14 cores, 48 GB), rustc 1.95.0, `--release --features research-sigf4`.
msolve 0.12.0 (Homebrew). Nothing is pinned or reserved: every wall time and RSS in the records is
a **development figure**, kept to say what a cell costs and not to be quoted. The digests, the
regularity check and the agreement with msolve are the result.

No note under `docs/research/` reports this directory: it is the corpus record for
[#2479](https://github.com/mfaulk/zeebra/issues/2479), and the counts taken on it are #2425's
(`research/2425-f4-matrix-growth/`).

## What a cell is

`mq-homogeneous-<n>-s<seed>` at a field: `n` quadratic forms in `n` variables with every one of
the `n (n + 1) / 2` degree-2 monomials present and uniform nonzero coefficients
(`grobner::benchmark_systems::homogeneous_mq`, seeded `StdRng`). The row is rendered in the
external contract's canonical form, family `mq-homogeneous`, grevlex, with the transformation
line `seeded homogeneous generation (#2479): seed <seed>, m = n = <n>, every monomial of degree
2`, which the digest covers.

```bash
cargo run --release --features research-sigf4 --example sig_f4_study -- \
    --generate --field gf31 --name mq-homogeneous-8-s3 --engine f4 --input-only   # digest and text
```

The first corpus is n = 6..12 at `gf31` (31), `m31` (2^31 - 1) and `goldilocks`
(2^64 - 2^32 + 1), seeds 0..19: 420 instances with 420 distinct digests.

## What was run

```bash
python3 research/2479-homogeneous-mq/cells.py run \
    --study $CARGO_TARGET_DIR/release/examples/sig_f4_study \
    --msolve ~/.local/opt/zeebra-ext/bin/msolve \
    --output research/2479-homogeneous-mq/cells.jsonl          # 4 workers a process, 3 at once
python3 research/2479-homogeneous-mq/cells.py summarize research/2479-homogeneous-mq/cells.jsonl
```

Per cell, each under 600 s and 16 GB: the input (`--input-only`); Zeebra's reduced grevlex basis
through the dispatching entry point (`--engine entry`; seed 0 of each of the 21 shapes took the
signature route), its `m33-basis-v1` digest, whether its Hilbert series is `(1 + z)^n`
(`regular_sequence`) and the quotient dimension; and msolve's reduced grevlex basis (`-g 2`),
digested by `tools/external/basis_digest.py`. `cells.jsonl` holds one `homogeneous-mq-cell-v1`
record a cell, sorted by n, field and seed (SHA-256
`858a26edf3d3c87926134cb088f6970ea41b7d60431dfe1cce0633adea1adda2`).

## Result

| n | field | seeds | Zeebra complete | quotient 2^n | not generic (seeds) | msolve complete | bases agree | disagree |
|---|---|---|---|---|---|---|---|---|
| 6 | gf31 | 20 | 20 | 19 | 1 (9) | 20 | 20 | 0 |
| 6 | m31 | 20 | 20 | 20 | 0 (none) | 20 | 20 | 0 |
| 6 | goldilocks | 20 | 20 | 20 | 0 (none) | no comparand | 0 | 0 |
| 7 | gf31 | 20 | 20 | 18 | 2 (12, 15) | 20 | 20 | 0 |
| 7 | m31 | 20 | 20 | 20 | 0 (none) | 20 | 20 | 0 |
| 7 | goldilocks | 20 | 20 | 20 | 0 (none) | no comparand | 0 | 0 |
| 8 | gf31 | 20 | 20 | 18 | 2 (1, 3) | 20 | 20 | 0 |
| 8 | m31 | 20 | 20 | 20 | 0 (none) | 20 | 20 | 0 |
| 8 | goldilocks | 20 | 20 | 20 | 0 (none) | no comparand | 0 | 0 |
| 9 | gf31 | 20 | 20 | 19 | 1 (9) | 20 | 20 | 0 |
| 9 | m31 | 20 | 20 | 20 | 0 (none) | 20 | 20 | 0 |
| 9 | goldilocks | 20 | 20 | 20 | 0 (none) | no comparand | 0 | 0 |
| 10 | gf31 | 20 | 20 | 19 | 1 (3) | 20 | 20 | 0 |
| 10 | m31 | 20 | 20 | 20 | 0 (none) | 20 | 20 | 0 |
| 10 | goldilocks | 20 | 20 | 20 | 0 (none) | no comparand | 0 | 0 |
| 11 | gf31 | 20 | 20 | 20 | 0 (none) | 20 | 20 | 0 |
| 11 | m31 | 20 | 20 | 20 | 0 (none) | 20 | 20 | 0 |
| 11 | goldilocks | 20 | 20 | 20 | 0 (none) | no comparand | 0 | 0 |
| 12 | gf31 | 20 | 20 | 20 | 0 (none) | 20 | 20 | 0 |
| 12 | m31 | 20 | 20 | 20 | 0 (none) | 20 | 20 | 0 |
| 12 | goldilocks | 20 | 20 | 20 | 0 (none) | no comparand | 0 | 0 |

- **Every cell completed** in both engines, the slowest process in 0.6 s.
- **Generic quotient dimension.** 413 of 420 seeds are regular sequences with quotient dimension
  2^n. The seven that are not are all at 31, where a seed fails with probability about 1/31:
  `gf31` n = 6 seed 9, n = 7 seeds 12 and 15, n = 8 seeds 1 and 3, n = 9 seed 9, n = 10 seed 3.
  Each has a positive-dimensional ideal (`quotient_dimension` is null). They stay in the corpus,
  marked by `regular_sequence: false`.
- **Comparand.** msolve agrees with Zeebra's basis digest on all 280 cells at 31 and 2^31 - 1,
  the seven non-generic seeds included. msolve and Singular take characteristics below 2^31, so
  the 140 Goldilocks cells have **no external comparand**; #2425 runs Zeebra's two engines
  against each other there.
- **Not asked, seen.** A regular seed does not always have the same initial ideal. The reduced
  basis has 39, 67, 128, 223, 426, 767 and 1463 elements for n = 6..12 on every regular seed at
  2^31 - 1 and Goldilocks; at 31 five regular seeds differ by one element (n = 6, 7 and 12 one
  fewer, n = 11 two seeds with one more). #2425 reads the initial ideals.
