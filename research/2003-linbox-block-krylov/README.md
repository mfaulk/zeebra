# #2003: LinBox's block Krylov pieces on Zeebra's FGLM operators, the laptop stage's records

**Measured at:** Zeebra `8f3466667953628dd40bb756962a10621bebc650` (tag
`measured/2003-linbox-block-krylov`), 2026-12-24, Apple M4 Pro (10 performance and 4 efficiency
cores, 48 GB), macOS 15.7.3 arm64. Zeebra: rustc 1.95.0, `--release` (thin LTO, 16 codegen
units); `m34_matrix` with `--features research-sigf4`, as #1963 builds it. LinBox 1.7.1, Givaro
4.2.2 and FFLAS-FFPACK 2.5.0 from conda-forge (osx-arm64, not OpenMP-enabled), through
`tools/external/linbox-driver` built by its Makefile with Apple clang 17.0.0 and
`-std=c++17 -O3 -DNDEBUG`.
**Development figures, unpinned, laptop:** direct invocation on a shared machine while two other
sessions were timing; `tables.md` gives the one-minute load before the cells.

The finding is
[`docs/research/2003-linbox-block-krylov.md`](../../docs/research/2003-linbox-block-krylov.md);
the driver, its pin and the three file formats are in
[`tools/external/linbox-driver/README.md`](../../tools/external/linbox-driver/README.md).

| File | What it is |
|---|---|
| `records.jsonl.gz` | One line a step of `run.py`: the header (commit, versions, flags), each export with its digests, each field's products, the sequence-length cells, the smoke test's output, the planted cross-checks and generator timings, and every timed attempt with its argv, load, wall, peak RSS and the engine's whole reply. |
| `run.py` | The plan and its runner. `--self-test`. The records were written by the measured commit's copy; `--bench` and `--top-repetitions`, the bench host's plan, were added after and change no laptop step. |
| `tables.py` | The tables and the D = 16,807 estimate, with the figures it quotes from other notes and their sources. `--self-test`. |
| `tables.md` | Written by `tables.py tables records.jsonl.gz`. CI diffs it; neither CI line needs LinBox. |

## The exports

| Row | D | Operator SHA-256 | Reference SHA-256 |
|---|--:|---|---|
| `pt-poseidon2-rf2-rp3-s0@koalabear` | 2,187 | `d942199388aced4f62d36de59ef625747998eba0069b0d45a8e5029088b21b32` | `d60ff012cb18230c1c1be750ae6306cbec67cc95fdf5c8a0719c13c7a58eb48e` |
| `pt-feistel-mimc-r7@w59` | 2,187 | `ccf6ac1477a298b14f87af58dae438dc1a88964c6896c924bd7c70f326665715` | `05fa895e10e26fd032ec6dc926293aea0de1ac23fdc2410c146d1f5a9e730b7f` |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | 2,401 | `70ff3cf3531f2214164932b3defabed971e191612646d57549491fba3136ecac` | `47f0a443b89c2bf62b67cf588da2537c2daa94a7b75c436dfe5452d2e429c1e6` |

The operators are 0.8 to 19 MB of text and are not committed: they are rebuilt from #1963's
frozen bases, whose digests `research/1963-conversion-ladder/bases.json` pins, and `run.py`
refuses a row whose frozen record is not the pinned one or whose export differs between one
worker and eight.

## What ran

Three rows whose conversion takes the shape-position scalar route, each from its frozen grevlex
basis: the operator of multiplication by the last variable, exported with two blocks of eight
projection vectors, and Zeebra's own evaluation of the products, the scalar sequence, the block
sequences at widths 1, 2, 4 and 8 and the minimal polynomial.

- **Zeebra**: `m34_matrix --task lex --frozen-basis --stages --conversion wiedemann` under #1963's
  forced limits, at 1 and at 8 workers. A whole conversion to the lex basis, certified.
- **LinBox, scalar**: one process that loads the export, fills a CSR matrix, generates
  `uᵗ Tᵏ v` for `2D + 2` terms, runs `MasseyDomain`, and then does the same for 8 (2 at
  Goldilocks) independent projections. One thread.
- **LinBox, block**: one process a width: the block sequence, then
  `BlockMasseyDomain::left_minpoly_rec` on `2⌈D/w⌉ + 1` and on LinBox's own
  `2⌊D/w⌋ + 10` terms, then `BlockCoppersmithDomain::right_minpoly` reading as many terms as it
  asks for. One thread.

KoalaBear runs in `Givaro::Modular<int64_t>` and the two 64-bit rows in
`Givaro::Modular<Givaro::Integer>`, the faster of the two fields LinBox is exact in above 2³²
(`tables.md` §2). Three repetitions, each a fresh process, the order of a row's seven arms rotated
by one each repetition. Every child is followed by its pid and bounded at 3,600 s and 16 GiB; no
attempt reached either bound.

## Reproducing

```sh
export CARGO_TARGET_DIR=<a scratch directory outside the worktree> RUSTC_WRAPPER=""
BIN=$CARGO_TARGET_DIR/release/examples
cargo test --release --example fglm_operator_export --example matrix_generator
cargo build --release --features research-sigf4 --example m34_matrix --example lex_pipeline --example sig_f4_study
cargo build --release --example fglm_operator_export --example matrix_generator
make -C tools/external/linbox-driver PREFIX=$HOME/.local/opt/linbox OUT=$SCRATCH/bin smoke

python3 research/1963-conversion-ladder/manifest.py freeze --job laptop \
    --row pt-poseidon2-rf2-rp3-s0@koalabear --row pt-feistel-mimc-r7@w59 \
    --row pt-poseidon2-rf2-rp2-s0@goldilocks \
    --matrix $BIN/m34_matrix --bin $BIN --out $SCRATCH/frozen --commit "$(git rev-parse HEAD)" \
    --workers 8,1 --wall-s 900                                   # about a minute
python3 research/2003-linbox-block-krylov/run.py --bin $BIN --driver $SCRATCH/bin/linbox-driver \
    --frozen $SCRATCH/frozen --out $SCRATCH/run --commit "$(git rev-parse HEAD)"
gzip -n -c $SCRATCH/run/records.jsonl > research/2003-linbox-block-krylov/records.jsonl.gz
python3 research/2003-linbox-block-krylov/tables.py tables \
    research/2003-linbox-block-krylov/records.jsonl.gz > research/2003-linbox-block-krylov/tables.md
```

`run.py` exits 0 when every step ran and every check in it held, 1 when a check failed, and 2
when a step could not be run. A stopped run resumes: a step already in `records.jsonl` is skipped.
