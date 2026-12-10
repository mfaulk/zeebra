# #1828: the Wiedemann certificate's products on the sequence's team

The finding is
[`docs/research/1828-certificate-team.md`](../../docs/research/1828-certificate-team.md).

**Measured at:** Zeebra `1c899ba7` (`before`), `019a9d88` (`after`; its library is
`90861116`'s, the commit after it adds only the ignored timing test; tag
`measured/1828-certificate-team-prerebase`, from before the rebase onto #1837) and `7bb27415` (`final`, after
the rebase onto #1837's `62303c0f`; built from its tree with one doc comment rewrapped). `examples/m34_matrix` was
built from each tree with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 cargo build --release --locked --features research-sigf4 --example m34_matrix`
(SHA-256 `9cc9f438…` before, `6a6f8d2e…` after, `69e2f06c…` final). Apple M-series laptop (10 performance and 4
efficiency cores, 48 GB), macOS arm64, 2026-12-10. **Development figures**: unpinned, no
reservation, other agents building and measuring on the machine (load average 7–27 before a
cell, recorded per cell). One attempt a cell. Not bench-host figures.

| File | What |
|---|---|
| `run.py` | runs cells `BUILD:ROW:WORKERS` one at a time: `m34_matrix --task lex --stages --conversion wiedemann` under the discovery tier's flags, `--workers` and `--wiedemann-workers` both `WORKERS` |
| `tables.py` | one line per cell |
| `records.jsonl.gz` | every cell, in the order run (the last five are the post-rebase check): the argument list, exit status, wall, load before it, peak RSS (`/usr/bin/time -l`) and the whole reply |
| `tables.md` | `tables.py records.jsonl.gz` |
| `count.csv` | four runs of `forward_team_timing` (an ignored test in `src/grobner/fglm/multiplication.rs`), release: two at `019a9d88`, two at `1af47d9d` with #1779's row-block split beside the others |

Inputs are the campaign rows' records (`tools/campaign_manifest.py`'s `build`):
`conv-katsura-13@wide64` and `conv-katsura-14@wide64` from `sig_f4_study --input-only`, built at
`1c899ba7`, and `poseidon2-rf2-rp2-s0@goldilocks` from `tools/permutation_corpus.py`.

## Reproduce

```bash
D=$SCRATCH/target-1828   # a private target directory, not in the worktree
python3 research/1828-certificate-team/run.py \
  --matrix before=$D/before/m34_matrix --matrix after=$D/release/examples/m34_matrix \
  --inputs $D/inputs --out $D/reads.jsonl \
  before:conv-katsura-13@wide64:8 after:conv-katsura-13@wide64:8
python3 research/1828-certificate-team/tables.py $D/reads.jsonl
cargo test --release --lib -- --ignored --nocapture forward_team_timing
```
