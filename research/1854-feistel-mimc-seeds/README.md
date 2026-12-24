# #1854: which seeded Feistel-MiMC rows have a base-field point

Reported in [`docs/research/crypto-corpus-families.md`](../../docs/research/crypto-corpus-families.md), §7.
Existence only: the times in the records are not a read and are published nowhere.

- **What was run:** `root_count.py` on the bounty row at 2 to 9 rounds, on seeds 1 to 8 at 6, 7
  and 8 rounds and on seeds 1 to 4 at 9 rounds; `survey.sh` (the Zeebra arm of
  `tools/external/point_pipeline.py`, 8 workers, 1,200 s wall, 16 GiB RSS) on 13 of those rows.
- **Commit:** the records name `a43cc7f8`, which is `main`'s engine. The generator and verifier
  were this directory's pull request on top of it, not yet committed when the rows ran; the
  engine is unchanged by it.
- **Build:** `cargo build --release --example m34_matrix` with `RUSTC_WRAPPER=""`.
- **Machine:** macOS laptop (Apple M4 Pro), unpinned and shared.

| File | What |
|---|---|
| `root_count.py` | the independent count: deg gcd(X^p − X, f) on the output polynomial, and the roots; `root_count.py NAME@w59...` |
| `counts.jsonl` | its output, one line per row (32) |
| `survey.sh` | the Zeebra run: `survey.sh EXAMPLES OUT.jsonl ROW...` |
| `records.jsonl.gz` | one `point-pipeline-v1` record per row (13) |

`root_count.py` shares the round constants with `tools/permutation_models.py` and builds the
output polynomial itself; it checks every root it reports with that module's permutation. It uses
no Gröbner basis and none of `tools/permutation_corpus.py`'s equations.
