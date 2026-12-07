# #1731: small-rung smoke of the M41 cryptographic corpus

Reported in [`docs/research/crypto-corpus-families.md`](../../docs/research/crypto-corpus-families.md), §6.
No time or memory figure is recorded here.

- **What was run:** `smoke.py`, on every row of `research/1442-campaign/manifest.json` that has
  the role `smoke` and a `split` (the rows #1731 added): 19 rows. For each, `m34_matrix --task gb`
  at 4 workers and one comparand compute the reduced grevlex basis, and the two `reduced-basis-v1`
  digests are compared. A `T-PT1` row also solves for a point, which `tools/permutation_models.py`
  must accept and must reject with any one coordinate moved. A `T-GB-conv` row also converts to lex.
- **Result:** `smoke.jsonl`. 19 of 19 rows agree with the comparand; the three points are accepted
  and their mutations rejected.
- **Commit:** `de0f8dbecd9b0bc7e3086ab28dfd5366c1821891`. The `m34_matrix`, `sig_f4_study` and
  `m33_qualify` binaries were built from that tree before a `cargo fmt` pass and two doc-comment
  edits that are in the commit; no executable line differs.
- **Build:** `cargo build --release --features research-sigf4`, `RUSTC_WRAPPER=""`,
  `CARGO_INCREMENTAL=0`, rustc 1.99.1.
- **Machine:** the Linux bench host (Threadripper PRO 5995WX), shared and unreserved, which is
  why nothing is timed.
- **Comparands:** Singular 4.4.1 below 2^31; above, grobx 0.202.1 at
  `0ac297af76c594162e0de80578be9a84e0d3d795` through `tools/external/grobx-driver`, its certified
  route.
- **MinRank fixtures** are fetched from gamba at `f18c2db3a288f20f63f752b44e0171cf1cb86163`
  (GPL-3.0) into a scratch directory passed as `--gamba`. They are not committed.

```sh
python3 research/1731-crypto-corpus/smoke.py --bin "$CARGO_TARGET_DIR/release/examples" \
  --gamba DIR --grobx GROBX_DRIVER > smoke.jsonl     # exit 0: every row agrees; 1: one does not
```
