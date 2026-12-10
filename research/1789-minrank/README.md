# #1789: small-rung smoke of the planted MinRank modellings

Reported in [`docs/research/minrank-modellings.md`](../../docs/research/minrank-modellings.md).
No time or memory figure is recorded here.

- **What was run:** `smoke.py` on its default rows: five pencils (`m4-n4-k3-r2`, `m5-n5-k4-r2`,
  `m5-n5-k4-r3`, `m6-n6-k4-r3`, `m4-n4-k4-r2`, seed 1) at GF(31), GF(32003) and 2^31 − 1, each in
  the Kipnis–Shamir, minors and support-minors modellings: 45 rows. For each, `m34_matrix --task
  gb` at 4 workers, msolve `-g 2` and Singular `std` compute the reduced grevlex basis, and the
  `reduced-basis-v1` digests are compared; Singular's quotient dimension is compared with the
  generic prediction; `m34_matrix --task point` solves for a point, whose x coordinates
  `tools/minrank_pencil.py` must accept and must reject with any one coordinate moved.
- **Result:** `smoke.jsonl`. 42 rows agree on all three digests, have the predicted quotient
  dimension, and give a verified point whose mutations are rejected. 3 rows,
  `sm-m6-n6-k4-r3` at each field (23 variables), are refused by the `m34_matrix` build, which
  has no instantiation for 23 variables at those fields; msolve and Singular complete them with
  quotient dimension 1.
- **Commit:** `182a9fcc0d85f667529301c10718d20067f21d12` (the header line). The `m34_matrix`
  binary was built from `11e92e55`; no Rust file differs between the two.
- **Build:** `cargo build --release --features research-sigf4 --example m34_matrix`,
  `RUSTC_WRAPPER=""`, `CARGO_PROFILE_RELEASE_LTO=thin`, `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`.
- **Machine:** macOS arm64 laptop, shared with other builds, which is why nothing is timed.
- **Comparands:** msolve 0.11.0 (Homebrew) and Singular 4.4.1 (build 44105).

```sh
python3 research/1789-minrank/smoke.py --bin "$CARGO_TARGET_DIR/release/examples" > smoke.jsonl
# exit 0: no row disagrees; 1: one does
```
