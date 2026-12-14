# GF(65521) delayed pivot experiment (#1951)

Use a disposable checkout of `f8afbf8ade14b4db4872bb6e2b07f9f9cd0b450d`
and point `study` at this directory in the checkout containing the study.
Run from the disposable root with a fresh external target directory.
The patch narrows the harness shape list and needs `research-sigf4`.
It is only for these one-worker experiments on a 64-bit host.

```sh
export CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
export RUSTC_WRAPPER=""
unset SLIM REPLAY
cargo build --release --locked --features research-sigf4 --example m33_qualify
bin="$CARGO_TARGET_DIR/release/examples"
python3 -B "$study/inputs.py" "$bin/m33_qualify" > catalog.json
git apply "$study/prototype.patch"
cargo test --locked --features research-sigf4 --lib linalg::lane::
cargo build --release --locked --features research-sigf4 --example m34_matrix
python3 -B "$study/collect.py" "$bin/m34_matrix" catalog.json > local.jsonl
python3 -B "$study/summary.py" local.jsonl
```

Run `python3 -B summary.py` here without arguments to check the retained
records. Each line is one process. Repetition zero enables in-memory
verification and stays out of solve times. Each replay array contains
column count, nonzero product count, wide and slim pivot payload bytes
(both include indices), common index bytes, then total nanoseconds for
12 wide and 12 slim reductions. The counts cover each target separately.
A pivot used by multiple targets contributes once per target.

`SLIM` changes the 31-bit selection in `LaneOptions` only below 65536.
`REPLAY` samples the original scalar lane. The collector clears both
variables before setting the one for that arm. The `scalar` and `verify`
arms request `--no-band`. The prototype cannot enter the wide band.
