# #1993 signature trace cost bounds

[Study and verdict](../../docs/research/signature-trace-budget.md). One instrumented
serial signature call per fixture, `571014c9a184b47622c33f4c8ce9fc601183e44c` plus
this overlay. Apple M4 Pro laptop (macOS aarch64, shared, unpinned), rustc 1.95.0,
release, research-sigf4, LTO disabled. Development attribution only.

At the recorded revision with this folder present, from the repository root, run

```sh
study="$PWD/research/1993-signature-trace"
work=$(mktemp -d)
python3 "$study/prepare.py" "$work/source"
(cd "$work/source" && CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false \
  CARGO_TARGET_DIR="$work/target" cargo build --release --locked --features research-sigf4 --example trace1993)
"$work/target/release/examples/trace1993" > "$work/new.jsonl"
python3 "$study/table.py" "$work/new.jsonl"
```

The preparer copies the library and examples into a fresh directory and inserts counters
only in that copy. It uses the checkout's MQ-12 generator from m33_qualify. The example
asserts the serial path, direct column interreduction, element, target and product balances
and successful checks whenever an answer is returned. The five-second exact certification
budget can expire. The randomized check uses a fixed seed for cost attribution only.

`python3 research/1993-signature-trace/table.py` reads the archived records. Clocks in
records.jsonl are nanoseconds. Table output uses seconds for the call and checks, percent
for the seven stage columns and MiB for the five payload columns, in the note's order.
