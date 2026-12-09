# #1447 Cyclic ladder, laptop records

The [research note](../../docs/research/1447-cyclic-ladder-laptop.md) reports the fixture and control checks. The compressed [record](laptop.jsonl.gz) retains the binary identity, upstream fixture byte hashes, normalized Zeebra input hashes, and four Cyclic-8 replies. Fixture text stays in scratch.

Run from the Zeebra repository root, with a local gamba checkout containing commit `f18c2db3` and a private build directory:

```sh
CARGO_TARGET_DIR=/tmp/zeebra-1447-target RUSTC_WRAPPER= \
  cargo +1.99.1 build --locked --release --example sig_f4_study \
  --features research-sigf4-split,research-sigf4-usage
bash research/1447-cyclic-ladder/laptop.sh \
  /tmp/zeebra-1447-target/release/examples/sig_f4_study \
  /path/to/gamba /tmp/zeebra-1447-laptop
```

The script checks both fields against gamba and exercises both exact control arms at 1 and 16 workers. The verification uses digest-only replies from `sig_f4_study`. For the reserved admission runs, use the frozen GF(32003) campaign rows with `m34_matrix`. Generate the appropriate wall, memory and matrix flags with `tools/campaign_manifest.py flags --tier discovery --engine f4` or `--engine sig`, and use the selected tier when called for by #1447.
