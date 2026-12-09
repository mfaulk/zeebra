# #1446 Noonburg ladder, laptop preparation

See the [research note](../../docs/research/1446-noon-ladder-laptop.md) and [raw records](laptop.jsonl.gz). The first record identifies the source revision, platform, and binary SHA-256.

Build the existing #1416 split and usage instrumentation. The script regenerates the four wide64 inputs, checks the frozen catalog digests, and solves Noon-9 and Noon-10 with one worker. It admits a dry run only if the canonical basis digest matches the historical #1416 result.

```sh
CARGO_TARGET_DIR=/tmp/zeebra-1446-target RUSTC_WRAPPER= \
  cargo +1.99.1 build --locked --release --example sig_f4_study \
  --features research-sigf4-split,research-sigf4-usage
python3 research/1446-noon-ladder/laptop.py run \
  /tmp/zeebra-1446-target/release/examples/sig_f4_study \
  /tmp/zeebra-1446-catalogs /tmp/zeebra-1446-laptop.jsonl.gz \
  --grobx /path/to/grobx-driver
python3 research/1446-noon-ladder/laptop.py table /tmp/zeebra-1446-laptop.jsonl.gz
```

Use the locked [grobx driver](../../tools/external/grobx-driver/README.md) for the optional exact-basis cross-check used in the retained runs.

On the bench host, use the frozen #1442 campaign rows. The discovery tier is set for Noon-11 and the selected tier for Noon-12. Generate catalogs and get the explicit runner flags and memory limits from the manifest:

```sh
python3 tools/campaign_manifest.py catalog --bin /path/to/example/binaries \
  --row noon-11@wide64 --row noon-12@wide64 > noon-wide64.json
python3 tools/campaign_manifest.py flags --tier discovery --engine sig
python3 tools/campaign_manifest.py flags --tier selected --engine sig
```

The flags are for `m34_matrix` admission runs. For the separate serial counts, use the same catalog with the split/usage build of `sig_f4_study`, supplying explicit `--matrix-side`, `--live-gib`, `--interreduction-live-gib`, and `--wall-s` settings alongside the process budget. Keep the instrumented clocks out of the timing comparison.
