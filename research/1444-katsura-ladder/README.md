# #1444 Katsura ladder, laptop-stage records

The [research note](../../docs/research/1444-katsura-ladder-laptop.md) reports the checks. The
compressed [record](laptop.jsonl.gz) holds, in order: the source revision, platform and binary
SHA-256s; the six frozen manifest rows as regenerated; the Katsura-13 to 16 inputs at three fields
from both generators; the six gamba fixture hashes and the row each equals; and the three replies
of each small control with its msolve digest.

Run at Zeebra `6f22e1e76cce3726cb87d61c2221fd2126ea1025` plus this directory's manifest row, on
the Linux bench host (x86-64, Rust 1.99.1), `--release --features research-sigf4`, eight workers,
unpinned and beside other sessions. The call times and peak RSS inside the replies are development
observations and are published nowhere. msolve is 0.11.0 (`-g 2 -l 2`).

```sh
cargo build --release --features research-sigf4 --example m33_qualify --example sig_f4_study
fixtures=$(mktemp -d)
revision=f18c2db3a288f20f63f752b44e0171cf1cb86163
for n in 13 14 15; do
  for bits in 15 31; do
    curl -fsSL "https://raw.githubusercontent.com/gblanco92/gamba/$revision/examples/kat$n-$bits.txt" \
      -o "$fixtures/kat$n-$bits.txt" || exit 1
  done
done
python3 research/1444-katsura-ladder/laptop.py run --bin "$CARGO_TARGET_DIR/release/examples" \
  --gamba "$fixtures" --out /path/to/new/laptop.jsonl.gz --msolve /path/to/msolve
python3 research/1444-katsura-ladder/laptop.py table research/1444-katsura-ladder/laptop.jsonl.gz
```

The run takes about three seconds. The fixtures are GPL-3.0 and stay in the temporary directory.

On the bench host, the rungs are the frozen campaign rows. The catalog and each tier's runner flags
and job limits come from the manifest:

```sh
python3 tools/campaign_manifest.py catalog --bin /path/to/example/binaries \
  --row katsura-14@wide64 --row katsura-14@m31 --row katsura-15@wide64 --row katsura-16@wide64 \
  > katsura.json
python3 tools/campaign_manifest.py flags --tier discovery --engine adaptive
python3 tools/campaign_manifest.py flags --tier selected --engine adaptive
```
