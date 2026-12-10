# Eco and Chandrasekhar-H campaign inputs (#1445)

On macOS arm64, using the release generator from `2a01b9b6`, all eight wide64 inputs matched
their frozen campaign identities. The replay regenerated Eco-8 and Eco-14 through Eco-16 with the
Rust generator, and Chandrasekhar-H 6 and 14 through 16 with the public-corpus generator at
`c = 51/50`. For each row it checked the characteristic, order, variable and equation counts,
degree profile, field-equation flag, and normalized input digest.

Both public Eco-15 fixtures matched the generated system equation by equation after mapping
gamba's `x0` through `x14` to Zeebra's `x1` through `x15` by position. The replay also checked
both pinned fixture hashes.

| Fixture | Field | Generated normalized input digest |
|---|---|---|
| `eco15-15.txt` | GF(32003) | `27b1868b521aff67d6e8f017f93cc3e1245472e0fb2df080e4f99cf8ae3f201f` |
| `eco15-31.txt` | GF(2³¹ − 1) | `676837e65b8f5ae99eb53fc2d674e5934dc7b1fab93ffcb7b4e65ba331e1426a` |

The campaign manifest already contains the verified rows. The initial bench-host runs use the
generated inputs over wide64 (2⁶⁴ − 353).

## Replay

Run from the repository root. The GPL-3.0 fixtures stay in a temporary directory.

```sh
cargo build --release --example sig_f4_study --features research-sigf4
fixture_dir=$(mktemp -d)
revision=f18c2db3a288f20f63f752b44e0171cf1cb86163
for bits in 15 31; do
    curl -fsSL "https://raw.githubusercontent.com/gblanco92/gamba/$revision/examples/eco15-$bits.txt" \
        -o "$fixture_dir/eco15-$bits.txt" || exit 1
done
python3 research/1445-eco-h-ladder/laptop.py \
    --bin target/release/examples --gamba "$fixture_dir"
```
