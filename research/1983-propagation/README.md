# Bounded propagation on the AIR chain and controls (#1983)

**Measured at:** `24755020` on an Apple M4 Pro, macOS arm64, 2026-12-12.
The [finding](../../docs/research/1983-propagation.md) describes the timer boundaries.
Development runs with concurrent builds. Zeebra used rustc 1.95.0 and the
isolated grobx 0.202.1 driver used rustc 1.99.1, both in release mode.

Regenerate the [AIR fixtures](../../tests/fixtures/air/README.md) at Plonky3
`0d803737b681774186cd283b1fd2d8e493655c82` with `--poseidon2`.
Set `D` to that output directory and `CARGO_TARGET_DIR` to private scratch space.
From the root run

```sh
cargo build --release --locked --example air_chain --example propagation_control
cargo +1.99.1 build --release --locked --manifest-path tools/external/grobx-driver/Cargo.toml \
    --target-dir "$D/grobx"
examples="$CARGO_TARGET_DIR/release/examples"
for height in 1 2; do
    "$examples/air_chain" "$D" "$height" > "$D/$height.ms"
    "$examples/air_chain" "$D" "$height" --propagate
done
python3 research/1878-poseidon2-koalabear/records.py (moved out in #2534) "$(git rev-parse HEAD)" "$D/cico.json" \
    pt-poseidon2-rf2-rp2-s0@koalabear
"$examples/propagation_control" "$D/cico.json"
python3 research/1983-propagation/grobx.py "$D" "$D/grobx/release/grobx-driver"
```

In `samples.txt`, AIR rows give variables, forks and elapsed nanoseconds.
Control rows give name, seed, fixed coordinates, nanoseconds per probe over
1,000 calls and nanoseconds for the complete solve. Driver rows give height,
trial and nanoseconds for the internal solve, subprocess and whole point path.
