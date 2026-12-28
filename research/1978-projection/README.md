# Fill-gated projection samples (#1978)

**Measured at:** `7a38a346` on an AMD Ryzen Threadripper PRO 5995WX, Linux, rustc 1.99.1, release.
`sat.txt` and `air-first.txt` ran a build of the same library code from `4282a494`. Development
runs on a loaded box, one pinned core each; the [finding](../../docs/research/1978-fill-gated-projection.md)
says what the figures support.

Each line is `row | arm | minimum wall ms | ratio to plain | outcome and transform`. `control.txt`
lines are `control | seed | probe per call | complete solve | share`.

Regenerate the AIR export as in `research/1983-propagation/README.md` into `D`, write the CICO
catalog with `research/1878-poseidon2-koalabear/records.py (moved out in #2534)`, and from the root run

```sh
cargo build --release --features external-runners --example projection_point
bin="$CARGO_TARGET_DIR/release/examples/projection_point"
taskset -c "$CPU" "$bin" sat 3 > sat2.txt
taskset -c "$CPU" "$bin" air "$D" 1 3 > air.txt
taskset -c "$CPU" "$bin" air "$D" 2 3 >> air.txt
taskset -c "$CPU" "$bin" control "$D/cico.json" > control.txt
```
