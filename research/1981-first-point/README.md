# First-point orchestrator: regret and stop overrun (#1981)

**Measured at:** `f51dd22f` on an AMD Ryzen Threadripper PRO 5995WX, Linux, rustc 1.99.1, release
build, unpinned, 2026-12-16. `slack5-before.txt` ran the same instrument against the library at
`386d4000`, before the stops reached F4's setup. Development figures on a shared host with other
agents' builds running (load average about 3.5); no CCD was reserved. The
[finding](../../docs/research/1981-first-point.md) says what they support.

`regret5.txt`: per row, `row | arm | min ms | median ms | outcome | attempts` for five runs of each
arm in rotating order, then `row | ratio | min | median` (orchestrated over complete).
`slack5.txt` and `slack5-before.txt`: three runs of each arm first, then per wall
`row | wall ms | elapsed ms | overrun ms | outcome | attempts`, the worst of five runs.

Fixtures: the AIR export and `cico.json` as in `research/1978-projection/README.md`, and the CICO
rows written with

```sh
python3 research/1878-poseidon2-koalabear/records.py (moved out in #2534) "$(git rev-parse HEAD)" "$D/cico8.json" \
    pt-poseidon2-rf2-rp2-s{0,1,2,3,6,7}@koalabear pt-poseidon2-rf2-rp2-s{0,1,2,3}@goldilocks
cargo build --release --features external-runners --example first_point_regret
bin="$CARGO_TARGET_DIR/release/examples/first_point_regret"
"$bin" regret "$D" "$D/cico8.json" 5 > regret5.txt
ROWS="air chain,mq gf31 n10 planted,mq gf31 n14,s0@koalabear,s1@koalabear,s0@goldilocks" \
    "$bin" slack "$D" "$D/cico8.json" 5 > slack5.txt
```
