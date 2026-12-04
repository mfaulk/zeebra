# #1569: symbolic preprocessing at 31 bits, and packed monomial keys

The note is [`docs/research/m38-n-symbolic.md`](../../docs/research/m38-n-symbolic.md); its header
names the commits, builds and machine.

| File | What |
|---|---|
| `direction.sh` | Off against on (`m34_matrix --packed-keys`) from one binary, interleaved, one JSON line a run |
| `summarize.py` | The note's §4 table from those lines; it also checks that the digest and every work counter agree between the arms |
| `runs.jsonl.gz` | The §4 read at `1dd2b9e8`: nine rows, five repetitions, both arms |
| `runs-unmixed-home.jsonl.gz` | The first build's read on Noon-9, Chandrasekhar-H 11 and Katsura-12 at BabyBear, before the home slot was mixed (§3): three repetitions |
| `profile-patch.py` | The profile-only edit to `src/grobner/sigf4/engine.rs` (three functions out of line) |
| `subtree.py` | Self samples by function under `Engine::symbolic`, from a macOS `sample` file |
| `profile.txt` | Its output on the four kernel rows (§2) |

## Reproducing

```sh
export CARGO_TARGET_DIR=<private target> RUSTC_WRAPPER=""
CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
  cargo build --release --features research-sigf4 --example m34_matrix --example m33_qualify
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify $CARGO_TARGET_DIR/release/examples/m33_qualify --out catalog.json
research/1569-m38-n-symbolic/direction.sh $CARGO_TARGET_DIR/release/examples/m34_matrix \
  catalog.json runs.jsonl 5 eco-13@m31 katsura-12@m31 gen-chandrasekhar-h-12@m31 \
  mq-full-12-s0@m31 noon-9@m31 katsura-12@w59 eco-12@w59 gen-chandrasekhar-h-11@m31 \
  katsura-12@babybear
python3 research/1569-m38-n-symbolic/summarize.py runs.jsonl
```

The profile: apply `profile-patch.py` to `src/grobner/sigf4/engine.rs` at `a70aa22a`, build as
above, run one row in the background and `sample <pid> <secs> 1 -mayDie -file out.txt`, then
`python3 subtree.py out.txt 'Engine$LT$_$C$F$GT$::symbolic'`.
