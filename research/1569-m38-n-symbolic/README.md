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
| `bench-host.py` | The bench host's pinned read (§7): `manifest` writes the `bench-job` manifest, `extract` the records from the jobs' journals, `tables` the tables and the adoption rule |
| `bench-host-records.jsonl.gz` | One line per attempt of jobs `69b943e3a44d` (void) and `8f8344e3a02b` (the session read), both from one binary at `8d5f10b9`: arm, row, repetition, call time, digest, counters, clock, flags |
| `bench-host-tables.md` | Every §7 table, generated |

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

The bench host's read (§7), measured at `8d5f10b9` with `--release`, `tools/bench-job` in
publication mode on CPUs 8–23 of the reserved bench host, 2026-12-04. The tables come from the
committed records:

```sh
python3 research/1569-m38-n-symbolic/bench-host.py tables \
  research/1569-m38-n-symbolic/bench-host-records.jsonl.gz
```

and the sessions from (the inputs are #1549's saved requests, `<field>/<row>/record.json`):

```sh
git archive 8d5f10b9 | tar -x -C "$SRC" && cd "$SRC"
cargo build -j24 --release --locked --features research-sigf4 --example m34_matrix
python3 research/1569-m38-n-symbolic/bench-host.py manifest --from "$REQUESTS" --inputs "$INPUTS" \
  --bin "$CARGO_TARGET_DIR"/release/examples/m34_matrix --commit 8d5f10b9... \
  --agent "$(scripts/agent/zb-claim.sh id)" > manifest.json   # --rows FIELD/ROW... for the re-run's set
tools/bench-job submit manifest.json    # then `run`, under a reservation
python3 research/1569-m38-n-symbolic/bench-host.py extract /buildcache/bench-jobs/<job>... \
  research/1569-m38-n-symbolic/bench-host-records.jsonl.gz
```

The profile: apply `profile-patch.py` to `src/grobner/sigf4/engine.rs` at `a70aa22a`, build as
above, run one row in the background and `sample <pid> <secs> 1 -mayDie -file out.txt`, then
`python3 subtree.py out.txt 'Engine$LT$_$C$F$GT$::symbolic'`.
