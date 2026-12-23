# #2262: the generators' setup sort on support keys

The finding is [`docs/research/2262-support-term-sort.md`](../../docs/research/2262-support-term-sort.md).

**Measured at:** the commit the note names, on an Apple M4 Pro laptop (48 GiB, macOS 15.7.3),
unpinned, one worker, 2026-12-22: development figures. One `m34_matrix` binary for both arms,
`--release --locked --features research-sigf4`, thin LTO, 16 codegen units, rustc 1.95.0.

- Arms: `off` (today's defaults, which include `indexed_term_sort`) and `support`
  (`--support-term-sort`, `F4Reduction::support_term_sort`).
- Inputs: heights 1 to 4 of the Poseidon2 AIR chain over BabyBear (314, 612, 910 and 1,208
  variables), as catalog records written by `tools/campaign_manifest.py catalog --air` from the
  Plonky3 export at `0d803737` (`tests/fixtures/air/README.md`), one record a file. Run
  `--engine f4`, as #2001's stage read was.

## Files

| File | What |
|---|---|
| `read.sh` | The call read: two arms interleaved with the order alternated a repetition, unstaged and `--stages`, one worker; pinned with `taskset` where there is one |
| `read.jsonl.gz`, `summary.md` | Heights 1 to 4, five repetitions, and `summarize.py`'s table |
| `summarize.py` | Call ratios, setup and setup-sort clocks, and the basis digest check |
| `crossover.rs.txt` | The width and density read, to paste into `src/sorting.rs`'s tests |
| `crossover.jsonl` | Its output, release build: one line a width, order and support size, 21 paired rounds |

## Reproduce

```sh
export CARGO_TARGET_DIR=$SCRATCH/t RUSTC_WRAPPER="" CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
cargo build --locked --release --features research-sigf4 --example m34_matrix --example air_chain
for h in 1 2 3 4; do
  python3 tools/campaign_manifest.py catalog --bin $CARGO_TARGET_DIR/release/examples \
    --air $AIR_EXPORT --row poseidon2-air-chain-$h@babybear > $SCRATCH/poseidon2-air-chain-$h@babybear.json
done
S=$SCRATCH B=$CARGO_TARGET_DIR/release/examples/m34_matrix REPS=5 \
  ROWS="$(for h in 1 2 3 4; do echo "$SCRATCH/poseidon2-air-chain-$h@babybear.json:poseidon2-air-chain-$h@babybear:f4"; done)" \
  bash research/2262-support-term-sort/read.sh
python3 research/2262-support-term-sort/summarize.py $SCRATCH/read.jsonl
```

A record is 0.1 to 1.9 GB of JSON, so write one a file; a single catalog of all four is 3.6 GB
and every run would parse it. On the bench host set `CPUS` to one CCD of a reservation.

For the crossover, paste `crossover.rs.txt` into the `tests` module of `src/sorting.rs` and run
`cargo test --release --lib sorting::tests::support_crossover -- --ignored --nocapture --test-threads=1`.
The first grevlex line (32 variables, degree at most 3) is missing from `crossover.jsonl`: the
test harness wrote its own line in front of it.
