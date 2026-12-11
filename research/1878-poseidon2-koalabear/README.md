# #1878: Poseidon2 at KoalaBear on each forced route, and a sparse cubic rule, on the laptop

The finding is
[`docs/research/1878-poseidon2-koalabear-dispatch.md`](../../docs/research/1878-poseidon2-koalabear-dispatch.md).

**Measured at:** Zeebra `4744c98f` (`count`, tag `measured/1878-count`) and `72ddad04` (`heldout`
and the controls, tag `measured/1878-rule`), branch `research/1878-poseidon2-koalabear`.
`examples/m34_matrix` built with `--release --features research-sigf4` and
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, Apple M4 Pro laptop (10
performance and 4 efficiency cores, 48 GiB, macOS arm64), 2026-12-11. Unpinned, with other agents
building on the machine: every time here is a development figure.

## Files

| File | What |
|---|---|
| `records.py` | the issue's three `T-PT1` point rows (`pt-poseidon2-rf2-rp3-s{0,2,3}@koalabear`) as one catalog |
| `records_gb.py` | the held-out `T-GB` rows and the Feistel-MiMC controls as one catalog |
| `run.py` | the runner: one `m34_matrix` process an attempt, arms interleaved, a 600 s kill by PID |
| `summarize.py` | `tables.md` from the records |
| `heldout-declared.txt` | the held-out set as declared before it was read, and its two amendments |
| `count.jsonl.gz` | the count at 1, 2, 4 and 8 workers, `--task point --stages`, three repetitions |
| `heldout.jsonl.gz` | the held-out read, `--task gb`, with the rule's arm |
| `controls.jsonl` | the rule's route and digest on Feistel-MiMC at 6–9 rounds |
| `tables.md` | generated |

## Reproduction

From the repository root, at each commit:

```sh
export RUSTC_WRAPPER= CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
CARGO_TARGET_DIR=$SCRATCH/t cargo build --release --features research-sigf4 --example m34_matrix
B=$SCRATCH/t/release/examples/m34_matrix
D=research/1878-poseidon2-koalabear
python3 $D/records.py $(git rev-parse HEAD) $SCRATCH/rows.json \
  pt-poseidon2-rf2-rp3-s0@koalabear pt-poseidon2-rf2-rp3-s2@koalabear pt-poseidon2-rf2-rp3-s3@koalabear
python3 $D/run.py $B $SCRATCH/rows.json --rows pt-poseidon2-rf2-rp3-s0@koalabear,pt-poseidon2-rf2-rp3-s2@koalabear,pt-poseidon2-rf2-rp3-s3@koalabear \
  --workers 1,2,4,8 --arms adaptive,sig,f4 --reps 3 --label count > count.jsonl
python3 $D/records_gb.py $(git rev-parse HEAD) $SCRATCH/heldout.json \
  poseidon2-rf2-rp2-s1@koalabear poseidon2-rf2-rp2-s6@koalabear poseidon2-rf2-rp3-s1@koalabear poseidon2-rf2-rp4-s0@koalabear
python3 $D/run.py $B $SCRATCH/heldout.json --task gb --rows poseidon2-rf2-rp2-s1@koalabear,... \
  --workers 1,2,4,8 --arms adaptive,sig,f4,rule --arm-flags rule=adaptive:--sparse-cubic --reps 3 \
  --label heldout > heldout.jsonl
python3 $D/summarize.py count.jsonl heldout.jsonl > tables.md
```

The held-out read ran its first repetition over all four rows, then repetitions 1 and 2
(`--rep-start 1`) over the three smaller rows at every count and over `rf2-rp4-s0` at 2 and 8
workers only, as the declaration's second amendment says.
