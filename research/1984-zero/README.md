# Conventional F4 zero-row work (#1984)

[Decision](../../docs/research/conventional-point-skipping.md) · [Counts](tables.md) · [Timings](timings.md)

**Measured at:** `5fd8935b505c4738e3727a3b68ddded938f08c93` with the standalone
driver here, Apple M4 Pro, 48 GiB, macOS 15.7.3 arm64, rustc 1.95.0, default
features, release without LTO. Laptop development run, unpinned.

`prepare.py` copies the source into a disposable directory and assembles the
example from `driver.rs.in` and the AIR chain generator. `fixtures.py` exports
the four seed-0 T-PT1 models and the seed-6 KoalaBear point control (k2s6),
all with two full rounds, preserving variable order.
k and g mean KoalaBear and Goldilocks. The digit is the partial round count.
AIR uses height 1 with bound public values over BabyBear. Its 314 variables
include the 16 public values. The generator checks the original trace witness.

`counts.jsonl.gz` holds the basis size and per-batch trace totals. The observer
discards each round after counting it and checks the predicted basis growth
at the next batch. Counts use conventional grevlex F4, eight forward workers,
automatic symbolic teams up to eight, a two-million row and column cap and the
recommended live-entry limits. The reference pass counts pivot entries per
subtraction. No full matrices or external AIR records are committed.

From the checkout root, use `python3 research/1984-zero/summarize.py` for the
committed count table and `python3 research/1984-zero/score.py` for timings. For new records prepare an empty scratch directory containing
`data`. Follow [the AIR instructions](../../tests/fixtures/air/README.md) with
Plonky3 `0d803737b681774186cd283b1fd2d8e493655c82`, passing the exporter
`"$scratch/data" --poseidon2`. From the checkout root with an absolute scratch path, run the following.

```bash
set -euo pipefail
d=research/1984-zero
python3 "$d/prepare.py" "$scratch/work"
python3 "$d/fixtures.py" "$scratch/data"
(cd "$scratch/work" && CARGO_TARGET_DIR="$scratch/work/target" CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false cargo build --locked --release --example zero)
python3 "$d/collect.py" "$scratch/work" | gzip -n > "$scratch/counts.jsonl.gz"
python3 "$d/summarize.py" "$scratch/counts.jsonl.gz"
python3 "$d/trials.py" "$scratch/work" "$scratch/counts.jsonl.gz" | gzip -n > "$scratch/trials.jsonl.gz"
python3 "$d/score.py" "$scratch/trials.jsonl.gz"
```

`trials.py` alternates arm order and runs each solve in a fresh process, pairing
the root-search seed and using that seed for the screened arm's zero tests.
The first arm in pair one is exact. Seeds are 1984–1988 except on g3, where
the laptop read is three pairs with seeds 1984–1986 because of the cost. The time
between entering and returning from `solve_one_reported` includes any exact
rerun. A second substitution check is outside the clock. Conversion uses
adaptive FGLM with eight Wiedemann workers and increased limits for D = 16,807.
The fixture export, process startup and system parsing are outside the clock.

`trials.jsonl.gz` records total nanoseconds (`ns`), the final route's basis,
check and stage sum in nanoseconds, the final answer, whether the screened
attempt supplied the point (`hit`) and the configured whole-call error bound.
After fallback, stage counters describe the exact rerun alone. The total still
charges both attempts. The seed-6 arm and stage clocks in the solve branch
were finalized after the seed-0 and AIR counts, with no change to counting.
