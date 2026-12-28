# Round-system replay (#1990)

Findings (`docs/research/round-replay.md`, moved out in #2534) · [Counts](tables.md)

Run from the repository root with Python 3.11+, a private `CARGO_TARGET_DIR`
and `AIR_DIR` pointing to the [regenerated chain fixtures](../../tests/fixtures/air/README.md).
The AIR driver spools seven dense exponent streams to a temporary file.
The round driver uses the public corpus generator and checks its admission
rule. The shifted outputs and constants are synthetic controls.

```sh
set -e
D=research/1990-round-replay
B="$CARGO_TARGET_DIR/ci-release/examples"
cargo build --locked --profile ci-release --features research-work --example round_replay --example air_chain
python3 -B "$D/test_panel.py"
for file in "$D"/*@*.tsv; do
    shape=$(basename "$file" .tsv)
    python3 -B "$D/panel.py" "$B/round_replay" "$shape" > "$CARGO_TARGET_DIR/$shape.tsv"
    cmp "$file" "$CARGO_TARGET_DIR/$shape.tsv"
done
python3 -B "$D/air.py" "$B" "$AIR_DIR" > "$CARGO_TARGET_DIR/air.tsv"
cmp "$D/air.tsv" "$CARGO_TARGET_DIR/air.tsv"
python3 -B "$D/report.py" > "$CARGO_TARGET_DIR/tables.md"
diff -u "$D/tables.md" "$CARGO_TARGET_DIR/tables.md"
```

## Goldilocks RP3

For the original counts use `262e9bc2` and pass
`poseidon2-rf2-rp3-s0@goldilocks` to the driver above. The run on
macOS arm64 used a 34 GiB process-group RSS limit, sampled every five
seconds by an external monitor. The largest sample was 21,333,648 KiB.
The driver itself has no RSS guard.

After a pause following all six slice seeds and the first two target
seeds, a fresh process learned the same source and ran the remaining
ten destinations. Both runs used the same revision and profile. The
combined rows matched the driver's seed order and all 18 distinct
destination hashes were regenerated from the corpus.

At `a7c470f8` the trace recorder borrows reducers and monic pair rows
that are already pivots. The example releases the source bases after
comparison and the observed trace before apply. All 90 earlier round
comparisons reproduced byte for byte. A separate Goldilocks RP3 trial
at that revision crossed 12 GiB before returning its first result.
Allow more memory for this shape even with the storage changes.

## Protocol and units

The example reads whitespace-separated integers. Start with characteristic
and arity, followed by the source system, then any number of seed and system
pairs. Each system begins with its equation count. Each equation begins
with its term count, followed by a coefficient and an exponent vector for
each term. Each input SHA-256 covers just that destination system in decimal
with single spaces and no trailing newline. The source is the unmodified
seed-zero public system. For Feistel the model has fixed constants and no
slice seed. AIR uses the pinned height-one input from #1442.

The example first checks the source bases from `ReplayTrace::learn` and
`tracing::learn` for equality. Each destination gets its own exact cold
solve under the tracing observer. The comparison checks the returned
polynomials directly, including after fallback. The replay uses
`ReplayCheck::new(seed)`. Cold and replay use conventional F4, grevlex,
baseline parallel settings and one worker.

- Learned, cold and matched count rounds in the source, destination and
  common prefix. Divergence comes from `tracing::compare`. Fallback reports
  the checked replay outcome independently.
- Full forward and backward count cold engine coefficient products under
  `research-work`. Prefix sums both across matching rounds. It bounds
  work available for reuse if a later round differs.
- Apply forward and backward count replay products. Check counts the
  randomized output check. Paid sums all three and adds the full cold
  work on a fallback. The table divides sums across six seeds. A dash
  indicates a zero denominator.
- Counts omit learning, symbolic preprocessing, allocation, final cleanup
  outside the batch counters and the independent comparison. They cannot
  predict the ratio of wall times directly.
