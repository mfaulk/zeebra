# #1953: live per-stage thread-seconds in both engines' replies

The finding is [`docs/research/live-team-accounting.md`](../../docs/research/live-team-accounting.md).

**Measured at:** Zeebra `e053ca4a` (tag `measured/1953-stage-accounting`; #1953's branch rebased on `main` at `b7ed49be`), `m34_matrix`
built `--release --locked --features research-team-idle` with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`
in a private target directory (SHA-256 `1b9dbfe659c60a4d…`; every record carries it in full).

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
2026-12-15, **development reads**: plain `taskset` lists, no CCD reservation and no `bench-job`,
beside other sessions at load 15–149. A share is a ratio inside one attempt; absolute seconds and
the on/off ratios are not quiet-box figures.

| File | What |
|---|---|
| `m42.py` | the driver: M42's six rows (`research/1804-z0/` job `19d1c3b42b95`'s inputs and discovery flags), arms interleaved with the order rotated by row and repetition |
| `smoke.py` | the earlier functional check: four narrow MinRank inputs, both engines, digests against Singular |
| `dev-records.jsonl.gz` | every attempt (184): default configuration `on`/`off` at 8 (CPUs 40–47), 16 (40–55) and 32 (8–39), three repetitions; `on-m42cfg` (`--no-pairs-team --no-lane16`) at 8 (8–15), 16 (16–31) and 32 (8–39), two repetitions; the paired cost read at 8 workers on CPUs 56–63, ten repetitions on two rows |
| `m42cfg-shares.jsonl` | `tools/bench_team_compare.py` of the `on-m42cfg` arm against `research/1806-team-idle/records.jsonl` |
| `default-shares.jsonl` | the same for the default configuration, with the paired `off` arm |

## Reproduce

```sh
B=$CARGO_TARGET_DIR/release/examples/m34_matrix
python3 -B research/1953-stage-accounting/m42.py $B --workers 32 --cpus 8-39 --reps 3 --job w32 > w32.jsonl
python3 -B research/1953-stage-accounting/m42.py $B --workers 32 --cpus 8-39 --reps 2 --job c32 \
    --arms on --label=-m42cfg "--extra=--no-pairs-team --no-lane16" > c32.jsonl
grep '"arm":"on"' w32.jsonl > on.jsonl; grep '"arm":"off"' w32.jsonl > off.jsonl
python3 -B tools/bench_team_compare.py research/1806-team-idle/records.jsonl on.jsonl --off off.jsonl --workers 32
python3 -B tools/bench_team_compare.py research/1806-team-idle/records.jsonl c32.jsonl --workers 32
```
