# Homogeneous bilinear degree counts (#1986)

The [degree attribution](../../docs/research/bilinear-degree-peaks.md) uses conventional
grevlex F4 at `6d0b7e29` and the 36 completed balanced homogeneous 6×6 and 7×7
cases from [#1034](../1034-bilinear-census/README.md). There are two seeds,
three support settings and three primes per size. Each system has 2k variables
and 2k − 2 equations. The only output retained here is counts.

## Rebuild

Run from the repository root with a private `CARGO_TARGET_DIR`.

```sh
set -e
cargo build --locked --profile ci-release --features research-sigf4 --example bilinear_census
D=research/1986-bilinear-degrees
B="$CARGO_TARGET_DIR/ci-release/examples/bilinear_census"
export ZB_BLOCKS=1 ZB_ARMS=bilinear ZB_WORKERS=6 ZB_ENTRIES=400000000
for k in 6 7; do
  for f in 31 32003 2147483647; do
    for s in 1000 600 300; do
      for i in 1 2; do
        ZB_SHAPES="${k}x${k}-homogeneous" ZB_INSTANCES="$f/$s/$i" "$B" 1800
      done
    done
  done
done 2> "$CARGO_TARGET_DIR/degree.log"
grep '^block' "$CARGO_TARGET_DIR/degree.log" | LC_ALL=C sort > "$CARGO_TARGET_DIR/blocks.tsv"
diff "$D/blocks.tsv" "$CARGO_TARGET_DIR/blocks.tsv"
python3 -B "$D/test_summarize.py"
python3 "$D/summarize.py" "$D/blocks.tsv" | diff - "$D/tables.md"
```

The laptop run used two simultaneous processes with a 12 GiB RSS guard and a
1,810 second outer timeout per process. All cases completed. The loop above
runs sequentially. The analyzer requires the entire panel.

## Records

Each line of `blocks.tsv` starts with `block`, then x and y variable counts,
kind, prime, support per thousand, seed, zero-based batch, matrix column
degree, x and y degrees, block rows, block columns, nonzeros and maximum
degree in the final basis. Order is lexical for reproducibility. The analyzer
groups by instance and batch.

Homogeneity makes the column sets disjoint, so summing block row counts and
column counts recovers the original dimensions. This reconstruction would
overcount columns on affine inputs. The analyzer rejects them and checks
every instance against the earlier matrix count, maximum degree, peak and
total areas for both schedules, and column count. Each prefix uses two
independent maxima. A degree's median ratio can differ from the quotient of
the displayed median areas.
