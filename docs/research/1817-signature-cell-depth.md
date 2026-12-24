# Products per cell in the signature engine's field reducer at BN254 Fr (#1817, step 1)

**Verdict:** pending. Go: a 9-limb delayed-reduction lane would keep one reduction in 43 to 408 in the signature engine's field reducer on every row counted, against a rule of at most one in 5; the kernel, the switch and the reads (#1817 steps 2 to 4) are not done.

**Status:** step 1 of #1817 done, 2026-12-24. Counts only. No default moved, and the default
build is unchanged: the count is a recorder hook that is zero-sized without its feature.

**Measured at:** `e89c67fd` (tag `measured/1817-signature-cell-depth`). Mode: counts only; no
timing or memory figure was taken, and none here is a result. Apple M4 Pro laptop, rustc 1.95.0,
the crate's `release` profile, `--features research-cell-depth`. The counts are exact and repeat.
Records: [`research/1817-signature-cell-depth/`](../../research/1817-signature-cell-depth/README.md).

Follows [`bn254-reduction-count.md`](bn254-reduction-count.md) (#1801), whose count was taken on
conventional F4's batches and whose §5 asked for this one before any wiring.

## 1. The rule, from the issue

Build the lane only if it keeps **at most one reduction in 5** in the signature engine's field
reducer, on Katsura-12, Eco-12 and a dense MQ row at BN254 Fr. #1801 guessed the signature
engine's cells might be shallow: "a cell that takes 5 products where these take 80 keeps about one
reduction in 5, not one in 48".

## 2. The definition, which is #1801's

The field reducer today does one Montgomery product, so one reduction, per coefficient product:
`P` reductions. A delayed-reduction lane (#1801 §1 and §3) pays, per reduced row,

- one wide reduction per **cell read**, `R`: every cell of the working row that the row loaded
  or a product touched, cancelled cells included, since a 9-limb cell that cancelled is a nonzero
  integer and has to be reduced to be seen as zero;
- one field product per **pivot application**, `A`, which rescales the multiplier.

So the lane does `R + A` reductions where the field route does `P`, and it **keeps one
reduction in `P / (R + A)`**. This is #1801's "reductions per product in a lane, `(R + A) / P`",
inverted. The go rule reads `P ≥ 5 (R + A)`.

No capacity term enters. A 9-limb cell over BN254 Fr admits 2⁶⁸·¹ products before it must
reduce and over BLS12-381 Fr 2⁶²·⁹ (#1801 §3), and the bound is proved for 2³² products in one
cell. The deepest cell counted here took 6,990. No cell is reduced early.

Two differences from #1801's instrument, neither in the accounting:

- **Where it counts.** #1801 replayed conventional F4's batch matrices in an example. This count
  is inside the engine: a hook on `Workspace::reduce_field` in `sigf4/engine.rs`, which both the
  touched-word path and the column scan (`reduce_scanning`) go through, sees each row's loaded
  columns and every pivot the pass applies. A pivot's tail only reaches columns to its right, so
  a cell has all its products when the reducer passes it, and the row's cells are tallied when
  the row ends. `P` here is the engine's own count: the tally equals
  `SigF4Statistics::coefficient_products` for batch elimination and `interreduction_products`
  for the final interreduction, which a test holds on a live run.
- **A row is a call.** The unit is one call of the reducer. At one worker a target is one call.
  The parallel cascade reduces a target against the reducer block and then again against the
  batch's earlier targets, so a target can be two calls, and its surviving cells are read twice.
  A lane would do the same, so the reads are counted as the engine makes them.

The run is the default graded route, `F4Options::recommended()` on the asked number of threads;
the instrument refuses a row that route does not send to the signature engine. Batch elimination
(`reduce_pivots`: the serial pass, the parallel cascade, promoted rows) and the final
interreduction (`reduce`) are tallied apart.

## 3. The count

BN254 Fr, one worker, the default route (serial cascade). Katsura is named as in #1801, by the
classical index: Katsura-12 is `katsura::<13, _>`, 13 variables. The corpus row the repository
calls `katsura-12` is `katsura::<12, _>`, which is Katsura-11 here; both are counted. `mq-dense-12`
is #1801's row, same generator and seed. Katsura-9 is #1801's other row, for the comparison in §4.

| | Katsura-12 | Katsura-11 | Eco-12 | `mq-dense-12` | Katsura-9 |
|---|---:|---:|---:|---:|---:|
| Batches | 15 | 12 | 25 | 4 | 10 |
| Rows reduced, batches and interreduction | 2,695 and 2,091 | 1,351 and 1,050 | 2,897 and 743 | 1,512 and 12 | 357 and 272 |
| Coefficient products `P` | 11,458,262,442 | 1,466,511,526 | 608,624,137 | 67,311,578 | 26,786,952 |
| of which interreduction | 28,584,285 | 6,368,681 | 23,059,098 | 286 | 325,110 |
| Cells read `R` | 21,118,403 | 5,247,173 | 6,044,994 | 544,677 | 346,403 |
| Pivot applications `A` | 6,919,837 | 1,609,602 | 3,568,549 | 495,925 | 101,005 |
| Reductions a lane still does, `R + A` | 28,038,240 | 6,856,775 | 9,613,543 | 1,040,602 | 447,408 |
| **A lane keeps one reduction in** | **408.6** | **213.8** | **63.3** | **64.6** | **59.8** |
| Batch elimination alone | 515.2 | 272.6 | 66.1 | 64.6 | 76.4 |
| Interreduction alone | 4.8 | 4.2 | 30.5 | 1.8 | 3.2 |
| Most products in one cell | 6,990 | 3,079 | 2,124 | 614 | 729 |
| Rule: at most one in 5 | **go** | **go** | **go** | **go** | **go** |

**Go on every row, at 12 to 81 times the rule.** Ratios here are rounded down. The guess in #1801 §5 was wrong in
direction: the signature engine's cells are deeper than conventional F4's, not shallower.

Products per cell before its read, both reducers together, as shares of the reads and of the
products that landed in those cells:

| Products in the cell | Katsura-12 reads | products | Eco-12 reads | products | `mq-dense-12` reads | products |
|---|---:|---:|---:|---:|---:|---:|
| 0 (loaded only) | 15.1% | 0 | 4.6% | 0 | 1.5% | 0 |
| 1 | 2.0% | 0.0% | 10.9% | 0.1% | 1.5% | 0.0% |
| 2 to 4 | 10.7% | 0.1% | 16.8% | 0.5% | 3.7% | 0.1% |
| 5 to 16 | 10.7% | 0.2% | 19.7% | 1.8% | 10.4% | 0.9% |
| 17 to 64 | 11.1% | 0.7% | 18.7% | 6.5% | 24.3% | 7.5% |
| 65 to 256 | 11.7% | 3.1% | 17.4% | 23.2% | 43.6% | 51.6% |
| 257 and over | 38.7% | 96.0% | 11.9% | 67.9% | 15.0% | 40.0% |

Cells of at most 16 products are 38% and 52% of the reads on Katsura-12 and Eco-12 and 17% on
`mq-dense-12`, and hold under 2.5% of the products. On each of the three rows at least 91% of the
products land in cells that take more than 64.
Katsura-11 and Katsura-9 are in
[`tables.md`](../../research/1817-signature-cell-depth/tables.md) with every row here.

**The final interreduction is the shallow part.** On Katsura it keeps one reduction in 3.2 to
4.8, under the rule, and on `mq-dense-12` one in 1.8: its rows are basis elements, mostly loaded
entries that few pivots touch. It is 0.2% to 1.2% of the products on Katsura and 286 products on
`mq-dense-12`, so it does not move a row's figure, and on Eco-12, where it is 3.8% of the
products, it keeps one in 30.5. A lane there buys little; step 3's switch can leave the
interreduction on the field route without losing what this count found.

### Over BLS12-381 Fr

Every count is the same, entry for entry, on all five rows at one worker: the supports decide
them, not the field, as #1801 found on its batches.

### More than one worker

**The count depends on the worker count, and the verdict does not.** At four workers the default
route runs the parallel cascade, which reduces a target in two calls and redoes work after a
promotion, so it reads more cells and, off dense MQ, multiplies more:

| BN254 Fr, both reducers | Katsura-12 | Katsura-11 | Eco-12 | `mq-dense-12` | Katsura-9 |
|---|---:|---:|---:|---:|---:|
| Products `P`, 4 workers | 11,498,851,253 | 1,561,352,425 | 737,054,018 | 67,311,578 | 27,133,190 |
| against 1 worker | 1.004× | 1.065× | 1.211× | 1.000× | 1.013× |
| Cells read `R`, 4 workers | 30,172,125 | 8,487,740 | 8,853,759 | 646,478 | 518,955 |
| against 1 worker | 1.43× | 1.62× | 1.46× | 1.19× | 1.50× |
| **Keeps one reduction in** | **308.8** | **151.3** | **55.6** | **58.9** | **43.3** |
| Rule: at most one in 5 | go | go | go | go | go |

Eco-12 and Katsura-9 at eight workers print the tallies they print at four. The count at four
workers repeats exactly from run to run on Eco-12, so the tally is sound under the team; whether
it repeats on every row at every team was not checked. The interreduction's tally is the same at
every worker count.

## 4. Against #1801's batches

| | Conventional F4 (#1801) | Signature engine, batches | Signature engine, all |
|---|---:|---:|---:|
| Katsura-9: products `P` | 465,765,546 | 26,461,842 | 26,786,952 |
| Katsura-9: keeps one reduction in | 47.7 | 76.4 | 59.8 |
| `mq-dense-12`: products `P` | 77,779,702 | 67,311,292 | 67,311,578 |
| `mq-dense-12`: keeps one reduction in | 60.8 | 64.6 | 64.6 |

The signature engine does 17.6 times fewer products than conventional F4 on Katsura-9, and
they land as deep. Its reducer rows are long: 26.5 M products over 100,054 applications is
264 products per application, against 118 on conventional F4's batches, and a target of a few
hundred columns takes hundreds of them.

**What the ratio buys, in #1801's unit costs.** Not measured here: #1801 §2 read, on the bench
host over BN254 Fr, 20.9 to 21.6 ns for the shipped product and subtract, 7.4 to 8.1 ns for the
lane's multiply-add and 12.3 to 13.7 ns for its read. At those costs the lane's arithmetic is
`P · t_madd + R · t_read + A · t_field` against `P · t_field`, which is 2.5 to 2.9 times less on
every row and worker count above; at exactly one reduction in 5, with as many reads as applications, it is 1.8 to 2.0, the
issue's "near 2×".
The reads and multipliers add 0.04 to 0.34 ns to a product. That is the arithmetic alone, on
another machine's costs. The signature engine's field reducer already has the lean loop (#1801
§5), so #1801's matrix-level 2.7× for the delay alone is the figure to expect of a kernel, and
only a read can say what a call gets.

## 5. What this does not show

- **Any time.** This is a count. The share of a call the field reducer's arithmetic takes on
  these rows is not measured here, and a kernel ratio is a ceiling on the call only where that
  share is large.
- **The working row's width.** A 9-limb cell is 72 bytes against 32. Katsura-12's widest batch
  and its cache footprint are not read here; #1801's rows stayed inside L2.
- **aarch64 or x86-64 unit costs** for the signature engine's kernel: none taken.
- **Rows outside these four families.** Sparse cubic rows (Poseidon-shaped) are not counted, and
  the default route sends some of them to conventional F4.
- **The cascade's discarded work at other team sizes.** Counted at one and four workers, with
  eight checked equal to four on two rows.

## 6. What remains

Steps 2 to 4 of #1817, unchanged by this count:

1. **The kernel** beside the three lanes of `src/linalg/lane.rs`: stored Montgomery limbs as
   pivot values, 9-limb cells, the arithmetic and bound of #1801 §3, offered for moduli with top
   limb below `2⁶³ − 2³⁰`. Done since this count: `src/linalg/lane/wide.rs`, whose
   `WideLane::reduce_rows_against_pivots` is the matrix pass and whose `WideWorkspace` is the
   one-row reducer. Only item 2's switch selects it.
2. **The switch**, off by default, on `SigF4Options` and its `signature_*` mirror, and on
   conventional F4's forward lane, with equality tests against the field route at one worker and
   at several. This count says the batch reducer is where the lane pays and that the final
   interreduction can stay on the field route.
   Done since this count, off by default: `SignatureTuning::wide_lane` and
   `F4Lanes::wide_lane` (`docs/guide/f4.md`). The interreduction stays on the field route.
3. **The reads**, on the bench host: #1801's pinned matrix-level read, then complete solves with
   peak RSS. Not done; nothing here or in the switch's pull request is a timing.

### Step 4 commands

Commands only: no figure has been taken with them. `m34_matrix` has the switch as `--wide-lane`,
`--wide-lane-min-reuse N` and `--f4-wide-lane`
([benchmarking guide](../guide/benchmarking.md#the-9-limb-lanes-switches-1817)). The catalog is
#1189's panel, whose pairing-field records are `katsura-9`, `katsura-12` (12 variables, which is
Katsura-11 in §3), `eco-12` and `noon-9`, the sparse row for the reuse rule. §3's Katsura-12 in
13 variables and `mq-dense-12` have no catalog record at these fields; a read of them needs one
written first.

```sh
export RUSTC_WRAPPER="" CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1817
tools/bench-job build-lock -- cargo build --release --features research-sigf4 \
  --example m34_matrix --example m33_qualify
B=$CARGO_TARGET_DIR/release/examples
python3 research/1189-ao-field-panel/catalog.py build --qualify $B/m33_qualify \
  --out $CARGO_TARGET_DIR/catalog.json

tools/bench-reserve.sh reserve          # CCDs 1-2, CPUs 8-23; release when the session ends
read_arm() {                            # read_arm CPUS WORKERS ENGINE ID FLAGS...
  local cpus=$1 workers=$2 engine=$3 id=$4; shift 4
  tools/bench-reserve.sh run zb-1817 "$cpus" env RUSTC_WRAPPER="" \
    $B/m34_matrix --catalog $CARGO_TARGET_DIR/catalog.json --id "$id" --engine "$engine" \
    --workers "$workers" --wall-s 900 --require-pinned "$@"
}
# The signature engine: off, on under the reuse rule (4), forced on every batch.
for repetition in 1 2 3 4 5; do
  for field in bn254 bls12-381; do
    for row in katsura-9 katsura-12 eco-12 noon-9; do
      for team in "8 1" "8-15 8"; do
        set -- $team
        read_arm $1 $2 sig $row@$field --no-wide-lane
        read_arm $1 $2 sig $row@$field --wide-lane
        read_arm $1 $2 sig $row@$field --wide-lane --wide-lane-min-reuse 0
      done
    done
  done
done >> sig.jsonl
# Conventional F4's serial forward pass, separately, at one worker.
for repetition in 1 2 3 4 5; do
  for field in bn254 bls12-381; do
    for row in katsura-9 eco-12 noon-9; do
      read_arm 8 1 f4 $row@$field --no-f4-wide-lane
      read_arm 8 1 f4 $row@$field --f4-wide-lane
    done
  done
done >> f4.jsonl
tools/bench-reserve.sh release
```

Each reply is one JSON line. An arm is told by `wide_lane`, `wide_lane_min_reuse` and
`f4_wide_lane`; the time is `call_ns`, the peak RSS `call_peak_rss_bytes`, and on `sig`
`lane_batches` beside `batches` says how many batches took the lane. `basis_sha256` must be equal
across a row's arms. `--engine adaptive` in place of `sig` reads the same switch through the
dispatcher, which is the route a default would move; it reports no `lane_batches`.

The instrument stays until #1817 closes: feature `research-cell-depth` (`# Owner: #1817` in
`Cargo.toml`), `src/grobner/sigf4/cell_depth.rs`, the `CellDepth` hook in `sigf4/recorder.rs`,
`examples/signature_cell_depth.rs` and the `research-cell-depth` set of `tools/ci-research.sh`.
Step 3's equality tests can hold a lane's reads to this tally. The pull request that closes
#1817 deletes it, and `e89c67fd` is the commit to bring it back from.
