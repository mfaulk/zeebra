# `main` against Z0 with every M38 switch off (#1602)

**Measured at:** Z0 `a70aa22a` (tag `measured/1568-z0`), `main` `a12af7bd`, the six switch merges
between them, and the fix `4dee067c` (tag `measured/1602-fix`). Every arm is `m34_matrix --engine
adaptive` at one worker, built from a `git archive` of its commit with `--release`.
`tools/bench-job` in development mode on CPUs 8–23 of the reserved bench host (Threadripper PRO
5995WX), 2026-12-04, untouched BabyBear rows.

**Result.** The 1.0–4.6% that M38's integration read found is one merge: packed monomial keys
(`54fd5ddc`, #1569). With the fix `main` is 0.990–1.011 of Z0 on the eleven rows.

## The chain: which merge

Job `911b36c89331`, 7 repetitions, arm order rotated, 3 of 336 attempts flagged, each arm ÷ Z0:

| Arm | Commit | Six rows, median ratio |
|---|---|--:|
| `m1-interreduction` | `c902c68d` (#1571) | 0.991–1.003 |
| `m2-packed-keys` | `54fd5ddc` (#1569) | 1.016–1.036 |
| `m3-syzygy` | `e1afad9d` (#1570) | 1.004–1.041 |
| `m4-narrow` | `5f62ad33` (#1542) | 1.013–1.044 |
| `m5-prefetch` | `da7f88fa` (#1410) | 1.006–1.037 |
| `m6-sketch` | `6b8f9261` (#1496) | 1.008–1.040 |
| `main` | `a12af7bd` | 1.012–1.034 |

- The arm before packed keys is at Z0 on every row. The step is at packed keys and no later merge
  adds to it.
- `m6-sketch` and `main` are one binary under two names (SHA-256 `18de35d0c43ed5bc…`: no commit
  between them touches the build). Their ratios differ by up to 0.9% on a row, which is this
  read's noise.
- Noon-10 moves most (1.034–1.044 after the merge) and has no lane, as the issue expected: the
  cost is in the symbolic path.

## The cause and the fix

`MonomialTable::local` and `MonomialTable::find_or_insert` each gained a test for the packed
index. Every term of every matrix row passes through both with the switch off, and
`find_or_insert` also grew by the packed arm's body. This is a cost on the default path, not code
placement (#1488).

`View::intern_times` already asks `MonomialTable::pack` once a row, and a `None` there means the
table is hashed. `MonomialTable::intern_times` is reached only after that `None`, so it now calls
the hashed lookup directly, and the packed arm of `find_or_insert` is a separate function kept
out of line. The packed route is unchanged.

Job `b0d1551ebd33`, 7 repetitions, 22 of 231 attempts flagged by the clock rule and excluded,
session not void, digests equal:

| Row | Z0 (s) | `main` ÷ Z0 | fix ÷ Z0 | 95% |
|---|--:|--:|--:|---|
| noon-10 | 6.254 | 1.040 | 1.008 | 0.995–1.017 |
| noon-9 | 0.867 | 1.027 | 1.009 | 0.997–1.019 |
| gen-chandrasekhar-h-11 | 0.653 | 1.033 | 0.995 | 0.990–1.006 |
| gen-chandrasekhar-h-12 | 3.116 | 1.014 | 1.002 | 0.997–1.006 |
| gen-chandrasekhar-h-13 | 15.756 | 1.019 | 1.000 | 0.996–1.005 |
| katsura-12 | 1.500 | 1.031 | 1.011 | 0.992–1.034 |
| katsura-13 | 11.657 | 1.025 | 1.003 | 1.000–1.007 |
| eco-12 | 0.980 | 1.018 | 0.990 | 0.983–1.006 |
| eco-13 | 6.058 | 1.007 | 1.000 | 0.984–1.056 |
| mq-full-11-s0 | 0.916 | 1.012 | 0.994 | 0.985–1.007 |
| mq-full-12-s0 | 6.359 | 1.011 | 1.002 | 0.998–1.015 |

Ten rows are at or under 1.009. Katsura-12 reads 1.011 with an interval that spans 1.00. No
interval lies above 1.01.

## Limits

- Development mode, beside builds on the other CCDs. The ratios are paired inside one job; the
  seconds are not publication figures.
- Eco-14 and Chandrasekhar-H 14 were not read, as in #1573's control.
- With `packed_keys` on, the fix was tested for equal digests and not timed.
- `MonomialTable::intern` and `local`, which the term-backed view and final interreduction call,
  still test for the packed index once a lookup. The read does not show a cost from it.

## The rule this suggests

M38's guard covered adopted changes only. Six changes merged behind switches with no read of
their off arm, and one of them cost the default 1.0–4.6%. A paired read of the off arm against
the frozen baseline before such a merge would have caught it in fifteen minutes; `chain.py` is
that read. Whether it becomes a rule is the owner's decision, put to them in M39's plan.

## Files

| File | What |
|---|---|
| `chain.py` | `manifest` writes a job of paired one-worker arms; `extract` and `tables` as #1573's |
| `records.jsonl.gz` | one line per attempt of both jobs |
| `tables.md` | every ratio above, with its interval |

## Reproducing

```sh
B=/buildcache/cargo-target/zeebra-1602; mkdir -p $B/bin $B/tmp
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR=$B/tmp
for C in a70aa22a c902c68d 54fd5ddc e1afad9d 5f62ad33 da7f88fa 6b8f9261 a12af7bd 4dee067c; do
  mkdir -p $B/src-$C; git archive -o $B/$C.tar $C; tar -xf $B/$C.tar -C $B/src-$C
  (cd $B/src-$C && CARGO_TARGET_DIR=$B/target-$C cargo build -j24 --release --locked --example m34_matrix)
  cp $B/target-$C/release/examples/m34_matrix $B/bin/m34_matrix-$C
done
P=research/1602-main-vs-z0/chain.py
python3 $P manifest --inputs /buildcache/cargo-target/zeebra-1573/inputs \
  --agent "$(scripts/agent/zb-claim.sh id)" \
  --arm z0=<full hash>=$B/bin/m34_matrix-a70aa22a --arm m1-interreduction=<full hash>=... > chain.json
tools/bench-job submit chain.json; tools/bench-reserve.sh reserve
tools/bench-job run <id>; tools/bench-reserve.sh release
python3 $P extract /buildcache/bench-jobs/<chain> /buildcache/bench-jobs/<fix> \
  research/1602-main-vs-z0/records.jsonl.gz
python3 $P tables research/1602-main-vs-z0/records.jsonl.gz > research/1602-main-vs-z0/tables.md
```

`--inputs` is #1573's input directory (`research/1573-m38-integration/README.md`). The first
`--arm` is the baseline; the fix job's arms were `z0`, `main` and `fix` with
`--rows` set to the eleven rows above and `--job 1602-fix`.
