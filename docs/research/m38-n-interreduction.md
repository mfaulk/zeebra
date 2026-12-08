# M38 N, laptop stage: final interreduction on lane words at 31 bits (#1571)

**Verdict:** rejected. The 31-bit interreduction lane stays off after only dense MQ met the M38 go rule.

**Status:** laptop stage done, 2026-12-03. The go-rule check and any pinned read are the bench
host's (§6).
**Measured at:** `8f1bcbaa` (`main` at `a70aa22a` plus the switch). `sig_f4_study` built with
`--release`, `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` (the shipped
profile is fat LTO), `--features research-sigf4`, rustc 1.95.0. The stage split (§2) is the same
tree plus `Instant` timers around each part of `interreduce_in_columns`, printed to stderr and not
committed; every other figure is from the binary without them.
**Mode:** development, a direction and not a result. Apple M4 Pro laptop (aarch64), one worker,
unpinned, load average 8–11 from other agents' builds. M37's 128-bit lane read opposite ways on
this laptop and the bench host, so no figure here decides a gate.
**Rows:** M37's development panel at 2³¹ − 1 (`Zp2147483647`), built with
`research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel`, at shipping options
(`--lane --lane-min-reuse 4 --id-terms`).
**Plan:** [`MILESTONE-SPARSE-LANE.md`](../MILESTONE-SPARSE-LANE.md) §2 (consequence 2), §2c, §6
(N's go rule). **Counts:** [`m38-31bit-counts.md`](m38-31bit-counts.md) §5 (#1567): the same
interreduction matrix as grobx's on every row but Eco.

## Outcome

| Question | Answer |
|---|---|
| What is final interreduction made of? | The sweep: 84–93% of the stage on dense MQ and Eco. On Katsura and Chandrasekhar-H it is 36–43%, and building the reduced polynomials (a hash map per element) is 44–47% (§2) |
| Its share of the call | **21.6–23.5% on dense MQ**, 4.9–6.8% on Eco, 3.4–3.5% on Katsura and Chandrasekhar-H (§5) |
| The change | `SigF4Options::interreduction_lane`, off by default: every row of the interreduction matrix in the 31-bit lane, each seed swept in a `LaneWorkspace` (§3) |
| Bit-identical? | Yes. Bases, digests and every interreduction and work counter equal with the switch off and on: unit tests on six families over four 31-bit primes, and every attempt of §5 (§4) |
| Direction read | Interreduction 4.2× faster on MQ-11 and 5.9× on MQ-12, 2.2× on Eco, 1.24× on Katsura, unchanged on Chandrasekhar-H. **The call: 1.21× and 1.25× on dense MQ**, 1.02–1.03× on Eco and Katsura, 1.00× on Chandrasekhar-H (§5) |
| Two-family rule? | **Not on this laptop.** The stage is 10% or more of the call on dense MQ only. Eco is next at 4.9–6.8%. Adoption needs 1.05× on two families, and the second-best family reads 1.03× (§6) |

## 1. What the stage does

`Engine::interreduce_in_columns` (#971) builds the closure, which is every minimal element's row
plus one reducer multiple per divisible column, interned through the run's monomial table. It sorts
the columns, then sweeps each minimal element's tail against the fixed rows in a field
`Workspace`, and builds a `MultivariatePolynomial` from each reduced row (or keeps the row, under
`as_columns`). Before this change, the sweep was the engine's only reduction still on field rows at
2³¹ − 1: batches take the 31-bit lane under #1273's rule.

## 2. Profile: where the stage's time goes

Medians of three runs of each arm, interleaved. "Building" is the closure and the column
sort and remap. "Converting" is the rows into lane form (on only) and the reduced rows out to
polynomials. "Reducing" is the sweep's `reduce` calls. Dead-row frees and setup are under 2% and
are left out.

| Row | Arm | Call | Interreduction | Of the call | Building | Converting in | Reducing | Converting out |
|---|---|--:|--:|--:|--:|--:|--:|--:|
| `mq-full-11-s0` | off | 751 ms | 161.7 ms | 21.8% | 4.1 ms (3%) | — | 141.8 ms (88%) | 15.9 ms (10%) |
| | on | 628 ms | 38.1 ms | 6.1% | 4.1 ms (11%) | 1.6 ms (4%) | 16.7 ms (44%) | 15.2 ms (40%) |
| `mq-full-12-s0` | off | 4,668 ms | 1,097.0 ms | 23.4% | 15.0 ms (1%) | — | 1,024.0 ms (93%) | 58.6 ms (5%) |
| | on | 3,788 ms | 188.9 ms | 5.0% | 15.1 ms (8%) | 7.6 ms (4%) | 107.3 ms (57%) | 57.6 ms (31%) |
| `eco-12` | off | 728 ms | 48.8 ms | 6.8% | 2.9 ms (6%) | — | 40.7 ms (84%) | 4.9 ms (10%) |
| | on | 702 ms | 23.9 ms | 3.4% | 2.9 ms (12%) | 0.9 ms (4%) | 14.5 ms (61%) | 5.0 ms (21%) |
| `eco-13` | off | 4,737 ms | 234.1 ms | 4.9% | 11.7 ms (5%) | — | 196.7 ms (84%) | 24.2 ms (10%) |
| | on | 4,572 ms | 106.9 ms | 2.3% | 11.7 ms (11%) | 3.3 ms (3%) | 65.0 ms (61%) | 24.7 ms (23%) |
| `katsura-12` | off | 1,115 ms | 38.6 ms | 3.5% | 4.8 ms (13%) | — | 16.7 ms (43%) | 17.0 ms (44%) |
| | on | 1,122 ms | 31.5 ms | 2.8% | 5.2 ms (17%) | 2.1 ms (7%) | 6.3 ms (20%) | 17.2 ms (55%) |
| `gen-chandrasekhar-h-12` | off | 2,331 ms | 82.4 ms | 3.6% | 13.5 ms (16%) | — | 29.7 ms (36%) | 39.1 ms (47%) |
| | on | 2,324 ms | 84.6 ms | 3.6% | 13.2 ms (16%) | 5.6 ms (7%) | 23.7 ms (28%) | 39.1 ms (46%) |

Three readings:

1. **On dense MQ and Eco the stage is the sweep**, and the sweep is products: MQ-12's 556 M
   (`m38-31bit-counts.md` §5) at about 1.8 ns each over the field, against about 0.19 ns in the
   lane's dense arm. Building is 1–6% of the stage there.
2. **On Katsura and Chandrasekhar-H the stage is small and half of it is output.**
   `MultivariatePolynomial::from_distinct_terms` builds a hash map per reduced element. It costs
   as much as the sweep, and the lane does not touch it.
3. **Chandrasekhar-H's sweep gains least** (29.7 → 23.7 ms), and its conversion in (5.6 ms) takes
   all of the gain back. Its interreduction rows are sparse, about 8.5 M products over 4,095 rows,
   so a product does not repay the pass into lane form.

## 3. The change

`SigF4Options::interreduction_lane` (public, off by default; `sig_f4_study --interreduction-lane`,
`m34_matrix --interreduction-lane` on the `sig` arm). When it is set and the field has a 31-bit lane
(`F::prime31_lane`, a prime above 46,337 and below 2³¹), `interreduce_in_columns` converts every row
of the closure to a `LaneRow` once the columns are sorted. Each row is stored under the lane
kernel's dense or sparse policy, as a batch's reducer block is. A reducer row's field form is
dropped then. A seed keeps its field row as the sweep's input, and the sweep runs in a
`LaneWorkspace` over the same pivots in the same order, freeing a row's lane form when the sweep
passes its lead, as before. Everything else is untouched: the closure, the column order, the
budget checks (still in field entries) and the output. The diff is `src/grobner/sigf4/interreduce.rs`
and the option in `src/grobner/sigf4/mod.rs`, plus the two examples' flags.

Every entry the lane returns is a field element, and the reduced row is the seed's unique normal
form, so the rows are identical. The lane consults a pivot at exactly the columns that are nonzero
when reached, the field sweep's columns, and charges the same tail length, so
`interreduction_products` is unchanged.

Memory: a seed's entries are held twice (field and lane) until it is swept. A dense lane row holds
a `u32` value for every column of its span, which the kernel's policy fills at least 25%. The live
budget still charges field entries, as #1384 charges a batch's rows.

## 4. Tests

`src/grobner/sigf4/interreduce.rs`:

- `test_interreduction_lane_keeps_the_basis_and_counters`: Katsura-6/7, Eco-7/8, Cyclic-5, Noon-5,
  Reimer-4 and dense quadratics (`dense_blocks`, one 6- or 7-variable block or a 4 + 3 split, three
  seeds), over Mersenne31, BabyBear, KoalaBear and the `u64`-backed 2³¹ − 1. Switch off against on,
  at one worker and on the three-worker parallel cascade: the bases are equal as polynomials and as
  `ColumnBasis` (`sig_f4_columns_reported`), and so are the interreduction's rows, columns,
  nonzeros, peak, products, `coefficient_products` and `reduced_basis_elements`. Interreduction
  stays in columns.
- `test_interreduction_lane_is_ignored_outside_its_range`: GF(32003) and Goldilocks, the same
  comparisons.

Every attempt of §5 has the same `basis_m33` digest and the same counters in both arms.

Run: `cargo test --release --lib grobner::sigf4` (59 passed) and the same with
`--features research-sigf4` (149 passed), thin LTO as above. `cargo fmt --check` and `cargo clippy
--lib --tests --features research-sigf4 --example sig_f4_study --example m34_matrix -- -D warnings`
are clean apart from pre-existing lints in files this change does not touch: `external/process.rs`
(`unused import BTreeMap`, `RssBasis`, `RssPolicy`, `stat_fields` never used, all macOS-only),
`sigf4/carry.rs:88` (`nonminimal_bool`) and `fields/prime_field_{64,128}.rs` (`useless_conversion`),
which the clippy run allowed by name.

## 5. Direction read

One binary, the switch off and on interleaved per row, five repetitions. Medians, with the range in
brackets.

| Row | Off: call | Off: interreduction | Share of the call | On: call | On: interreduction | Interreduction off ÷ on | Call off ÷ on |
|---|--:|--:|--:|--:|--:|--:|--:|
| `mq-full-11-s0` | 752.6 ms (735.2–797.3) | 162.9 ms (159.9–169.9) | 21.6% | 623.0 ms (614.0–664.1) | 38.7 ms (36.6–39.5) | 4.21 | **1.208** |
| `mq-full-12-s0` | 4,684.3 ms (4,626.8–4,966.0) | 1,101.5 ms (1,087.9–1,132.8) | 23.5% | 3,761.9 ms (3,712.7–3,987.6) | 186.5 ms (181.2–194.3) | 5.91 | **1.245** |
| `eco-12` | 713.1 ms (705.8–753.1) | 49.0 ms (48.1–50.1) | 6.8% | 690.2 ms (676.8–737.8) | 22.8 ms (22.4–24.5) | 2.15 | 1.033 |
| `eco-13` | 4,732.8 ms (4,511.0–4,971.9) | 230.6 ms (225.9–240.5) | 4.9% | 4,602.4 ms (4,089.1–4,779.8) | 103.9 ms (96.5–109.8) | 2.22 | 1.028 |
| `katsura-12` | 1,135.3 ms (1,014.7–1,159.8) | 38.6 ms (38.3–39.3) | 3.5% | 1,109.7 ms (1,018.1–1,159.6) | 31.2 ms (29.0–33.7) | 1.24 | 1.023 |
| `gen-chandrasekhar-h-12` | 2,344.8 ms (2,218.1–2,409.9) | 81.3 ms (80.8–82.7) | 3.4% | 2,343.8 ms (2,292.2–2,502.4) | 82.7 ms (79.7–84.1) | 0.98 | 1.000 |

The call ratios on Eco and Katsura are within the noise of the call itself, but their direction
is the stage's, which is tight: the stage saves 127 ms of Eco-13's 4.7 s.

## 6. The go rule, and what the bench host runs

**N's go rule** (plan §6): A's attribution (#1568) shows the stage at 10% or more of the call on two
families and at least twice grobx's seconds for the same stage. On this laptop the stage is
21.6–23.5% of the call on dense MQ and at most 6.8% elsewhere, so **it meets the share on one
family**. #1567 found the matrix the same as grobx's on dense MQ, so the ratio to grobx's seconds
is cost per operation there, and the bench host's reading decides it.

If the bench host confirms one family, the plan's rule records this as a reject, whatever the dense
MQ gain. Adoption also needs 1.05× on two families, and on this laptop the second-best family reads
1.03×. The owner may weigh a 1.2× dense-MQ change differently from the rule, but that would be a
decision, not this note's reading.

**Go-rule check** (the Zeebra side of #1568 for this stage; the grobx side is its `inter` stage in
#1568's records). Build at the branch's commit, then read the stage share with the switch off, and
on for the split, at shipping options:

```sh
export RUSTC_WRAPPER="" CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1571
cargo build -j24 --release --features research-sigf4,external-runners --example m34_matrix --example m33_qualify
B=$CARGO_TARGET_DIR/release/examples
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify $B/m33_qualify --out $CARGO_TARGET_DIR/catalog.json
mkdir -p $CARGO_TARGET_DIR/go
tools/bench-reserve.sh reserve
for r in 1 2 3 4 5; do
  for row in mq-full-11-s0 mq-full-12-s0 eco-12 eco-13 katsura-12 gen-chandrasekhar-h-12; do
    for arm in off on; do
      flag=; [ $arm = on ] && flag=--interreduction-lane
      tools/bench-reserve.sh run zb-1571 8-23 env RUSTC_WRAPPER="" \
        $B/m34_matrix --catalog $CARGO_TARGET_DIR/catalog.json --id $row@m31 --workers 1 \
        --wall-s 300 --engine sig --stages $flag > $CARGO_TARGET_DIR/go/$row.$arm.$r.json
    done
  done
done
tools/bench-reserve.sh release
```

Each record's `interreduction_ns` over its call is the stage's share, which is what the rule reads
(it should match #1568's stage clock for the off arm). The rule passes only if two families reach
10%.

**Pinned read** (only if the go rule passes; plan §6's adoption: 1.05× on two families at
2³¹ − 1, no 64-bit row slower than 1.02×, digests unchanged). One binary, two arms, Z0's instances
and records, nine repetitions:

```sh
python3 research/1571-m38-n-interreduction/manifest.py --binary $B/m34_matrix \
  --commit $(git rev-parse HEAD) --from <Z0 job dir>/manifest.json \
  --agent "$(scripts/agent/zb-claim.sh id)" > $CARGO_TARGET_DIR/manifest.json
tools/bench-job submit $CARGO_TARGET_DIR/manifest.json
tools/bench-reserve.sh reserve
setsid nohup tools/bench-job run <job-id> > /buildcache/bench-jobs/<job-id>.log 2>&1 < /dev/null &
tools/bench-job report <job-id> --baseline sig --bound 1.02
tools/bench-reserve.sh release
```

The manifest's rows are the six above and Noon-9 at 2³¹ − 1 (the adoption rows), the six at
KoalaBear (reported), and the six at 2⁶⁴ − 59 (the guard, where the switch does nothing but the
sweep's code changed shape).

## 7. What is left in the stage

With the switch on, the stage is 2.3–6.1% of the call on every row. Its largest part on dense MQ,
Katsura and Chandrasekhar-H is the polynomial output (31–55% of the stage, 15–58 ms), which no lane
changes. The `as_columns` path (#1342) already skips it, but `f4_signature` does not take that path.
A change there would be a separate N candidate and is not built here.

## 8. Limits

- One worker. The sweep is serial at every worker count, so a team gains the same seconds and a
  larger share.
- One field. BabyBear and KoalaBear take the same lane through their Montgomery form and are covered
  by the tests, not read.
- The split's timers add two `Instant` reads per minimal element; the stage clocks of the two
  binaries agree within 2%.
- A laptop direction. #1488's code-placement sensitivity of the pivot loop and M37's opposite
  128-bit reads are why the bench host decides.
