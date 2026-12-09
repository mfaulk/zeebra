# A per-row sketch zero test in the signature engine: counted, and the go rule is met (#1184 item 2)

**Verdict:** superseded by [the row zero-test prototype's timing decision](m37-row-zero-test.md) for the original build. The count still supports the lane follow-up.

**Status:** M37 package E, the count, 2026-12-02. **Go, on counts: the rule is met on four of five
families at both primes.** A sketch kept in the annihilator of each row's own pivot set rules every
zero row for 2–9% of the call's elimination products. The net is 33–74% of those products on Eco,
Katsura, Chandrasekhar-H and dense MQ. Noon-9 loses on every batch and needs a gate (§6). A go
earns a prototype and a pinned read; no time has been measured (§8).

**Measured at:** `8c1c0e95` (tag `measured/1184-row-zero-test`): `main` at `c0635946` plus this
note's instrument (`src/grobner/sigf4/row_sketch.rs`, feature `research-run-test`).
`examples/sig_f4_study.rs` built with `--release --features research-run-test,external-runners`
(Thin LTO, 16 codegen units), rustc 1.99.1.

**Mode:** deterministic counts only. One worker, serial cascade, lanes off, unpinned, no
reservation. No clock or memory figure is reported; every "wall bound" is arithmetic on products.

**Records:** [`research/1184-row-zero-test/`](../../research/1184-row-zero-test/README.md).
**Follows:** [`run-test-census.md`](run-test-census.md) (#1296) and
[`cross-reducer-run-test.md`](cross-reducer-run-test.md) (#1319), which rejected run tests;
[`false-zero-bound.md`](false-zero-bound.md) §8, which names the dual sketch as sound and uncosted.
**Plan:** [`MILESTONE-PRIME-FIELD-THROUGHPUT.md`](../MILESTONE-PRIME-FIELD-THROUGHPUT.md) §4, package E.

## 1. Findings

1. **The test rules every zero row and nothing else.** On all 14 rows the sketch ruled exactly the
   rows the engine reduced to zero: 273 to 4,017 a row, no false zero and no missed zero, at
   `s = 1` and at `s = 2`. The split of products agrees with the engine's own counters on every
   row and with #1296's records on the eight rows the two share.
2. **It costs one pass over the batch, not one per run.** A sketch vector costs 1.9–4.3% of the
   call's elimination products on the four families that pass: 0.5–2.6% recomputing each pivot's
   column once, 0.0–3.3% pushing later changes on, 0.1–0.4% for the tests themselves.
3. **The rule is met with room.** At the `s` each field needs, the net is 33–36% on Katsura-12,
   42–47% on dense MQ 11 and 12, 49–54% on Eco-12/13 and 71–74% on Chandrasekhar-H 12. The rule
   asked for 15% on two families.
4. **Admissibility is met by construction, and it is what the cost pays for.** The sketch
   annihilates the pivot set the engine would offer that row, so a pass says the engine's own
   reduction ends zero. Following that set as it changes is the "push" column: at most 3.3%.
5. **Noon-9 loses.** Its matrices are used about once: the pivots' entries are 73% of its
   products and zero rows hold 4%. The sketch costs 61–85% a vector there. A gate that reads the
   batch before keeps it off every Noon-9 batch and gives up 0–4 points elsewhere (§6).
6. **A reducers-only sketch is not enough.** Zero rows that no earlier target's element reduced
   hold 0.0–2.9% of the zero-row products outside Noon. The elements of the batch have to be in
   the sketch, so the test is sequential within a batch.

## 2. The test

One batch, in the serial cascade's order. The batch has a block of monic reducer rows, at most one
leading at each column, and targets reduced in increasing signature (promoted reducer rows, #961,
among them).

**The pivot set.** For a row of signature `t`, the engine offers at column `c`:

- the reducer leading at `c`, if its signature is strictly below `t`; otherwise
- the element an earlier target of the batch left with lead `c`, if there is one.

Call that set `P_t`. It has one pivot a column, each monic with its tail to the right, and the
engine reduces every column of the row that has a pivot. So **the row reduces to zero exactly when
it lies in `span(P_t)`**. This is the signature constraint in linear-algebra form: `P_t` is not
"all pivots", and it is not monotone as a set. When a reducer's signature is passed, it takes its
column from the element that held it, and that element leaves `P_t`.

**The sketch.** A vector `w` over the batch's columns with `⟨w, q⟩ = 0` for every `q ∈ P_t`:

- on a column with no pivot, `w[c]` is a uniform draw `ρ[c]`, made once a batch;
- on a pivot column, `w[c] = −⟨tail of the pivot at c, w⟩`, computed from the last column back.

The row is ruled zero when `⟨w_i, row⟩ = 0` for each of `s` independent sketches. That is
`s · nnz(row)` products on the row as built, before any reduction, whatever the run length.

**Updates.** `P_t` changes between two rows in two ways: reducers whose signatures the new row has
passed enter, each possibly replacing an element; and the previous row, if it became an element,
enters at its lead. Each change recomputes `w` at that one column, and the difference then reaches
every pivot with an entry in that column, and through them further left. Two schedules were
counted:

- **Eager.** The change is pushed at once, rightmost column first, one product for each pivot
  entry in a changed column. It needs the pivots' entries indexed by column.
- **Lazy.** A changed column marks every pivot that reaches it stale; a row's test recomputes only
  the stale pivots its support reaches, each in full.

**Soundness.** `w` never changes on a column without a pivot, and a column that gains a pivot keeps
one, so `w` restricted to the free columns of `P_t` is the original
uniform `ρ`. The map from those values to `w` is a linear bijection onto `Ann(span(P_t))`. So `w`
is uniform on that annihilator, and a row outside `span(P_t)` passes one sketch with probability
exactly `1/p` (`false-zero-bound.md` §8). A row inside always passes. Until its first false pass
the run is the exact run (Lemma 2 there), each row's `(row, P_t)` is fixed by the input, and
Theorem 3 needs only each test's marginal, so one `ρ` a batch serves every row of it. Every
nonzero row is a test that can err, so the count that enters the bound is the call's nonzero rows:
767 to 4,095 here, inside the 46,000 that `s = 2` covers at 2³¹ − 1 and the 92,000 that `s = 1`
covers at a 64-bit prime, for `δ = 2⁻³¹`.

This settles the question #1296 §4 and #1319 left open for run tests. Those tests had to choose one
pivot set for a group of rows, and a set that is right for the first row is wrong for a later one.
A sketch is per row, so it uses each row's own set.

**What is not established** is in §8: nothing here says what a false zero does beyond what
`false-zero-bound.md` §5 already says, and the output check stays the backstop.

## 3. The go rule

Posted on #1184 before any row was counted:

> At the `s` the field needs for a 2⁻³¹ test (`s = 2` at 2³¹ − 1, `s = 1` at 2⁶⁴ − 59), the cheaper
> schedule nets at least 15% of the call's elimination products on every counted row of two of the
> five families (Eco, Katsura, Chandrasekhar-H, dense MQ, Noon), at either prime, with no false zero
> and no missed zero in any record. A pass earns a prototype and a pinned read, since a sketch
> product is a scattered read and not a kernel product. A failed rule is a reject.

## 4. Results

From [`tables.md`](../../research/1184-row-zero-test/tables.md). Shares are of the row's
elimination products (`coefficient_products`), which are the same at both primes: the computation
is the same and only `s` differs. "Cost" is the sketch's updates plus its tests; the eager schedule
is the cheaper one on every row but Noon-9.

| Row | Elimination products (M) | On zero rows (a) | Saved (b) | Cost, s = 1 (c) | Cost, s = 2 (c) | Net at 2⁶⁴ − 59, s = 1 (d) | Net at 2³¹ − 1, s = 2 (d) | Product bound on wall |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Eco-12 | 585.6 | 55.3% | 55.3% | 3.3% | 6.5% | +52.0% | +48.7% | 2.08× / 1.95× |
| Eco-13 | 4,320.1 | 55.9% | 55.9% | 1.9% | 3.9% | +54.0% | +52.1% | 2.17× / 2.09× |
| Katsura-12 | 1,460.1 | 39.1% | 39.1% | 3.1% | 6.2% | +36.0% | +32.9% | 1.56× / 1.49× |
| Chandrasekhar-H 12 | 1,489.6 | 76.9% | 76.9% | 3.0% | 6.0% | +73.9% | +70.9% | 3.82× / 3.43× |
| Dense MQ 11 (`mq-full-11-s0`) | 1,744.9 | 51.5% | 51.5% | 4.3% | 8.6% | +47.2% | +42.9% | 1.89× / 1.75× |
| Dense MQ 12 (`mq-full-12-s0`) | 12,269.9 | 49.9% | 49.9% | 3.8% | 7.5% | +46.2% | +42.4% | 1.86× / 1.74× |
| Noon-9 | 17.4 | 4.0% | 4.0% | 60.8% | 121.5% | −56.7% | −117.5% | none |

- **(a)** reproduces the existing split: `products_on_zero_rows` of the engine on all 14 rows, and
  #1296's elimination and zero-row totals on Eco-12/13, Katsura-12 and Chandrasekhar-H 12 at both
  primes. No row has a singular row.
- **(b)** is every zero row: the test is exact on these runs.
- **The bound** is `1/(1 − net)`, at 2⁶⁴ − 59 then 2³¹ − 1. It assumes elimination is the whole
  call and a sketch product costs what a kernel product costs. Elimination was 51–84% of wall on
  M35's rows (`run-test-census.md` §6), so a 46% net is nearer 1.3–1.6× than 1.86×.

Where one sketch vector's cost goes, eager schedule:

| Row | Pivots followed (replaced) | Recompute | Push | Tests | Total | Lazy total |
|---|---:|---:|---:|---:|---:|---:|
| Eco-12 | 67,786 (394) | 2.4% | 0.7% | 0.2% | 3.3% | 4.0% |
| Eco-13 | 160,859 (775) | 1.4% | 0.5% | 0.1% | 1.9% | 2.2% |
| Katsura-12 | 36,645 (26) | 1.6% | 1.4% | 0.1% | 3.1% | 3.3% |
| Chandrasekhar-H 12 | 74,096 (0) | 2.6% | 0.0% | 0.4% | 3.0% | 4.2% |
| Dense MQ 11 | 12,280 (0) | 0.9% | 3.3% | 0.1% | 4.3% | 19.7% |
| Dense MQ 12 | 24,135 (0) | 0.5% | 3.2% | 0.1% | 3.8% | 19.2% |
| Noon-9 | 374,318 (54) | 73.0% | 0.3% | 11.7% | 84.9% | 60.8% |

"Recompute" equals the pivots' entries to within 0.2 points: each pivot's column is computed about
once. The lazy schedule loses on dense MQ because a stale pivot is recomputed whole where the eager
one pays one product an entry.

## 5. Why this is cheap where the run test was not

The run test (#1296) spends a reduction on a random combination of rows, and needs a group of rows
sharing one pivot set to spread that reduction over. Zeebra's groups are one row long half to three
quarters of the time, so the reduction is spent to save one row.

The sketch moves the work to the pivots. Computing `w` is one back-substitution over the batch's
pivot rows, about one product an entry, and these rows spend 39 to 199 products for each pivot entry in
elimination. After that a row costs its own entries. A change to the pivot set costs the entries in
the columns it reaches, and that turned out small: 774 to 5,450 updates a row, for 0.0–3.3% of the
products in all.

## 6. Noon-9, and a gate

Noon-9's batches spend 1.4 products for each pivot entry, so the back-substitution alone costs
what the elimination does. No batch of it nets a saving. From the per-batch records, eager schedule
at the field's `s`:

| Row | Batches | Net, every batch | Gated: batches sketched | Net, gated | Net, oracle |
|---|---:|---:|---:|---:|---:|
| Eco-12 | 25 | +52.0% / +48.7% | 17 | +48.0% / +45.5% | +52.6% / +50.1% |
| Eco-13 | 27 | +54.0% / +52.1% | 19 | +52.1% / +50.5% | +54.2% / +52.5% |
| Katsura-12 | 12 | +36.0% / +32.9% | 9 | +36.0% / +32.9% | +36.1% / +33.1% |
| Chandrasekhar-H 12 | 13 | +73.9% / +70.9% | 10 | +73.9% / +70.9% | +73.9% / +71.2% |
| Dense MQ 11 | 11 | +47.2% / +42.9% | 10 | +47.2% / +42.9% | +47.2% / +43.0% |
| Dense MQ 12 | 12 | +46.2% / +42.4% | 11 | +46.2% / +42.4% | +46.2% / +42.4% |
| Noon-9 | 17 | −80.9% / −165.8% | 0 | 0.0% | 0.0% |

Figures are at 2⁶⁴ − 59 then 2³¹ − 1. "Gated" sketches a batch when the batch before it spent at
least 2 products for each entry of its pivots and rows, and never the first batch; "oracle" sketches
exactly the batches that net a saving. The gate is the reuse rule the lanes already use
(`SigF4Options::prime31_lane_min_reuse`), read from counters the engine keeps. The threshold 2 was
picked after seeing these rows, so it is an existence result, not a tuned rule.

## 7. Verdict

**Go.** The rule is met on Eco, Katsura, Chandrasekhar-H and dense MQ at both primes, with no false
zero and no missed zero. The smallest passing net is 32.9% (Katsura-12 at 2³¹ − 1, `s = 2`).

The margin survives the two costs the count leaves out of the net. Charging every indexed pivot
entry as one more product takes 0.5–2.6 points. Adding #1296's one-combination output check, the
backstop a Monte Carlo mode would run, takes 1.3–19.3% of elimination (its figures, at `a4efbfb6`,
for Eco, Katsura and Chandrasekhar-H 12, with MQ11's 1.3% for dense MQ). The smallest net is then
about 26% on Katsura-12 and about 49% on Chandrasekhar-H 12.

What the go earns is the prototype #1184 item 2 describes, opt-in and labelled as Monte Carlo, and
a pinned read of it against the exact engine. It does not change a default.

## 8. Unproven, and not counted

- **No time.** Products stand in for time. A sketch product is a read of `w` at a pivot's column
  indices and the push is a walk of a column index, neither of which is the reduction kernel's
  access pattern. The lanes change the kernel's cost per product at both primes (#1183, #1408) and
  not the sketch's.
- **The column index.** The eager push needs the pivots' entries by column: one `(row, position)`
  pair for each entry, 0.5–2.6% of the elimination products in count and about 8 bytes an entry in
  memory, next to rows of 12–16 bytes an entry. Its build is not in the net (§7 prices it) and its
  bytes are not measured. M's gate reads the library's peak.
- **More than one worker.** The test needs the elements of earlier rows of the batch, so it is
  sequential within a batch. The parallel cascade reduces every target by the reducers first
  (`claim.rs`, phase A); a sketch there could save only what follows that pass. How a zero row's
  products split between the two was not counted.
- **Singular rows.** A singular row is not zero and the test does not rule it. None occurred on
  these rows.
- **What a false zero does.** Unchanged from `false-zero-bound.md` §5–§7: it inserts a syzygy
  signature and can silently remove work, and the output check is what catches it. This count made
  no false zero to observe.
- **Schedules not counted.** A hybrid that pushes single entries lazily, and any schedule that
  avoids the column index. The eager figure is an upper bound on the best schedule, not the best.
- **The gate** was fitted to seven rows after the fact (§6). Noon-10 and the untouched panel rows
  were not run.
- **Rows.** Seven rows of five families, at the sizes named; Eco-14, Katsura-13 and
  Chandrasekhar-H 13/14 were not run. The shares moved little between the two sizes of Eco and of
  dense MQ.

## Reproduce

```sh
export CARGO_TARGET_DIR=... RUSTC_WRAPPER="" TMPDIR=$CARGO_TARGET_DIR/tmp   # see CLAUDE.md
cargo build --release -j24 --features research-run-test,external-runners --example sig_f4_study
B=$CARGO_TARGET_DIR/release/examples; IN=<the M37 scoreboard's input tree>
python3 research/1184-row-zero-test/run.py --study $B/sig_f4_study --inputs $IN --out "$TMPDIR/runs.jsonl"
python3 research/1184-row-zero-test/assemble.py "$TMPDIR/runs.jsonl" | gzip -n -9 \
  > research/1184-row-zero-test/runs.jsonl.gz
python3 research/1184-row-zero-test/summarize.py > research/1184-row-zero-test/tables.md
```
