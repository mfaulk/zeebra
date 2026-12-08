# The work gap to msolve at small primes, by degree (#1352, item 1)

**Verdict:** reference — per-degree work attribution

**Counted at:** library `b486189d` (`main`), unchanged. The harness is this note's PR:
`examples/small_prime_work.rs` (`--release --features research-work`) and
`tools/external/msolve-count.py` with per-round snapshots and a stable sort (§1.2). msolve 0.11.0
from the pinned tarball (SHA-256 `0f32011c…`, as `tools/external/provision.sh` pins it), built by
that script. **Mode: counts only.** Rows, columns, nonzeros, pairs, zero reductions, pivot
applications and coefficient products are deterministic and the same on any machine (§1.2 shows
msolve's needed a fix to be). They were taken on an M4 Pro laptop; no time and no memory figure
appears below. Records: [`research/1352-small-prime-work/`](../../research/1352-small-prime-work/),
every table in full in [`tables.md`](../../research/1352-small-prime-work/tables.md).

This is the laptop stage of #1352: item 1, the per-degree counts. Items 2–4 (stage shares at 1 and
16 workers, products per second, dense MQ timing) need the bench host and are not answered here.
So this note can say how much **work** each engine does and where Zeebra's extra work is. It cannot
yet say whether a family's time gap is mostly work, throughput or scaling.

## Summary

| Question | Answer |
|---|---|
| **Is Zeebra's default route doing more work than msolve?** | On Katsura, Cyclic, Eco and dense MQ, yes: **1.23–1.93×** msolve's coefficient products. On Chandrasekhar-H they are equal (1.00–1.02×). On Noon Zeebra does **less**: 0.80× |
| **Where is the extra work?** | In **forward elimination on matrices of about msolve's size**. Each degree selects the same pairs. Over the run, rows and columns are 0.89–1.08× msolve's (1.19× on `mq-random-10` only, #742's residual). The forward products are 1.14–1.85× |
| **What makes up the forward excess?** | Pivot rows are **1.11–1.63× longer** per application on every family but Chandrasekhar-H. Katsura, Cyclic and MQ also make 1.0–1.3× as many applications (§3) |
| **Is back-substitution still the mechanism?** | **No.** It is 2–7% of Zeebra's products on every row. In #737 it was half of `mq-random-10`'s. #575's reduced batch rows removed it (§3) |
| **What do the existing opt-ins do to the count?** | No opt-in closes the gap on Katsura, Cyclic or MQ. Fewest-terms reducers take **Chandrasekhar-H below msolve (0.73–0.79×)** and **Eco to 1.04–1.07×**. The Faugère–Lachartre order takes Katsura to 1.34–1.37×, and both together take dense MQ to 1.52–1.58×. Cyclic does not move (§4). These are counts, not times |
| **Does the field matter?** | Not to the count. Every row's work ratio at 2³¹ − 1 equals GF(32003)'s to three decimals, and the products differ by less than 10⁻⁴ (§2) |
| **Rows Zeebra does not complete at defaults** | `noon-9` stops on F4's 200,000-column cap and completes with the caps raised tenfold. `noon-10` stops there and again at the 187.5 M live-entry budget. msolve completes it with a largest matrix of 2,228,289 × 2,276,811 (§2). This is #1386's territory |

## 1. How each side was counted

### 1.1 Zeebra

`examples/small_prime_work.rs` runs `f4_reported` with `F4Options::default()` and serial
parallelism, so the work is the shipping conventional route's. `GradedEngine::Conventional` is the
default, and the signature route is opt-in. It runs under `linalg::work::measure`, which records
per batch the degree, pairs, rows, columns, initial nonzeros, rank and zero rows, plus pivot
applications and coefficient products split into forward and backward. Its products follow #737's
convention: one per pivot entry applied, the leading entry included.

### 1.2 msolve, and why its counts depended on the machine

`tools/external/msolve-count.py` (#737) inserts the counters into msolve's exact sparse elimination.
This note adds a snapshot of the running totals at the start of each elimination call. Consecutive
snapshots differ by one round's work, so each round's products split into forward, new-pivot
interreduction and the final reduction, beside the shapes msolve's `-v 2` log prints.

**On macOS the unmodified counting copy did not reproduce #737.** `mq-random-10` at GF(32003) cost
287,498,212 forward products against #737's 280,568,561 on the Linux bench host, and the round-3
matrix was 91 × 188 against 82 × 178. The run is deterministic on each machine and the basis is
byte-identical. The cause is ties. msolve sorts pairs, reducer rows and matrix rows with the C
library's `qsort`/`qsort_r`, which is unstable. Its comparators have ties, and glibc and macOS leave
them in different orders, which changes which reducer rows are built. With every sort replaced by a
stable merge sort, which keeps ties in input order as glibc's merge sort does, the Mac reproduces
#737 **exactly**: 5,344,937 forward applications, 280,568,561 forward products, 2,089 / 644,764
new-pivot, 281 / 93,441 final, and every round's shape. The counting script now always applies
that sort. msolve counts without it are a property of the platform's `qsort`, not of msolve.

### 1.3 The conventions agree

Both engines charge a pivot's leading entry and count only the elimination. On the 7 rows where
both final reductions start from the same basis, they cost the same to the unit on both sides. One
example is `mq-random-10`, 281 / 93,441 as in #737; the rest are in
[`tables.md`](../../research/1352-small-prime-work/tables.md). Where the last batches leave
different tails, the final passes differ. As in #737, every total below **excludes the final
reduction on both sides**. Zero reductions agree on every row to within 5%. msolve reduces
its zero rows in full as Zeebra does, so zero rows are not a mechanism against msolve (against grobx
they are; `m35-gap-profile.md` §5).

## 2. The rows, and the totals

**Rows.** Katsura 9–11, Cyclic 7–8, Eco 10–12, Noon 8–9, Chandrasekhar-H 10–12 (c = 51/50, the
campaign's) and dense random MQ 10–12 (the ladder's seed = n), at GF(32003) and 2³¹ − 1. No
small-prime panel exists yet (#1351 declares one), so these are development rows taken only from
rows already exposed elsewhere. #939's held-out candidates (`m31/katsura-10`, `m31/eco-11`,
`gf32003/mq-random-9`) are not used. M37 declares every 2³¹ − 1 row development and has no
GF(32003) row. **#1351 must count every row here as exposed.** `mq-planted-10` was dropped: it
collapses to a 15-element linear basis in 50 products. The planted dense rows are M35-G's.

| row | basis | rows | cols | fwd apps | products / app | fwd products | Z bwd share | **products** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| katsura-9 | 143 | 1.03× | 1.03× | 1.19× | 1.14× | 1.35× | 4.8% | **1.42×** |
| katsura-10 | 272 | 1.04× | 1.04× | 1.25× | 1.16× | 1.46× | 4.4% | **1.53×** |
| katsura-11 | 537 | 1.08× | 1.07× | 1.30× | 1.23× | 1.59× | 4.0% | **1.66×** |
| cyclic-7 | 209 | 1.03× | 1.01× | 1.20× | 1.20× | 1.44× | 6.5% | **1.51×** |
| cyclic-8 | 372 | 1.04× | 1.03× | 1.22× | 1.31× | 1.60× | 6.8% | **1.69×** |
| eco-10 | 203 | 0.89× | 0.90× | 1.00× | 1.14× | 1.14× | 7.2% | **1.23×** |
| eco-11 | 389 | 0.91× | 0.91× | 0.97× | 1.24× | 1.20× | 7.0% | **1.29×** |
| eco-12 | 743 | 0.89× | 0.89× | 0.98× | 1.29× | 1.26× | 5.8% | **1.34×** |
| mq-random-10 | 247 | 1.19× | 1.19× | 1.30× | 1.42× | 1.85× | 4.3% | **1.93×** |
| mq-random-11 | 825 | 0.96× | 0.96× | 1.00× | 1.63× | 1.63× | 5.3% | **1.72×** |
| mq-random-12 | 820 | 1.05× | 1.05× | 1.14× | 1.45× | 1.66× | 4.2% | **1.73×** |
| chandrasekhar-h-10 | 1,023 | 1.00× | 1.00× | 1.02× | 0.95× | 0.97× | 2.6% | **1.00×** |
| chandrasekhar-h-11 | 2,047 | 1.00× | 1.00× | 1.03× | 0.96× | 0.98× | 2.3% | **1.01×** |
| chandrasekhar-h-12 | 4,095 | 1.00× | 1.00× | 1.03× | 0.97× | 1.00× | 1.9% | **1.02×** |
| noon-8 | 1,338 | 1.05× | 1.04× | 0.69× | 1.11× | 0.76× | 4.8% | **0.80×** |
| noon-9 † | 3,682 | 1.05× | 1.04× | 0.69× | 1.11× | 0.77× | 4.0% | **0.80×** |

GF(32003). Ratios are Zeebra / msolve; "fwd apps × products / app = fwd products". † is counted
with F4's row and column caps raised tenfold: the default stops on 200,000 columns. **At 2³¹ − 1
every ratio is the same to three decimals** (14 rows; `katsura-10` and `eco-11` are the held-out
pair there), as #737 found for `mq-random-10`.

`mq-random-10` is 1.93× here and was 4.14× in #737 and 1.88–1.91× in M33's #972 (538 M against
281 M). #575 made that change, and nothing since has moved the count.

`noon-10` does not complete on Zeebra's conventional route. The default stops on 200,000 columns.
With the caps raised tenfold it stops on the 187.5 M live-entry budget. msolve completes it; its
largest matrix is 2,228,289 × 2,276,811, more rows than even the raised cap.

## 3. Where the extra work is: the same matrix, eliminated more expensively

The per-degree tables
([`tables.md`](../../research/1352-small-prime-work/tables.md), one per row and field) show the
same thing on every row where Zeebra is behind. Take `katsura-11` at degree 8. The pairs are equal
(1,106), and rows, columns and initial nonzeros are within 15%, 15% and 4%. The forward products are
1,459.6 M against 842.8 M. `mq-random-12` at degree 8 is the same: 170,153 × 172,608 against
162,088 × 164,558, initial nonzeros within 2%, and forward products 23.98 G against 13.94 G.
Symbolic preprocessing gives Zeebra a matrix of about msolve's size. Elimination then costs
1.4–1.9× as much on it.

The forward products split into two factors:

- **Pivot rows are longer**, 1.11–1.63× products per application. This is the larger factor on
  Eco and dense MQ. On Katsura the application count is slightly larger, and on Cyclic the two
  are comparable. msolve reduces each pair row
  **completely** against every pivot known at the time, reducers and new pivots alike, before
  it becomes a pivot (`exact_sparse_reduced_echelon_form_ff_16`, read as a reference). So a new
  pivot has no entries in pivot columns. Zeebra's default `BatchOrder::Forward` head-reduces, and
  its documentation states the consequence: "a pair row that becomes a pivot keeps its entries in
  reducer columns right of its lead, and every later row it reduces inherits them".
- **More applications**, 1.0–1.3×. These are the same inherited entries being cleared again, plus
  any difference in pivot choice. The counts do not separate the two.

**Back-substitution is no longer a mechanism.** It is 2–7% of Zeebra's batch products on every row.
#737 measured 580 M of `mq-random-10`'s 1,165 M (49.8%). Today it is 23.6 M of 541.8 M, still 36×
msolve's 0.64 M, but at a ceiling of 4.2% of the row.

## 4. What the existing opt-ins do to the count (GF(32003))

| row | default | FL order | fewest terms | both | best: apps / products per app |
|---|---:|---:|---:|---:|---|
| katsura-9 | 1.42× | **1.34×** | 1.40× | 1.42× | FL: 1.10× / 1.20× |
| katsura-10 | 1.53× | **1.35×** | 1.51× | 1.46× | FL: 1.09× / 1.23× |
| katsura-11 | 1.66× | **1.37×** | 1.62× | 1.49× | FL: 1.09× / 1.25× |
| cyclic-7 | 1.51× | **1.47×** | 1.49× | 1.48× | FL: 1.24× / 1.17× |
| cyclic-8 | 1.69× | 1.74× | **1.67×** | 1.74× | fewest: 1.31× / 1.21× |
| eco-10 | 1.23× | 1.28× | **1.07×** | 1.16× | fewest: 1.12× / 0.89× |
| eco-11 | 1.29× | 1.23× | **1.04×** | 1.05× | fewest: 1.07× / 0.90× |
| eco-12 | 1.34× | 1.40× | **1.04×** | 1.12× | fewest: 1.07× / 0.91× |
| mq-random-10 | 1.93× | 1.64× | 1.77× | **1.57×** | both: 1.44× / 1.09× |
| mq-random-11 | 1.72× | 1.63× | 1.71× | **1.58×** | both: 1.51× / 1.04× |
| mq-random-12 | 1.73× | 1.57× | 1.68× | **1.52×** | both: 1.58× / 0.96× |
| chandrasekhar-h-10 | 1.00× | 1.05× | **0.79×** | 0.85× | fewest: 0.93× / 0.82× |
| chandrasekhar-h-11 | 1.01× | 1.05× | **0.76×** | 0.81× | fewest: 0.92× / 0.81× |
| chandrasekhar-h-12 | 1.02× | 1.06× | **0.73×** | 0.78× | fewest: 0.89× / 0.80× |
| noon-8 | 0.80× | 0.83× | **0.78×** | 0.81× | fewest: 0.67× / 1.11× |
| noon-9 † | 0.80× | **0.79×** | 0.79× | 0.79× | both: 0.63× / 1.25× |

Batch products, Zeebra / msolve. FL is `BatchOrder::FaugereLachartre`, fewest terms is
`ReducerSelection::FewestTerms`, and "both" is #997's deferred candidate W. Every arm gives the
default's basis. At 2³¹ − 1 the counts equal these (§2), so the arms were not re-counted there.

- **The FL order confirms the inherited-tail mechanism in part.** It sweeps pair rows against the
  whole reducer block before they meet each other, so a pivot carries no reducer-column entries.
  On Katsura and MQ, products per application fall, the total falls by up to 0.29×, and
  back-substitution drops below 1% everywhere. It leaves **1.17–1.27× longer rows** on Katsura and
  Cyclic. FL's second pass eliminates the pair block head-first as well, so the same
  mechanism inside D′ is the natural suspect. These counts are consistent with that and do not
  prove it.
- **Fewest-terms reducers change the matrix, not the elimination.** Where the sparsest divisor
  differs from the first, rows are shorter (0.80–0.91× msolve's per application on Eco and
  Chandrasekhar-H). msolve takes the first divisor it finds, so this is a lever msolve does not
  pull.
- **Cyclic does not move** under any arm. Its gap, 1.47–1.74×, is the one these counts leave
  unexplained.

None of these is a time. `FewestTerms` has been rejected as a default twice on time: it regresses
25–30% under grlex and 100–230% under lex (`pair-scheduling.md`), and #997 found it 11–19% slower
on Cyclic-8 at 4 and 16 workers (`m34-selection-findings.md`). M33's #972 recorded fewest terms +
FL on MQ10 as a Gate A candidate. Whether a lower count is worth its cost per product is item 3's
question, on the bench host. An order- and family-specific rule, Eco and Chandrasekhar-H under
grevlex, is the shape those rejections leave open.

## 5. Mechanisms, ranked by counted ceiling

A ceiling is the share of Zeebra's batch products the mechanism's whole target accounts for:
what would go if it vanished at no cost. It is a count, not a predicted speedup.

| # | Mechanism | Ceiling (share of Zeebra's batch products) | What exists today | Issue |
|---:|---|---|---|---|
| 1 | **Forward elimination on the same matrix**: inherited pivot-column entries (longer rows, more applications) | Forward excess over msolve: **25–36%** on Katsura, **29–35%** on Cyclic, **37–44%** on dense MQ, 11–20% on Eco; none on Chandrasekhar-H or Noon | FL order recovers 6–18% of Katsura's products and 5–15% of dense MQ's (8–19% with fewest terms added), and nothing on Cyclic. A complete reduction against discovered pivots, as msolve does, is not implemented | new (§6) |
| 2 | **Reducer choice** (fewest terms) | Measured, not a ceiling: **13–22%** of Eco's products, **20–28%** of Chandrasekhar-H's (to 0.73–0.79× msolve); 1–8% on Katsura and MQ, 1% on Cyclic | `ReducerSelection::FewestTerms`, opt-in; #997 | #997 |
| 3 | **Back-substitution** | 2–7% on every row (4–7% where Zeebra is behind) (Zeebra's backward minus msolve's new-pivot interreduction) | FL order takes it below 1%; reduced batch rows (#575) took it from 50% | — |
| 4 | **Symbolic preprocessing** (matrix size) | Within 0.89–1.08× of msolve's rows on every row but `mq-random-10` (1.19×, #742's explained residual). On Eco Zeebra's matrices are **smaller** | — | #742 |
| — | Zero reductions | Not a gap to msolve: equal counts, both reduced in full | — | #1184 (against grobx) |
| — | **Signature route** | Not counted here. M33 counted 0.07× msolve's products on Katsura-11 / 2³¹ − 1 (#972). Whether its dispatch reaches these rows at small primes is item 2's | `GradedEngine::Adaptive`, opt-in | #1249, #1354 |

## 6. Reading for #1358, and what is still open

- **Against msolve at small primes, the work gap is elimination strategy, not matrix size,
  back-substitution or zero rows.** On dense MQ, Katsura and Cyclic it is 1.4–1.9× msolve's work,
  so a kernel that reached msolve's cost per product would still leave that ratio. #1352 asked
  whether the next effort goes to kernels (#1196, #1193) or to doing less work. On these counts, the
  first lever on these three families is doing less work in forward elimination. On Eco and
  Chandrasekhar-H the work is already near or below msolve's with an existing opt-in, so their time
  gap, whatever item 3 finds it to be, is throughput or scaling.
- **Follow-up to file:** complete reduction of pair rows against discovered pivots in the forward
  pass, counted against msolve on Katsura, Cyclic and MQ. The ceiling is mechanism 1's. Counted
  in #1558 ([`complete-forward-reduction.md`](complete-forward-reduction.md)), and the result is
  negative: it does not clear the FL order. The longer rows come from pivot choice instead, and
  `promote_first` (#1423) takes dense MQ, Katsura and Cyclic to 1.17–1.37× msolve's products.
- **Still open in #1352, on the bench host:** stage shares at 1 and 16 workers, products per
  second for each engine at each field, and the dense MQ timing. Until then, no family is labelled
  work, throughput or scaling.

## 7. Reproducing

```sh
export CARGO_TARGET_DIR=<private target dir> RUSTC_WRAPPER=""
cargo build --release --features research-work --example small_prime_work
# msolve 0.11.0 source, configured against the machine's GMP/MPFR/FLINT, then:
python3 -I tools/external/msolve-count.py <msolve-0.11.0 source> <fresh dir>
python3 research/1352-small-prime-work/counts.py run --example $CARGO_TARGET_DIR/release/examples/small_prime_work \
    --msolve <fresh dir>/msolve --field gf32003 --row katsura-9 ...   # and --field m31
python3 research/1352-small-prime-work/counts.py arms --example ... --field gf32003
python3 research/1352-small-prime-work/counts.py table > research/1352-small-prime-work/tables.md
```

`run` checks that the two engines' reduced bases have the same size, and writes one record per row
and field. `counts.py table` regenerates `tables.md` from the records alone, and CI's research job
diffs the two.
