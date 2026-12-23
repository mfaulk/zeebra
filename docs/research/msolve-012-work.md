# msolve 0.12.0's work against 0.11.0's and Zeebra's, in three arms (#2257)

**Verdict:** reference. msolve 0.12.0's default run does 0.07–0.33× of 0.11.0's coefficient products on 13 of 16 rows, and all of that is its new signature-based F4. Neither the row cache nor the linear substitution reopens: the cache saves no product by construction, and the two linear mechanisms move the total by at most 1.6%.

**Measured at:** Zeebra `7249f332` (`main`), library unchanged. msolve 0.12.0 at tag `v0.12.0`
(commit `ee8e27aa`, GitHub tag archive SHA-256 `79785757…a50375`) and msolve 0.11.0 from the
pinned tarball (SHA-256 `0f32011c…`), each as a private counting copy made by
`tools/external/msolve-count.py` at this note's PR. Zeebra's side is
`examples/small_prime_work.rs` (`--release --features research-work`) and
`examples/sig_f4_study.rs` (`--release --features research-sigf4`). Taken on the bench host
(Threadripper PRO 5995WX), one thread per run, 2026-12-23. **Mode: counts only.** Every figure
in a table is a count, deterministic and the same on any machine (§1). The one time quoted, in
§5, is a development figure and is labelled there. Records:
[`research/2257-msolve-012-work/`](../../research/2257-msolve-012-work/README.md), every table
in full in [`tables.md`](../../research/2257-msolve-012-work/tables.md).

**Related:** the source reading is [`msolve-implementation.md`](msolve-implementation.md) §7.
The 0.11.0 counts this redoes are [`msolve-small-prime-work.md`](msolve-small-prime-work.md)
(#1352). The hand-over rule is #2258's, and the pin bump is #2256's: this note built its own
0.12.0 and does not touch the pin.

## Summary

| Question | Answer |
|---|---|
| Does 0.12.0's plain F4 do less work than 0.11.0's? | On three families: 0.69–0.85× on Eco, Chandrasekhar-H and Noon. On Katsura, dense MQ and Cyclic it is 0.95–1.05×. |
| Does 0.12.0's default? | 0.07–0.33× on 13 of 16 rows, where the signature run finishes or hands over late. 1.01–1.13× on Cyclic-7, Cyclic-8 and MQ-12, where it hands over early. |
| Where is Zeebra? | Conventional F4, the engine #1352 counted, does 5.2–20× of 0.12.0's default products on those 13 rows. Zeebra's signature engine does 0.47–0.91× of them on Katsura, Eco, Noon and MQ-10/11, 1.02× on Chandrasekhar-H, and 0.29–0.54× on the three early hand-overs. |
| Row cache | No-go. It stores term positions of unreduced multiples and saves no product. It is the reuse #1419 and #1075 already counted, not the store #2149 rejected. |
| Linear substitution | No-go. The input rule is the one #1421 counted, and it replaces no generator on 14 of 16 rows. The tail rewrite is new and is worth at most 1.6% of a plain F4 run. |
| Issues filed | None. The lever is the signature route and its hand-over, which is #2258. The Cyclic dispatch is #1249. |

## 1. What was counted

**Rows.** The 16 rows of #1352 at GF(32003), and 14 of them at 2³¹ − 1 (Katsura-10 and Eco-11
are held out there, as they were). Every arm's reduced basis has the same size on every row.

**Arms.** Each row is run five ways, all `-t 1 -g 2 -v 2`:

| Arm | What |
|---|---|
| 0.11.0 | the pinned release |
| 0.12.0 F4 | `--signature-f4 0` |
| 0.12.0 default | no flag: the signature run first where it applies |
| F4, no linear | the F4 arm with both linear mechanisms skipped (§4) |
| default, no linear | the default arm with both skipped |

Beside them: Zeebra's default conventional F4 at one worker ("Z", as in #1352), Zeebra's
signature engine forced on the row ("Z sig", `--engine sigf4`), and the route `f4_signature`'s
dispatch takes ("entry").

**The convention is #1352's.** One coefficient product per entry of a pivot applied to a row,
lead included. Totals leave out the final reduction of the basis and include 0.12.0's echelon
form of the input. Z sig is its batch products without its final interreduction.

**What the port had to add.** 0.11.0 has one elimination. 0.12.0 has several
(`msolve-implementation.md` §7.5, §7.6), and each is counted in the same unit:

- a sparse pivot applied to one row, to a heap of columns, or to a group of interleaved rows:
  the pivot's length, once per row of the group that it changes;
- a dense pivot: its span, reported again as `dense_products`;
- a signature round: msolve's own count, `nsubs`, which adds a pivot's length per row it is
  applied to. It is the figure msolve's hand-over tests read, and it is taken as printed.

**Determinism.** The counting copy keeps #1352's stable sort. A row run twice gives
byte-identical records. The 0.11.0 arm reproduces #1352's totals to the digit (Katsura-9:
38,909,830), and so do Zeebra's ratios.

**The field does not matter.** Every ratio below is the same at GF(32003) and 2³¹ − 1 to the
digits shown. The tables print GF(32003).

**Limits.**
- The 0.12.0 copy was configured without `-march=native`, so it has msolve's SSE2 kernels. Row
  group width does not change a count. The AVX-512-only dense pivot (`add_dense_pivot`) is not
  exercised, and with it a few sparse pivots would be counted by span instead of length.
- Chandrasekhar-H has no Z sig at GF(32003): the catalog that `sig_f4_study` reads has the row
  at 2³¹ − 1 only.
- The F4 arm is the whole of 0.12.0's F4 against the whole of 0.11.0's. Only the linear
  mechanisms have a switch of their own. The reducer rule, the degree split and the dense route
  are not separated from each other.

## 2. Totals

Products as a ratio to msolve 0.11.0's. Route: S is the signature run to the end, S→F4 a
hand-over with msolve's stated reason and the signature rounds done before it.

| row | 0.11.0 products | 0.12.0 F4 | 0.12.0 default | route | Z | Z sig | Z sig / 0.12.0 default |
|---|---:|---:|---:|---|---:|---:|---:|
| katsura-9 | 38,909,830 | 0.99× | 0.13× | S | 1.42× | 0.10× | 0.75× |
| katsura-10 | 318,961,106 | 1.01× | 0.11× | S | 1.53× | 0.08× | 0.76× |
| katsura-11 | 2,743,758,800 | 1.01× | 0.08× | S | 1.66× | 0.07× | 0.88× |
| cyclic-7 | 62,035,713 | 1.03× | 1.01× | S→F4 (early round, after 10) | 1.51× | 0.29× | 0.29× |
| cyclic-8 | 1,737,934,406 | 1.05× | 1.13× | S→F4 (large round, after 10) | 1.69× | 0.61× | 0.54× |
| eco-10 | 57,483,620 | 0.85× | 0.20× | S | 1.23× | 0.17× | 0.82× |
| eco-11 | 512,058,641 | 0.80× | 0.17× | S | 1.29× | 0.15× | 0.84× |
| eco-12 | 4,422,777,278 | 0.75× | 0.16× | S | 1.34× | 0.13× | 0.84× |
| mq-random-10 | 281,213,325 | 0.98× | 0.32× | S | 1.93× | 0.29× | 0.91× |
| mq-random-11 | 25,663,871,378 | 0.95× | 0.33× | S→F4 (gap round, after 9) | 1.72× | 0.28× | 0.83× |
| mq-random-12 | 20,022,895,097 | 0.98× | 1.05× | S→F4 (work, after 7) | 1.73× | 0.31× | 0.29× |
| chandrasekhar-h-10 | 442,498,003 | 0.81× | 0.11× | S | 1.00× | 0.11× ‡ | 1.02× ‡ |
| chandrasekhar-h-11 | 2,785,184,219 | 0.78× | 0.10× | S | 1.01× | 0.10× ‡ | 1.02× ‡ |
| chandrasekhar-h-12 | 17,514,693,208 | 0.74× | 0.08× | S | 1.02× | 0.09× ‡ | 1.02× ‡ |
| noon-8 | 64,966,201 | 0.70× | 0.08× | S | 0.80× | 0.04× | 0.50× |
| noon-9 † | 559,970,899 | 0.69× | 0.07× | S | 0.80× | 0.03× | 0.47× |

† Zeebra's conventional F4 counted with its row and column caps raised tenfold, as in #1352.
‡ At 2³¹ − 1.

**The F4 arm.** Three families lose 15–31% of 0.11.0's products and three do not move. The
three that move are the ones where Zeebra's `ReducerSelection::FewestTerms` moved too
(`msolve-small-prime-work.md` §4): against 0.11.0 it counted 0.73–0.79× on Chandrasekhar-H,
where 0.12.0's F4 is 0.74–0.81×. On Eco it reached 1.04–1.07× where 0.12.0's F4 reaches
0.75–0.85×, and on Noon 0.78× against 0.69–0.70×.

**The default arm.** Where the signature run finishes, the products fall 3–14×. Most of that
is rows that never reduce to zero: Katsura-11 has 228 zero rows where F4 has 3,934, Noon-9 693
where F4 has 25,509. The matrices are smaller as well, 0.20–0.40× of 0.11.0's rows on Katsura,
Eco, Chandrasekhar-H and Noon. Dense MQ is the exception: 1.37× and 2.03× the rows on MQ-10 and
MQ-11 for a third of the products.

**The price is in the final reduction.** A signature run's basis is not reduced, and the final
reduction that follows is larger: Katsura-11 goes from 546 products to 1,939,166, and
Chandrasekhar-H 12 from 154 to 4,115,449. That is about 1% of the round products saved, or less, on
every row, and it is outside the totals above, as in #1352.

**An early hand-over costs msolve the saving.** On Cyclic-8 and MQ-12 the default arm does
more work than `--signature-f4 0` (1.13× against 1.05×, and 1.05× against 0.98×). On MQ-12 the
signature rounds are 0.4 billion of the run's 21.0 billion products, and the *work* test stops
them at round 7. F4 then takes 13 rounds where the F4 arm takes 15 in all. Zeebra's signature
engine finishes the same row in 6.1 billion.

## 3. The row cache: no-go

**The rule differs in kind from the arm Zeebra rejected under #2149.** #2149 counted a
cross-batch store of *tail-reduced* reducer rows, a mechanism meant to save elimination
products, and found it lost 50–76% of the back-substitution it displaced. msolve's cache holds
the hash-table positions of the terms of the **unreduced** multiple `m · g`
(`msolve-implementation.md` §7.1). It cannot change a matrix, and no product in §2 is its
doing. What it saves is hash lookups while a matrix is built.

**It is the mechanism Zeebra has counted three times under other numbers.** Serving an
unreduced reducer row again under the same (element, multiplier) is #1419's census on
conventional F4 and #1075's flat buffer on the signature engine. msolve adds two things to
that design: columns that are stable for the whole run because rounds insert into the basis
table, which is #1419's design note, and an eviction rule by hit-rate windows.

**msolve's own hit counts agree with Zeebra's.**

| family (largest row) | F4 cache tries | hits | signature cache tries | hits |
|---|---:|---:|---:|---:|
| katsura-11 | 51,070 | 80% | 10,179 | 68% |
| cyclic-8 | 39,251 | 31% | 1,813 | 0% |
| eco-12 | 163,139 | 84% | 4,171 | 29% |
| mq-random-11 | 439,501 | 84% | 6,257 | 34% |
| chandrasekhar-h-12 | 410,975 | 78% | 7,353 | 25% |
| noon-9 | 1,143,945 | 77% | 3,036 | 18% |

#1419 counted 76–86% of conventional F4's reducer rows as built in an earlier batch on Eco-12,
Chandrasekhar-H 11, Katsura-12 and MQ-11. msolve's F4 cache serves 73–84% on the same
families. Every row that fills a 100,000-try window is at 73–84% over its run, well above the
45% that drops the cache, and Cyclic never fills a window. The signature rounds' cache takes
rows of 64 terms and more only, and serves fewer of them.

**No count here reopens it.**
- On the conventional engine, #1419 deferred the prototype because an instant symbolic stage
  would still leave the conventional leg behind the signature engine on these families. §2 does
  not change that: on those four families Z sig is 0.07–0.31× of 0.11.0 where Z is 1.00–1.93×.
- #1419's other reopening condition is a family the dispatch keeps on conventional F4 with more
  than half its rows repeated. The family it keeps is Cyclic, and msolve's cache serves 28–31%
  there, under the 45% at which msolve's own comment says the cache pays.
- On the signature engine the pinned read of the same reuse was 1.028–1.038× where adoption
  needed 1.05× (#1608). msolve's signature cache serving 0–71% is no evidence for more.

## 4. The linear mechanisms: no-go

**The input substitution is the rule #1421 counted.** msolve replaces a generator by its
substitute only if the substitute has fewer terms, judged on the final length
(`msolve-implementation.md` §7.2). #1421 counted that rule and found the substitute taken on
19 of 410 rows and on no panel row. Here it is taken on two rows: MQ-12, twice.

**The tail rewrite is a second mechanism that neither earlier note covers.** It rewrites the
tails of basis elements by each new monic linear element, with no length test. It runs in F4
rounds only.

| row | substitutes taken | elements rewritten (F4 arm) | F4 no linear / F4 | default no linear / default |
|---|---:|---:|---:|---:|
| katsura-9 | 0 | 6 | 1.006× | 1.000× |
| katsura-10 | 0 | 7 | 0.999× | 1.000× |
| katsura-11 | 0 | 8 | 0.998× | 1.000× |
| mq-random-10 | 0 | 6 | 1.016× | 1.000× |
| mq-random-12 | 2 | 4 | 1.002× | 0.992× |
| the other 11 rows | 0 | 0 | 1.000× | 1.000× |

Skipping both costs a plain F4 run at most 1.6% more products, and on Katsura-10 and
Katsura-11 it costs less than running them. On a default run the only change is MQ-12, which
does 0.8% *less* work without them. Eco, Cyclic, Chandrasekhar-H and Noon never produce a
monic linear element for the rewrite to use.

**Both rejections stand** (`linear-generator-inputs.md`, `m37-linear-generator-count.md`).
The rule is not different, the families Zeebra measures on give it nothing to do, and the part
that is new moves the total by less than the difference between two of Zeebra's own batch
orders.

## 5. A go or no-go per mechanism

| msolve PR | Mechanism | Line |
|---|---|---|
| #432 | Row cache between rounds | **No-go.** Product-neutral by construction. The same reuse as #1419 and #1075, with their hit rates (§3). |
| #432 | Linear substitution and tail reduction | **No-go.** #1421's rule on the inputs, and at most 1.6% from the tails (§4). |
| #390 | Shortest reducer, parallel search | **No-go as a new issue.** 0.12.0's F4 is 0.69–0.85× of 0.11.0 on three families, but each of them runs on Zeebra's signature route at 0.03–0.17×. On Cyclic, the family Zeebra's dispatch sends to conventional F4, the new F4 is 1.03–1.05×. The reducer rule is not isolated from the degree split here. A conventional reducer rule already has #997. |
| #390, #396, #432 | Bulk Gebauer–Möller update | **No-go from counts.** It is bookkeeping: the F4 arm selects within 2.5% of 0.11.0's pairs on every row. The part that changes matrices is the split of a degree above 2,048 pairs: Chandrasekhar-H 12 takes 18 rounds for 12, Noon-9 23 for 17. Its time is #1955's question. |
| #390 | Heap for sparse rows, dense kernel for new pivots | **No-go from counts.** The heap is product-neutral. Dense pivots carry 0–9% of the F4 arm's products, and 23–28% on Cyclic. Whether either is faster is a timing question, and no count here can open it. |
| #422, #432 | Signature F4 with hand-over | **Go, and already open: #2258.** This is where 0.12.0's work went. Three facts for that issue are below. |

**For #2258.**
- Over odd primes the pair-count probe is off (`msolve-implementation.md` §7.6). The four
  hand-overs in §2 were fired by the *early round*, *large round*, *gap round* and *work* tests.
- Of the four, only MQ-11's is late enough to keep the saving (0.33×). The other three leave
  msolve at 0.98–1.08× of its own F4 arm.
- On all four rows Zeebra's signature engine, run to the end, does less: 0.29–0.54× of
  msolve's default products on the three early ones and 0.83× on MQ-11.

**Cyclic.** `f4_signature` sends Cyclic to conventional F4 (`Shipping(DegreeSpread)`), which
does 1.51× and 1.69× of 0.11.0's products. Forced, the signature engine does 0.29× and 0.61×.
On the binary of this note (`sig_f4_study` at `7249f332`, one worker pinned to one core of the
bench host beside other sessions' builds, 2³¹ − 1) the two routes took 0.21 s and 0.06 s on
Cyclic-7, and 5.2 s and 2.1–2.2 s on Cyclic-8. That is a **development figure**, two runs
each. The finding is #1249's and is recorded there.

## 6. What is not answered

- **Time.** Nothing here says how fast 0.12.0 is. A product in a signature round, in a dense
  block and in a sparse row are different amounts of time.
- **The F4 arm's parts.** Reducer rule, degree split and dense route would each need a switch
  in the counting copy, as the linear mechanisms have.
- **Workers.** Every count is at one thread. msolve's *early round* test has a different
  threshold above four threads, so its routes can differ there.
