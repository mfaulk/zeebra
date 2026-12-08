# Complete reduction of new pivots in the forward pass, counted against msolve (#1558)

**Verdict:** rejected. Complete forward reduction failed to clear the FL-order control.

**Counted at:** library `101b7ece` (`main`), unchanged. The harness is this note's PR:
`examples/small_prime_work.rs` (`--release --features research-work`) with
`--complete-forward`, `--head-control` and `--promote-first`, and
[`research/1558-complete-forward/forward.py`](../../research/1558-complete-forward/forward.py).
**Mode: counts only.** Pivot applications and coefficient products are deterministic and the same
on any machine. They were taken on an M4 Pro laptop. No time and no memory figure appears below.
msolve's counts are #1352's records
([`msolve-small-prime-work.md`](msolve-small-prime-work.md)), not re-taken. Records:
[`research/1558-complete-forward/`](../../research/1558-complete-forward/), every row in
[`tables.md`](../../research/1558-complete-forward/tables.md).

## Summary

| Question | Answer |
|---|---|
| **Does reducing each new pivot completely close the gap to msolve?** | **No.** On Katsura it takes the batch products from 1.42–1.66× msolve's to 1.35–1.38×. On dense MQ the move is 1.72–1.93× to 1.59–1.66×. Both are within 0.03 of what the FL order already reaches. On every Cyclic, Chandrasekhar-H and Noon row, and on two of three Eco rows, the count **rises**, by up to 19% (§2) |
| **Does it clear the FL order, #1558's condition for a timed read?** | No. It beats FL on one row of sixteen (`mq-random-10`, by 0.02) and is 0.01–0.16 behind on the rest. **No bench-host timing follows** |
| **Was #1352's mechanism right?** | Only in part. Complete reduction removes the inherited entries #1352 named. Yet pivot rows stay **1.18–1.30× longer** per application than msolve's on Katsura and Cyclic, and on Katsura, Cyclic and dense MQ the applications are 1.09–1.60× msolve's. The longer rows come from **which row becomes the pivot**, not from what it inherits (§3) |
| **What does close it?** | `promote_first` (#1423, opt-in, off at every preset). It counts **0.61–0.84×** the default's products on dense MQ, Katsura and Cyclic, 0.96× on Eco, and leaves Chandrasekhar-H and Noon unchanged. Against msolve: dense MQ **1.17–1.33×**, Katsura **1.19–1.32×**, Cyclic **1.22–1.37×** (§4) |
| **Does the field matter?** | No. Every ratio at 2³¹ − 1 equals GF(32003)'s to two decimals, as in #1352 |

## 1. How the arms were counted

The library is unchanged. `examples/support/complete_forward.rs` replaces each batch's elimination
through the research-only `BatchObserver::eliminate` hook. It runs on the matrix F4 built, with the
default's partition and the default's finishing pass (`candidate::finish`).

- **head-control** rewrites the default's head-reducing forward pass inside the same harness. A
  pair row is reduced while a pivot holds its lead, then normalised and published. `forward.py
  run` refuses any row where this arm's work differs from #1352's default record in any batch:
  rows, columns, rank, zero rows, and forward and backward applications and products. It matched
  on all 30 rows. Under promotion it was checked against the library's own promoted pass, and
  matched there too. So every difference below is the arm's.
- **complete** does the same, then reduces the new pivot right of its lead against every pivot
  known at that moment, reducers and pivots discovered earlier in the batch alike. This is
  msolve's `exact_sparse_reduced_echelon_form_ff_16` as #1352 read it. A new pivot then holds no
  entry in any column that already had a pivot.
- **promote** is the library's `F4Reduction::promote_first`. Before the forward pass it moves the
  first pair row at each lead no reducer holds ahead of the others. **promote-complete** combines
  the two.

Each arm's basis is asserted equal to the default's in the example. The arms change the work only:
the candidates are the reduced rows of one row space.

## 2. The counts (GF(32003); 2³¹ − 1 is identical)

| row | default | FL | complete | promote | promote + complete | complete ÷ default | promote ÷ default |
|---|---:|---:|---:|---:|---:|---:|---:|
| katsura-9 | 1.42× | 1.34× | 1.35× | **1.19×** | 1.27× | 0.947 | 0.838 |
| katsura-10 | 1.53× | 1.35× | 1.36× | **1.25×** | 1.28× | 0.888 | 0.821 |
| katsura-11 | 1.66× | 1.37× | 1.38× | 1.32× | **1.29×** | 0.829 | 0.795 |
| cyclic-7 | 1.51× | 1.47× | 1.58× | **1.22×** | 1.37× | 1.051 | 0.810 |
| cyclic-8 | 1.69× | 1.74× | 1.90× | **1.37×** | 1.70× | 1.121 | 0.810 |
| eco-10 | 1.23× | 1.28× | 1.35× | **1.18×** | 1.27× | 1.098 | 0.958 |
| eco-11 | 1.29× | 1.23× | 1.28× | 1.24× | **1.21×** | 0.993 | 0.962 |
| eco-12 | 1.34× | 1.40× | 1.43× | **1.29×** | 1.36× | 1.067 | 0.961 |
| mq-random-10 | 1.93× | 1.64× | 1.62× | **1.17×** | 1.58× | 0.843 | 0.607 |
| mq-random-11 | 1.72× | 1.63× | 1.66× | **1.33×** | 1.63× | 0.967 | 0.776 |
| mq-random-12 | 1.73× | 1.57× | 1.59× | **1.24×** | 1.53× | 0.917 | 0.713 |
| chandrasekhar-h-10 | **1.00×** | 1.05× | 1.19× | 1.00× | 1.12× | 1.189 | 1.000 |
| chandrasekhar-h-11 | **1.01×** | 1.05× | 1.16× | 1.01× | 1.11× | 1.153 | 1.000 |
| chandrasekhar-h-12 | **1.02×** | 1.06× | 1.14× | 1.02× | 1.11× | 1.126 | 1.000 |
| noon-8 | **0.80×** | 0.83× | 0.85× | 0.80× | 0.82× | 1.066 | 1.000 |
| noon-9 † | 0.80× | 0.79× | 0.81× | 0.80× | **0.78×** | 1.010 | 1.000 |

Batch products over msolve's, final reduction excluded on both sides, as #1352 counts them. FL is
#1352's `BatchOrder::FaugereLachartre` arm. † is counted with the matrix caps raised tenfold.
`mq-random-10`'s promote figure, 0.607× the default's, reproduces #1423's 0.61 on MQ10
([`exact-pass-promotion.md`](exact-pass-promotion.md)), which was counted by a different harness.

## 3. Why complete reduction does not pay

The forward products split as #1352's did, into applications and products per application, each
over msolve's ([`tables.md`](../../research/1558-complete-forward/tables.md) has every row):

| family | default: apps / per app | complete: apps / per app | promote: apps / per app |
|---|---|---|---|
| Katsura 9–11 | 1.19–1.30× / 1.14–1.23× | 1.09–1.12× / 1.21–1.26× | 1.10–1.21× / 1.02–1.04× |
| Cyclic 7–8 | 1.20–1.22× / 1.20–1.31× | 1.34–1.45× / 1.18–1.30× | 1.16–1.29× / 0.99× |
| dense MQ 10–12 | 1.00–1.30× / 1.42–1.63× | 1.44–1.60× / 1.02–1.15× | 0.96–1.17× / 0.93–1.30× |

The default's row is #1352's §2. The others are this harness's.

- **Complete reduction trades length for count.** On dense MQ it brings the rows to msolve's
  length, 1.02–1.15×, but makes 1.44–1.60× msolve's applications, against the default's
  1.00–1.30×. On Katsura and Cyclic the rows stay about as long as the default's, 1.18–1.30×
  msolve's. Removing the inherited entries does not shorten them.
- **The length was the pivot's fill-in.** Under the default, a pivot at a lead is often a pair
  row that was head-reduced into it, and that row carries the fill-in of every subtraction. The
  pair row that arrives later with the same lead, unreduced, is then reduced against it.
  Promotion makes that unreduced row the pivot instead. #1423 described this mechanism. Here it
  takes the rows to **0.93–1.09×** msolve's length on Katsura, Cyclic and dense MQ 10/12. msolve
  sorts its matrix rows before eliminating (#1352 §1.2). That is consistent with its pivots being
  rows that arrive unreduced, but these counts do not show which rows msolve's pivots are.
- **Complete reduction on top of promotion is mostly worse than promotion alone.** Completing a
  promoted row reduces its tail against reducers, which fills it in. Every later row that meets
  its lead then pays for that fill-in. It helps only on `katsura-11` (1.29× against 1.32×),
  `eco-11` and `noon-9`, by at most 0.03.
- **On Chandrasekhar-H and Noon** the default already does no more work than msolve. Completion
  only adds work there, by 1–19%, and promotion changes nothing.

## 4. Disposition, and what it leaves

- **#1558: negative, counted.** Complete reduction of new pivots does not clear the FL order on the
  #1352 rows, so its timed stage does not run. The prototype stays a harness arm, not a library
  option.
- **The lever on these counts is pivot choice, and it already exists.** `promote_first` reaches
  0.61–0.84× the default's products on dense MQ, Katsura and Cyclic, and 0.96× on Eco. That
  includes Cyclic, which no arm #1352 counted moved. Its deciding read is #1516, a pinned wall A/B
  on the bench host. This note adds Cyclic 7–8, Noon 8–9 and Chandrasekhar-H 10–12 to #1423's
  counted rows, and none of them regresses in count.
- **The gap to msolve that promotion leaves** is 1.17–1.37× on dense MQ, Katsura and Cyclic. On
  Cyclic it is applications (1.16–1.29×) at msolve's row length. On `mq-random-11` it is length
  (1.30×), not count. On Eco it is length (1.10–1.16×). Fewest-terms reducers already take Eco to
  1.04–1.07× (#1352 §4).

## 5. Reproducing

```sh
export CARGO_TARGET_DIR=<private target dir> RUSTC_WRAPPER=""
cargo build --release --features research-work --example small_prime_work
python3 -I research/1558-complete-forward/forward.py run \
    --example $CARGO_TARGET_DIR/release/examples/small_prime_work --field gf32003 --row katsura-9 ...
python3 research/1558-complete-forward/forward.py table > research/1558-complete-forward/tables.md
```

`run` reads #1352's records for msolve's rounds and the default's work. It refuses a row whose
control does not reproduce them, and a record whose binary did not run the requested arm. `table`
regenerates `tables.md` from the records alone, and CI's research job diffs the two.
