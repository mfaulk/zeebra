# Eco's abandoned batches: what the parallel cascade wastes at a promotion (#1637)

**Verdict:** reference. The census traces Eco's discarded products to restarts.

**Status:** counted 2026-12-05. A count, not a build. Eco's deficit is a restart policy and is
not forced by signature order. On Eco-12 and Eco-13 the cascade finishes every batch it then
abandons, the abandoned work is 73% and 81% of the run's counted products, and the serial redo
makes the same row for all but 39 and 47 of the targets. On the batches that hold all but 0.01%
of that work, every promoted row reduces to zero and no target changes at all.

**Measured at:** `3c2dab93` (tag `measured/1637-abandon-census`: `main` at `8087844b` plus the
instrument). `examples/m34_matrix` built `--release --locked --features research-abandon-census`
(Thin LTO, 16 codegen units), rustc 1.95.0, aarch64-apple-darwin, `CARGO_INCREMENTAL=0`; binary
SHA-256 `9eb239ad4614684d…`. §1 to §5 are deterministic counts.

**Mode:** §6 is a development read and nothing else here is a timing. An Apple M4 Pro laptop,
unpinned, one process at a time, not idle, the lesser of two runs. It is the forced signature arm
(`--engine sig`), not the dispatcher's choice, and it is quoted for its direction only.

**Origin:** M39 package T
([`m39-t-scaling-attribution.md`](m39-t-scaling-attribution.md) §4) found that 9 of Eco-13's 27
batches are abandoned and finished on one thread, and that what the abandoned attempts cost was
unknown: they have no clock and their products are not counted.
**Data:** [`research/1637-eco-abandoned/`](../../research/1637-eco-abandoned/README.md); every
figure is in its generated [`tables.md`](../../research/1637-eco-abandoned/tables.md).

## 1. What is counted

Above one worker the signature engine reduces a batch with the parallel cascade
(`Engine::claim`). The cascade's target set is fixed when it starts. The serial pass's is not: an
element whose lead a reducer row of larger signature holds promotes that reducer row to a target
(#961). So when the cascade's outcomes show that the serial pass would promote, the engine drops
them and redoes the batch on one thread.

The cascade does not stop at the promoting row. The promotion is looked for after the team has
finished every target, so each abandoned batch is done whole, twice. That answers the issue's
"how far the cascade got": all the way, every time.

`sigf4::abandon_census` keeps the cascade's outcomes for an abandoned batch and compares them
with the serial pass's, target by target: the kind, and the row cell for cell. A target is

- **settled** up to and including the first promoting row. The cascade's outcomes there are the
  serial pass's by construction;
- **below** after that row, with a signature below every promoted row's. A promoted row is a
  pivot only for larger signatures, so these are out of every promotion's reach;
- **equal** above some promoted row's signature, and the same from both passes all the same;
- **changed** otherwise.

Rows are Eco-12, Eco-13 and Katsura-12 at 2³¹ − 1, at 1, 2, 4 and 8 workers, two runs each.

## 2. The counts do not depend on timing

Both runs of every attempt agree in every count. The census is the same at 2, 4 and 8 workers,
batch for batch and field for field, and the basis is the same at every worker count.
`census.py table` asserts each of these before it prints anything.

## 3. The products nobody counted

| Row | Batches | Abandoned | Counted, 1 worker | Counted, cascade | Uncounted | Uncounted / counted | All done / 1 worker |
|---|---:|---:|---:|---:|---:|---:|---:|
| Eco-12 | 25 | 8 | 585,565,039 | 713,964,057 | 522,651,540 | 73.2% | 2.11 |
| Eco-13 | 27 | 9 | 4,320,103,539 | 5,326,690,695 | 4,335,936,311 | 81.4% | 2.24 |
| Katsura-12 | 12 | 5 | 1,460,142,845 | 1,460,233,372 | 93,598,176 | 6.4% | 1.06 |

The extra-work figure M39 reported for Eco, 1.219 and 1.233 times the one-worker products, is
the counted column alone. With the abandoned attempts the engine makes 2.11 and 2.24 times the
one-worker products at any worker count above one.

The abandoned batches are the large ones. They hold 89% and 92% of Eco's targets, and their redo
with its promoted rows is 74% and 82% of the counted products. On Katsura-12 they hold 34% of
the targets and 6.5% of the products: its abandoned batches are the second to the sixth of
twelve, and the six after them, where the work is, promote nothing.

## 4. What the redo changed

| Row | Class | Targets | Share | Cascade products | Share |
|---|---|---:|---:|---:|---:|
| Eco-12 | settled | 1,082 | 43.2% | 217,547,253 | 41.6% |
| Eco-12 | below | 0 | 0.0% | 0 | 0.0% |
| Eco-12 | equal | 1,382 | 55.2% | 305,075,189 | 58.4% |
| Eco-12 | changed | 39 | 1.6% | 29,098 | 0.0% |
| Eco-13 | settled | 2,251 | 43.8% | 1,935,780,498 | 44.6% |
| Eco-13 | below | 0 | 0.0% | 0 | 0.0% |
| Eco-13 | equal | 2,836 | 55.2% | 2,400,108,828 | 55.4% |
| Eco-13 | changed | 47 | 0.9% | 46,985 | 0.0% |
| Katsura-12 | settled | 266 | 58.5% | 46,336,476 | 49.5% |
| Katsura-12 | below | 107 | 23.5% | 34,904,729 | 37.3% |
| Katsura-12 | equal | 56 | 12.3% | 10,154,055 | 10.8% |
| Katsura-12 | changed | 26 | 5.7% | 2,202,916 | 2.4% |

No settled target and no below target was changed on any row, as the argument for each says.

Two readings of the issue's third question follow, and they differ.

**By signature order alone, Eco keeps nothing past the promotion.** No Eco target is in the
below class: in every abandoned batch some promoted row's signature comes before the first
target after the promoting row. A split at the promoting row that kept only the rows provably
out of reach would keep the settled 42–45% of the cascade's products and redo the rest. On
Katsura-12 the same rule keeps 87%.

**By what the redo made, Eco keeps everything.** 1,382 of the 1,421 Eco-12 targets past the
first promoting row, and 2,836 of 2,883 on Eco-13, came out of the serial pass as the row the
cascade had already made. The changed targets are all in each run's first two abandoned
batches, of 10 and 47 targets on Eco-12, and carry 29,098 and 46,985 of the cascade's products.

## 5. Why: the promoted rows reduce to zero

| Row | Promotions | Ended an element | Singular | Zero | Batches whose promoted rows all ended zero | Their cascade products | of uncounted |
|---|---:|---:|---:|---:|---:|---:|---:|
| Eco-12 | 83 | 18 | 0 | 65 | 6 of 8 | 522,620,702 | 100.0% |
| Eco-13 | 149 | 20 | 0 | 129 | 7 of 9 | 4,335,884,275 | 100.0% |
| Katsura-12 | 14 | 14 | 0 | 0 | 0 of 5 | 0 | 0.0% |

A promoted row changes a later target only by becoming a pivot, and it becomes one only if it
ends as an element. On Eco every promoted row in every abandoned batch from the third on
reduces to zero. Those batches hold 522,620,702 of Eco-12's 522,651,540 abandoned products and
the same share of Eco-13's, and in them the redo changed no target: `census.py` asserts it.
The 18 and 20 promoted rows that do end as elements are all in the first two abandoned batches.

Reducing the promoted rows is cheap beside the batch: 5,192,518 products on Eco-12 and
40,477,418 on Eco-13, 1.0% and 0.9% of the redo.

Katsura-12 is the other case. All 14 of its promoted rows end as elements, and 26 targets
change.

**What keeping the cascade's rows would be worth.** Had each abandoned batch kept every row the
redo reproduced, and redone only the changed targets and the promoted rows:

| Row | Now | Kept | Kept / now | Run now / 1 worker | Run kept / 1 worker |
|---|---:|---:|---:|---:|---:|
| Eco-12 | 1,050,497,538 | 527,874,628 | 0.502 | 2.11 | 1.22 |
| Eco-13 | 8,712,352,550 | 4,376,462,586 | 0.502 | 2.24 | 1.23 |
| Katsura-12 | 189,022,625 | 97,627,365 | 0.516 | 1.06 | 1.00 |

This is a bound from what the redo turned out to make, not a design: an engine has to know
which rows to keep before it has redone them. §5's count names the test that would get nearly
all of it on Eco. Reduce the promoted rows after the cascade, in signature order, against the
cascade's own rows; if none ends as an element, the cascade's outcomes stand. The products that
moves off one thread are the redo's: 522,653,480 on Eco-12 and 4,335,938,821 on Eco-13, which M39
clocked at 1.27 s of Eco-13's 8-worker call on the bench host.

The remaining 1.22 and 1.23 is not the abandonment's. It is in the counted products of a run that
abandons nothing twice, and this census does not explain it. M39 package T reports it beside
132,489 signature-rule refusals on Eco-13.

## 6. Wall time on the laptop

| Row | 1 worker | 2 | 4 | 8 |
|---|---:|---:|---:|---:|
| Eco-12 | 0.51 | 0.78 | 0.61 | 0.54 |
| Eco-13 | 2.83 | 4.88 | 3.77 | 3.20 |
| Katsura-12 | 0.77 | 0.67 | 0.49 | 0.40 |

The forced signature arm is slower on Eco at 2, 4 and 8 workers than at one, and faster on
Katsura-12. The census build copies every abandoned batch's rows; a build of the same commit
without the census (`--features research-sigf4`, `2b69e5e2e46572b5…`) read within 3% of every
cell, three runs each.

## 7. What it decides

- **Restart policy, not signature order.** The work the serial finish redoes on Eco is work the
  cascade had already done correctly. Nothing in the result required it to be redone.
- **Splitting at the promoting row is the wrong cut for Eco.** Signature order alone keeps 42–45%
  there. The cut that matches the counts is by what the promoted rows turn out to be.
- **The cascade should not run to the end of a batch it will abandon** if abandonment stays for
  some batches. Today it always does.
- **Katsura-12 has the real case**, promoted rows that become pivots, on batches too small to
  matter there. A design has to handle it and need not be fast at it on this evidence.

Not counted here: whether the picture holds past 13 variables, on other families that promote,
or at other primes; and the cost of the test in §5 as code, which is a build.

## Instrument retired

The research features this note names (`research-abandon-census`) left the tree in #1303. `6f22e1e7`
is the last commit that carried it; build from there to rerun a figure that needs one.
