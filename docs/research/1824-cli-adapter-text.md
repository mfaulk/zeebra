# The adapter's share of the command line's time outside the engine (#1824)

**Verdict:** adopted. The adapter writes the basis in msolve's layout on the run's workers and
skips the invariant nothing prints; the command no longer parses its own answer. Output is
byte-identical, and the comparison board's path is unchanged.

**Status:** fixed 2026-12-10 on the laptop. On Chandrasekhar-H 12 at GF(65521) the time outside
the engine falls from 820 ms to 323 ms at one worker and from 555 ms to 144 ms at four; on dense
MQ-12 from 1,117 ms to 482 ms and from 709 ms to 216 ms. No bench-host read: the terms are
machine-independent counts of work removed, and nothing here is published against another engine.

**Measured at:** `a6543caf` (tag `measured/1824-cli-msolve-layout`) against `main` at `e32594ca`,
the `zeebra` binary built `--release --features external-runners` (Thin LTO, 16 codegen units),
rustc 1.95.0, aarch64-apple-darwin.

**Mode:** development reads on an Apple M4 Pro laptop, unpinned and shared with other agents'
builds (load average 7 to 17). Arms interleaved inside each repetition; 5 repetitions at one worker
and 5 at four. Medians are quoted; minima are beside them in `tables.md` and agree within 3% on
the two large rows. The engine clock is the same on both arms (1.83 s at one worker, 1.25 s at
four, on Chandrasekhar-H 12).

**Origin:** #1800 ([`1800-cli-outside-engine.md`](1800-cli-outside-engine.md) §4) cut the command's
own two passes and left what remained in `src/grobner/external/zeebra.rs`, the adapter the board
shares.

**Data:** [`research/1824-cli-adapter-text/`](../../research/1824-cli-adapter-text/README.md),
read with #1800's instrument; every figure is in its generated
[`tables.md`](../../research/1824-cli-adapter-text/tables.md).

## 1. What was left

At `main`, one worker, Chandrasekhar-H 12 (ms, median):

| Term | 1 worker | 4 workers |
|---|--:|--:|
| the adapter's `text` (`polynomial_to_string` per element, serial) | 279 | 280 |
| the command's `render` (parse that text, print msolve's layout) | 369 | 107 |
| quotient dimension, for an invariant the command never prints | 130 | 130 |
| rest of the call (`classify_ideal`, leading monomials) | 31 | 31 |
| **outside the engine** | **820** | **555** |

These match #1800's closing figures (808 ms and 584 ms) within the noise of a shared laptop.

## 2. What changed

The issue offered three options. All three are taken, as two opt-in `ZeebraSolver` options the
command line sets:

- **`skipping_the_quotient_dimension`** (option 1). A basis task does not enumerate the standard
  monomials, which it did only to report the quotient dimension. A conversion still reports the
  dimension it found, at no cost. That also removes `classify_ideal`, which is most of the 31 ms.
- **`answering_in_msolve_layout`** (options 3 and 2). `Answer::basis` holds each element as msolve's
  `-g 2` output writes it (`1*x^1*y^2+3*y^1+5`, terms descending, every coefficient and exponent
  written out), the elements in increasing order of leading monomial, as msolve sorts them. The
  text is written from the polynomials (`polynomial_to_msolve_string`, beside
  `polynomial_to_string`, with the same packed-key term sort), so the command only joins the
  elements under its header. Under `--eliminate` and `--saturate` it still reads which elements
  are free of the eliminated block. The elements are written on up to `Limits::workers` threads,
  each taking the next unwritten element, through `FiniteField::run_concurrent`, so no field
  gains a `Sync` bound.

This is option 3 without changing `Answer`'s type: the adapter still answers in text, in the
layout the command prints instead of one it must re-parse. **The board's path is identical.** Both
options default to off, the board never sets them, and its rows keep `polynomial_to_string`'s text,
the quotient-dimension invariant and the serial text stage. Nothing the engine computes changes:
the options act after `basis`, outside the wall a row reports.

The command's own element renderer (`Element::render` and its parallel driver from #1800) is
removed: nothing parses a basis back to print it.

**Byte-identical output.** `tests/cli.rs::test_the_printed_answers_are_pinned_byte_for_byte`
passes unchanged (14 answers pinned at `1cff7272`, including elimination, saturation, the lex basis
and BN254). A property test holds `polynomial_to_msolve_string` to the command's former rendering
under grevlex and lex, and an adapter test holds the new answer to the board's basis, reordered, on
one worker and four. Every timed run's answer was compared byte for byte with the `before` arm's
(70 MB and 121 MB); none differed.

## 3. Before and after

Time outside the engine, median of the command's process lap less the engine clock (ms):

| Row | Workers | `main` | `a6543caf` | Cut |
|---|--:|--:|--:|--:|
| Chandrasekhar-H 12 | 1 | 820 | 323 | 2.5× |
| dense MQ-12 | 1 | 1,117 | 482 | 2.3× |
| `katsura-9` | 1 | 5.6 | 2.8 | 2.0× |
| Chandrasekhar-H 12 | 4 | 555 | 144 | 3.9× |
| dense MQ-12 | 4 | 709 | 216 | 3.3× |

By term, Chandrasekhar-H 12:

| Term | 1 worker | | 4 workers | |
|---|--:|--:|--:|--:|
| | `main` | after | `main` | after |
| `text` | 279 | 293 | 280 | 112 |
| quotient dimension | 130 | — | 130 | — |
| rest of the call | 31 | 7 | 31 | 6 |
| `render` | 369 | 15 | 107 | 17 |

Process wall on Chandrasekhar-H 12 falls from 2.65 s to 2.15 s at one worker and from 1.81 s to
1.41 s at four; user plus system CPU from 2.64 s to 2.14 s and from 3.24 s to 2.74 s. The share of
process wall outside the engine falls from 31% to 15% at one worker.

What is left is the text itself: 293 ms at one worker, 5% slower than `polynomial_to_string`'s
because msolve's layout is longer (every `1*` and `^1` written), and 112 ms on four workers.
The write of the 70 MB file is 8 ms.

## 4. Not done here

- **The text's per-term cost.** A coefficient is written through `Display` and every term's
  monomial keys are packed and sorted, as in #1800. Writing coefficients without the formatting
  machinery is the next term, if one is wanted.
- **The bench host.** Not read; the issue does not ask for a published figure.
