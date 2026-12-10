# The command line's time outside the engine: where it went and what was cut (#1800)

**Verdict:** adopted. Printing the answer twice was the time outside the engine; both passes are
rewritten, with byte-identical output.

**Status:** counted and fixed 2026-12-09 on the laptop. At one worker the time outside the engine
falls from 2.57 s to 0.81 s on Chandrasekhar-H 12 and from 3.99 s to 1.14 s on dense MQ-12; at four
workers, to 0.58 s and 0.87 s. The bench host's paired read of M40's msolve rows is not taken: the
shares are machine-independent, and the issue asks for that read only if a figure is to be
published.

**Measured at:** `93f441fe` against `main` at `1cff7272`, the `zeebra` binary built
`--release --features external-runners` (Thin LTO, 16 codegen units), rustc 1.95.0,
aarch64-apple-darwin. The `before` arm is `1cff7272` with only `93f441fe`'s stage clocks added, so
that main's own stages can be read; its process wall and CPU match `main`'s.

**Mode:** development reads on an Apple M4 Pro laptop, unpinned and shared with other builds (load
average 8 to 24). Arms interleaved inside each repetition; 5 repetitions at one worker, 3 at four.
Medians are quoted, minima beside them in the tables. The engine clock is the same on every arm
(1.84 s on Chandrasekhar-H 12, 4.18 s on dense MQ-12 at one worker), so the reads were not
disturbed unevenly.

**Origin:** M40's msolve read (`docs/MILESTONE-SERIAL-STAGES.md` §13.6) scored process wall and
found 3.2 s of Chandrasekhar-H 12's 5.5 s outside the 2.3 s engine clock on the bench host.

**Data:** [`research/1800-cli-outside-engine/`](../../research/1800-cli-outside-engine/README.md);
every figure is in its generated
[`tables.md`](../../research/1800-cli-outside-engine/tables.md).

## 1. The count

`zeebra -v` now prints the command's own laps (`docs/guide/cli.md`, *Options*), and the adapter
reports `parse` (the polynomials built from the input text) and `text` (the answer written as text)
beside `basis`. At `main`, one worker, GF(65521):

| Stage | Chandrasekhar-H 12 (ms) | share outside | dense MQ-12 (ms) | share outside |
|---|--:|--:|--:|--:|
| read the file, parse and reduce the input | 0.1 | 0% | 0.7 | 0% |
| build the polynomials (`call/parse`) | 0.2 | 0% | 1.2 | 0% |
| **engine** (`basis`) | 1,850 | | 4,177 | |
| write the basis as text (`call/text`) | 986 | 38% | 1,587 | 40% |
| quotient dimension, for the invariant | 132 | 5% | 80 | 2% |
| rest of the call (`classify_ideal`, leading monomials) | 33 | 1% | 44 | 1% |
| parse that text, sort, print msolve's layout (`render`) | 1,408 | 55% | 2,259 | 57% |
| write the file | 9 | 0% | 13 | 0% |
| **outside the engine** | **2,571** | | **3,986** | |
| process wall (`/usr/bin/time`) | 4,410 | | 8,170 | |

The share outside the engine is 58% of Chandrasekhar-H 12's process wall here and 58% on the bench
host, so the laptop ranks the same terms. On the small row (`katsura-9`, a 0.47 MB answer) the
command spends 16.6 ms outside a 6.1 ms engine call, in the same two stages.

A `sample` profile of the same run at `main` agrees: `polynomial_to_string` held 28% of the
process's samples (10% in `monomial_to_string`'s per-factor strings, and its sort through
`MonomialOrder::cmp` among the top frames), and the command's `basis_with` 14%.

The issue's candidates, from the count:

- **A basis copied into an intermediate layout before printing: confirmed, and it is the whole
  cost.** The adapter writes each element as text (`polynomial_to_string`), and the command parses
  that text back into terms, sorts them again and prints msolve's layout. The two passes are 93%
  of the time outside the engine on Chandrasekhar-H 12 and 97% on dense MQ-12.
- **Formatting one term at a time: confirmed**, inside both passes: a `String` per factor and per
  term, joined, and a `format!` per factor.
- **Unbuffered or line-buffered writes: rejected.** The answer is one buffer written once: 9 ms for
  70 MB.
- **Parsing that allocates per term: rejected for the input** (under 2 ms; the inputs are 2 KB and
  13 KB), **confirmed for the answer**, which the command parsed with a `String` and a `Vec` per
  term.

## 2. What changed

- `polynomial_to_string` writes into one buffer and sorts the terms by keys packed into one
  `u128` (`sorting::positions_descending_packed`), for lex, graded lex and grevlex when the
  exponents fit, so a comparison is one integer comparison. Other orders sort as before. A property
  test holds the output to the old rendering, and a test holds the packed order to the order's at
  every exponent width, past the packing limit included.
- The command parses the answer without a per-term or per-factor allocation (coefficients borrowed,
  exponents in one flat vector, variable names compared as integers), checks whether the terms are
  already in order before sorting them, and writes digits directly.
- Item 3 of the issue: after those two, printing was still the largest term, so the command
  renders the elements of a basis past 1 MB on `--threads` workers. Elements render independently
  and are sorted by leading monomial afterwards, as before.

**Byte-identical output.** `tests/cli.rs::test_the_printed_answers_are_pinned_byte_for_byte` pins
the SHA-256 of 14 answers printed by `main` at `1cff7272`: the basis, lex basis and eliminant,
elimination, saturation, a probabilistic header, a prime served at run time, BN254, and names that
prefix one another (`x1`, `x10`). Every timed run above was compared with `main`'s answer byte for
byte (70 MB and 121 MB), and none differed.

## 3. Before and after

Time outside the engine, median of process lap less engine clock (ms):

| Row | Workers | `main` | `93f441fe` | Cut |
|---|--:|--:|--:|--:|
| Chandrasekhar-H 12 | 1 | 2,571 | 808 | 3.2× |
| dense MQ-12 | 1 | 3,986 | 1,136 | 3.5× |
| `katsura-9` | 1 | 16.6 | 5.7 | 2.9× |
| Chandrasekhar-H 12 | 4 | 2,578 | 584 | 4.4× |
| dense MQ-12 | 4 | 4,259 | 872 | 4.9× |

Process wall at one worker: Chandrasekhar-H 12 4.41 s to 2.68 s, dense MQ-12 8.17 s to 5.35 s; user
plus system CPU 4.39 s to 2.66 s and 8.16 s to 5.34 s. The share of process wall outside the engine
on Chandrasekhar-H 12 falls from 58% to 30%.

What is left at one worker on Chandrasekhar-H 12: `render` 366 ms, the adapter's `text` 273 ms,
the quotient dimension 129 ms, the rest of the call 31 ms. At four workers `render` is 126 ms, and
the adapter's `text`, still serial, is the largest term at 279 ms.

## 4. Not done here

The first two are #1824, done in
[`1824-cli-adapter-text.md`](1824-cli-adapter-text.md) together with the third.

- **The adapter's `text` on workers, and the invariant.** Both are in
  `src/grobner/external/zeebra.rs`, the adapter the comparison board shares, and were left as they
  are: the text is one serial pass, and the quotient dimension (0.13 s here) is computed only to
  report an invariant the command line never prints.
- **No text round trip at all.** The command could print msolve's layout from the polynomials
  themselves, which would remove the parse inside `render`. That needs the adapter to hand back
  polynomials, a change to its contract.
- **The bench host.** One paired read of process wall on M40's msolve rows, if a figure is to be
  published.
