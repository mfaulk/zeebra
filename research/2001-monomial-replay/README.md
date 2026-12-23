# #2001: wide AIR monomial operations replayed on Mathic and FLINT

Reported in [`docs/research/2001-monomial-replay.md`](../../docs/research/2001-monomial-replay.md).

- **Commit:** Zeebra `b5ad10db`. `examples/monomial_trace.rs` built
  `cargo build --release --locked --example monomial_trace` with
  `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, rustc 1.95.0.
- **Mathic:** `Macaulay2/mathic` `62fe3187` (LGPL-2.0-or-later, its `README.md`) with
  `broune/memtailor` `722a30ce` (BSD-3-Clause). **FLINT:** 3.6.0 (LGPL-3.0-or-later), Homebrew.
  Both drivers built by `build.sh` with Apple clang 17.0.0, `-O3 -DNDEBUG`. Neither library is
  vendored or linked into the crate: the drivers are separate processes that read a trace file.
- **Inputs:** the Plonky3 export at `0d803737`, written by `tests/fixtures/air/export.rs`
  (heights 1 to 4 of the Poseidon2 chain, 314 to 1,208 variables), and `mq-dense-11-s0@babybear`,
  eleven dense quadratics from `monomial_trace mq 11 0`. Each run is conventional F4 at
  `F4Options::conventional()`, grevlex, over BabyBear.
- **Machine:** Apple M4 Pro, 48 GiB, macOS 15.7.3, unpinned, on 2026-12-22. Development figures.
- **Binaries (SHA-256):** in `binaries.sha256`.

## Files

| File | What |
|---|---|
| `results.jsonl.gz` | One line per reply, `{"row", "tool", "reply"}`: `zeebra` (the capture and the in-process replays), `mathic` (one line per arm and mode) and `flint`, for the five rows |
| `tables.md` | Every table, written by `python3 tables.py` |
| `stages.jsonl.gz` | `m34_matrix --engine f4 --workers 1 --task gb --stages` replies at the same commit on heights 1 to 4, three each, from catalog records written by `tools/campaign_manifest.py catalog --air`: `{"row", "rep", "reply"}` |
| `binaries.sha256` | The three replay binaries of the run, and `m34_matrix` |
| `run.sh` | The run: `bash run.sh MONOMIAL_TRACE AIR_EXPORT_DIR REPLAY_BIN_DIR SCRATCH > results.jsonl` |
| `build.sh` | Fetches Mathic and Memtailor at their pins, finds FLINT, builds both drivers into a scratch directory |
| `mathic_replay.cpp`, `flint_replay.c`, `trace.h` | The two external replays and the trace reader they share |
| `manifest.py` | Writes the `bench-job` manifest of the pinned replay (#2009) for staged binaries and traces |

## The trace

Little-endian. `ZBMT0001`, the variable count (`u32`), the order (`u32`, 1 = grevlex with `x_0`
largest), then records until `E`:

| Tag | Record |
|---|---|
| `B` | A batch: its index (`u32`) and the basis length its queries saw (`u32`) |
| `I` | An insert: the leading monomial of the next basis element |
| `S` | That element's terms: a count (`u32`), then the monomials in the engine's order (descending) |
| `Q` | A divisor query: the monomial, the first divisor's index (`i32`, −1 for none) and the number of divisors (`u32`), both from an exhaustive scan |

A monomial is a count (`u16`) and that many `(variable, exponent)` pairs (`u16` each), nonzero
exponents only, by ascending variable. A batch's `I` and `S` records precede its `Q` records.
There is no remove record: `MonicBasis` is append-only, and the capture asserts that no element
changes its position or its lead.

Each replay sorts a term list from the same permutation of its stored order: a Fisher–Yates
shuffle driven by xorshift64* seeded with the element's index (`shuffle` in the example,
`zb_shuffle` in `trace.h`).

## What is checked

- The capture's exhaustive scan is on support lists and is independent of every arm. All arms,
  in all three tools, are compared with it on every query; a mismatch aborts the run.
- `monomial_trace replay` recomputes the exhaustive answers from a stored trace before it uses
  them.
- Every sort is compared with the stored order, term for term.
- `flint_replay` first checks FLINT's packing, comparison and division against plain definitions
  on all monomials of degree at most 3 in 4 variables, and at the largest degree a width holds.
- The engine's own `divisor_queries` counter is in the reply. It is lower than the trace's query
  count: the trace takes every column of a batch, and the engine does not search for a reducer
  of a column it already covers.
