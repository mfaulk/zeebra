# #2425: both engines' matrices by degree on homogeneous MQ, against the 2026/3150 bounds

**Measured at:** `377e2028` (`homogeneous_mq_counts` release binary SHA-256
`638ec49b1c22b0fad165034fa0e62c40f3a49cdb82a1d622fab377e813b6a3fc`), 2026-12-26, on a macOS
15.7.3 arm64 laptop (Apple M4 Pro, 14 cores, 48 GB) shared with another agent's builds,
`--release --features research-sigf4` with `CARGO_PROFILE_RELEASE_LTO=thin
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, one worker; msolve 0.12.0 (Homebrew). Counts are the
result; the wall and RSS fields in the records are development figures.

The note is [`docs/research/2425-f4-matrix-growth.md`](../../docs/research/2425-f4-matrix-growth.md).

## What a record is

One cell of `research/2479-homogeneous-mq/cells.jsonl` (`mq-homogeneous-n-s<seed>` at `gf31`,
`m31` or `goldilocks`; `n = 6..12`, seeds 0–19; 420 cells), whose digest each arm reproduces,
with four arms, each one process at one worker under 600 s and 16 GB:

- `f4`: `homogeneous_mq_counts --engine f4`, conventional F4 (`F4Options::conventional()`,
  `profile_degrees`), one `batches` entry per matrix from the shared `BatchObserver` (lcm degree,
  pairs, rows, columns, columns at and above the lcm degree, nonzeros) and the engine's
  `DegreeProfile` (`degrees`: pairs considered, rejected at selection, reduced, reducer rows, pair
  rows, new pivots, zero reductions, largest matrix, new basis elements, largest column degree);
- `sigf4`: `--engine sigf4`, the signature engine (`SigF4Options::default()`, `measure_stages`),
  one entry per queue round (signature degree, selected, rows, columns, reducer rows, nonzeros,
  rejections by criterion, zero rows);
- `msolve`: msolve 0.12.0 as shipped (`-g 2 -v 2 -t 1`), which runs a signature-based F4 by
  default over prime fields; its `-v 2` round log parsed (`input`, `rounds`, `final`);
- `msolve_f4`: the same with `--signature-f4 0`, msolve's conventional F4.

The two msolve arms run only below 2^31 (280 cells). Each arm reports the reduced basis's
`m33-basis-v1` digest; `bases_agree` says whether every digest of the cell is one value
(`bases_compared` lists the arms), `leads_agree` whether the two Zeebra engines' leading-monomial
sets are equal (the sets themselves are kept as `leads_sha256`). `initial_ideal` is `bounds.py`'s
analysis of the cell's own leading monomials: whether the ideal is strongly stable and whether it
is the almost-revlex staircase, and per degree the Hilbert function, the minimal generators, the
seeds, `V_d`, the standard monomials at or below the largest seed, `|𝒜_d|` and the pair bound.
`wall_ns`, `call_ns` and `peak_rss_bytes` are development figures on a shared laptop and are not
quoted.

## What was run

```bash
CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
  cargo build --release --features research-sigf4 --example homogeneous_mq_counts
python3 bounds.py check                                  # the paper's Tables 16, 17, 18 reproduce
python3 counts.py run --counts $CARGO_TARGET_DIR/release/examples/homogeneous_mq_counts \
  --msolve ~/.local/opt/zeebra-ext/bin/msolve --output counts.jsonl --jobs 3
python3 counts.py pack counts.jsonl                      # counts.jsonl.gz, sorted
python3 tables.py counts.jsonl.gz > tables.md
python3 tables.py counts.jsonl.gz --exceedances          # nothing printed: no round above a bound
```

## Files

| file | what | SHA-256 |
|---|---|---|
| `counts.jsonl.gz` | 420 `homogeneous-mq-counts-cell-v1` records, sorted by n, field, seed | `44b6366d5801c28f81ea915438f0398491c141a746772aacaed831d11f2183ee` |
| `tables.md` | every table of the note, rendered by `tables.py` | — |
| `bounds.py` | the paper's bounds: a priori from `m` (`model`), and from a measured initial ideal (`measured`); `check` reproduces Tables 16, 17 and 18 | — |
| `counts.py` | the campaign runner and `pack` | — |
| `tables.py` | the tables and the exceedance scan (`--self-test`) | — |
