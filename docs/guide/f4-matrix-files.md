# F4 matrix files

Capture a pinned matrix once, then replay elimination without computing a Gröbner
basis or regenerating its polynomial system. Files are local cache artifacts; do
not commit generated matrices. This implements the offline-replay path in #646.

## Commands

List identities with `cargo run --example f4_matrix_corpus -- list` (or
`list-large` for the separately gated large set). Use the complete label:

```sh
mkdir -p /buildcache/cargo-target/zeebra-646/tmp
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-646
export TMPDIR="$CARGO_TARGET_DIR/tmp"
export RUSTC_WRAPPER=""
cargo build --release --example f4_matrix_files

"$CARGO_TARGET_DIR/release/examples/f4_matrix_files" dump \
  cyclic-6/grevlex/m31/default /buildcache/cyclic-6.zbf4
"$CARGO_TARGET_DIR/release/examples/f4_matrix_files" replay \
  cyclic-6/grevlex/m31/default /buildcache/cyclic-6.zbf4
"$CARGO_TARGET_DIR/release/examples/f4_matrix_files" sms \
  cyclic-6/grevlex/m31/default /buildcache/cyclic-6.zbf4 > /buildcache/cyclic-6.sms
```

`dump` captures only the named entry and checks its complete pinned fingerprint.
It refuses an existing output path and removes a partial output on a reported
error. `replay` and `sms` load only the archive: their dispatch never invokes the
lazy system generator. Both require the same field, arity, shape, reducer count
and pinned digest as the named entry. Unknown labels and malformed files fail.

Replay uses the entry's current option preset, its structured/unstructured plan,
its echelon/reduced row form, the sparse backend, and its live-entry allowance.
It prints the input digest, output digest and rank. It does not reconstruct
symbolic preprocessing or a final Gröbner basis, and makes no timing claim.
For kernel experiments, load with `read_matrix` and select the backend explicitly.

The large label is `mq-random-14/grevlex/p31x64/default-64m`. Its capture and replay
are expensive and opt-in. Run resource-bounded experiments under
`tools/benchlock.sh`, affinity pinning and an RSS guard as described in the
[benchmarking guide](benchmarking.md). Existing small-corpus walks and benchmark
smoke tests do not load or generate it.

## Native archive version 1

`grobner::f4::macaulay::io::{write_matrix, read_matrix, ReadLimits}` streams the
format with no new dependency. Use buffered file readers/writers and explicitly
flush writers so delayed I/O errors are reported. This is a matrix archive, not a
serialization of `CapturedMatrix`: the basis, critical pairs, option preset,
batch index, completion state and source commit remain external metadata. Keep
the corpus label and producing commit alongside a cache used for research.

All integers below are unsigned little-endian. A **count** occupies eight bytes,
independent of the host's pointer width; an exponent occupies four bytes. A
**string** is a count of UTF-8 bytes followed by exactly those bytes.

| Order | Encoding |
|---|---|
| Magic/version | Seven ASCII bytes `ZBF4MAT` followed by byte `0x01` (eight bytes total) |
| Arity | One count, equal to the reader's const `N` |
| Field identity | One string containing Rust's `type_name::<F>()` |
| Shape | Three counts: rows, columns, total nonzeros |
| Column labels | `N` exponents per column, in original column order |
| Each row's origin | One tag byte (`0` reducer, `1` pair component), basis-index count, pair-index count (zero for reducers), then `N` multiplier exponents |
| Each row's entries | A nonzero-count count, then a column-index count and coefficient string per entry |
| Footer | Sixteen ASCII hex bytes, the existing canonical matrix digest |
| End | EOF; trailing bytes are refused |

Indices are zero-based. Empty rows retain their origin and a zero entry count.
Coefficients use the field's canonical `Display`/`FiniteField::from_str` round
trip, including extension-field representations and wide prime residues.

The reader checks version, field identity and arity before loading matrix data.
`ReadLimits` bounds rows, columns, total nonzeros and each string before allocating
the corresponding buffers. Defaults are 100,000 rows, 100,000 columns, 32,000,000
nonzeros and 4,096 bytes per string; the CLI tightens shape/count limits to the
selected corpus fingerprint. These are allocation-count limits, not a process
RSS ceiling or an elimination fill-in budget.

The reader rejects duplicate column labels, invalid row tags, out-of-range
indices, zero/duplicate/unsorted sparse entries, invalid or noncanonical field
text, inconsistent counts, truncation, digest mismatch and trailing data. The
digest detects accidental corruption and matches the corpus's existing
64-bit-truncated SHA-256 identifier; it is not authentication. An untrusted
origin is not proof of the structured reducer-block invariant. Validate against
the intended corpus fingerprint before structured replay, as the CLI does.

Field identity deliberately distinguishes moduli and representations. Rust type
names are not a stable cross-version ABI: a type rename can invalidate an old
cache even if its mathematical field is unchanged. Regenerate such a cache;
unknown archive versions are rejected rather than guessed. No files or large
binary fixtures are committed, and the existing corpus digests are unchanged.

## SMS export

`write_sms` exports prime-field coefficient matrices in the
[SMS integer/modular format](https://membres-ljk.imag.fr/Jean-Guillaume.Dumas/simc.html):
`rows columns M`, then sorted one-based `row column value` triples, ending with
`0 0 0`. Empty rows and columns are represented by the header dimensions.

SMS does **not** contain the modulus, monomial labels, origins or Zeebra digest.
Configure the receiving tool with the original prime (2,147,483,647 in the command
above); otherwise it can interpret the same integers in the wrong field. Wide
prime residues are written in full decimal form, but the receiving tool may have
its own width limit. Extension fields are refused before writing, since their
representation integers do not have modular integer arithmetic. Use the native
archive for extension-field replay.

## Validation and CI

```sh
cargo test --lib grobner::f4::macaulay::io
cargo test --example f4_matrix_files
cargo test --test documentation
```

The example has `test = true` in `Cargo.toml`, so the existing debug/release
Nextest CI jobs run its dispatch and real-capture/replay tests. Library tests
cover field representations, sparse invariants, read limits, malformed input,
output failures and elimination agreement. The large corpus remains opt-in.

## Signature claim matrices

Use `signature_matrix` to compare kernels on one signature batch (#1952).
It uses default features. A one-worker capture enables the parallel claim
schedule and forces admission to the field's lane from the first batch.
Batch numbers start at **1**, counting only rounds with selected targets.
Replay loads the file without regenerating the system.

```sh
cargo build --locked --release --example signature_matrix
bin=${CARGO_TARGET_DIR:-target}/release/examples/signature_matrix
dir=$(mktemp -d)
"$bin" dump mq12 "$dir/mq12.zbsig" 3
"$bin" replay mq12 "$dir/mq12.zbsig" 5
"$bin" single mq12 "$dir/mq12.zbsig" 5
"$bin" band mq12 "$dir/mq12.zbsig" 5
```

`replay` uses the recorded band decision. `single` runs the same claim
schedule with band sweeps disabled. They coincide for an unbanded input.
`band` forces the four-row sweep on a 31-bit capture, including batches
the sparse-share gate skipped. It refuses the small lane. The header's
`band` flag always describes the capture. The `replay_band` line gives
the setting actually tested. Neither the file nor pivot storage changes.
Each replay command runs one verification pass before sampling and checks, on
every pass, the leading column of each nonzero result (`pivots differ`),
then the kind and every column/coefficient pair of each result
(`reduced rows differ`), then the product total. A mismatch fails the
command. Every command prints a `captured` line, and the replay commands
also print a `replayed` line, of the form
`rows=R pivots=P pivot_sha256=… output_sha256=…`; the replayed line is
computed from the rows the kernel just produced, so equal lines show
matching pivots and output. `Snapshot::replay` returns those rows in
`Replayed::answers`. Use an odd sample
count for the median (upper middle for even counts).

Both clocks cover phase A through the end of the cascade, including
worker startup. They exclude building the reducer block, copying the
capture, checking answers, promotions, fallback and settling the batch.
The reported products count nonzero coefficient products.
`input_bytes/product` divides the sparse input payload (two u32 words
per entry) by products. It excludes signatures, column labels and
results. It cannot measure memory traffic or account for pivot reuse.
Ratios are omitted for zero products.

`first_ns` is the verification pass's clock: the one replay pass that
meets the rows cold, as the engine's does. `median_ns` is over the
passes after it. The last line counts what one pass addresses, by
reducing each target in column order against the reducers its signature
admits and the elements found before it, and failing unless that gives
the captured rows (`Snapshot::stream`). `pivot_bytes/product` is the
applied pivots as the lane stores them, `cells/product` the accumulator
cells they address (a dense pivot's zeros included), and
`streamed_bytes/product` the pivot bytes plus one read and one write of
each cell. The ratios divide by `stream_products`, the count's own
products, which can fall below the kernel's: the kernel clears reducer
columns before it applies new elements, and may clear one twice. It is
a count of addressed bytes, not measured memory traffic.

Under `--features research-sigf4` the command `overhead CASE - ROUNDS`
times whole runs with no observer, with an observer that offers no
sink, and with a sink that selects no batch, in rotating order
([what it read](../research/2171-replay-clock.md)).

For a custom fixture, return a `grobner::signature_capture::CaptureSink` from
`SignatureBatchObserver::capture` and use `sig_f4_observed` with
`parallel_cascade` enabled. The hook copies only selected completed
claim kernels in grevlex on small and 31-bit lanes with
`shared_lane_reducers` off. Its allocations are outside the live budget.
A snapshot describes the claim even if a later promotion causes the
engine to redo that batch. A new kernel can consume the public
`Snapshot` rows and compare against `answers` in target order.

Use trusted local files from the same build. The separate `ZBSIG001`
format starts with those eight bytes followed by the case string and
`Snapshot` in bincode 1 fixed-width little-endian encoding. It retains
the column exponents in order, each row's shifted signature, canonical
sparse entries, the result rows, field, cell width, worker count, band
decision, batch number, products and engine clock. The file is created
exclusively. See the [fixture list](../../research/1952-signature-matrix/README.md).
