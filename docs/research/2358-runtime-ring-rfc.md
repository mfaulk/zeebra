# RFC: a ring chosen at run time — one dispatch, a façade, and a process-state GF(p^k) (#2358)

**Verdict:** adopted. `PolynomialRing` is a façade over one shared (field, width) dispatch and not a second polynomial type; a runtime `GF(p^k)` keeps its modulus as process state inside the engines while façade elements carry their ring as plain data; the façade's code and tests stay out of the library's test harness.

**Status:** RFC, 2026-12-25. Documents only: nothing under `src/` or `bindings/` changes here. The
prototype is on the branch `proto/2358-runtime-ring` (`f09eebe3`, then `bb04887c`) and is not for
merge.
**Measured at:** `b8a9e3baa6efbea66f80c527b1ee1eb1f6aa9353` (the baseline rows),
`f09eebe3cf244412d3b5d367ca37a351db2cafed` (the prototype with one width list, 56 pairs) and
`bb04887c4e7064bd039f87fc083798378629311a` (the prototype with a list per class of field, 44
pairs); each table says which. 2026-12-25 UTC. Apple M4 Pro laptop (14 cores, 48 GB), macOS
15.7.3 arm64, rustc 1.95.0, unpinned, with another session's builds running throughout (load
average 5 to 10). **Development figures.** Counts of instantiations and file sizes are exact and
repeat; wall, CPU and peak memory are single reads that moved by tens of percent with the load.
**Across profiles:** §3's first table is the `dev` profile under CI's settings
(`CARGO_PROFILE_DEV_DEBUG=0`, `CARGO_PROFILE_DEV_CODEGEN_UNITS=64`, `CARGO_INCREMENTAL=0`, four
jobs), as [`2167-harness-memory.md`](2167-harness-memory.md) reads the harness. Its second table
is `[profile.release]` (thin LTO, 16 codegen units, six jobs). No ratio is taken across the two.

The issue asks three questions. The answers:

1. **A wrapper, over one dispatch.** Every engine is generic over the variable count `N` and the
   field `F` at compile time, so a second, dynamic polynomial type would still have to be
   converted to `MultivariatePolynomial<N, F>` behind a `match` over widths before any engine
   ran. The `match` is the thing to share. The prototype replaces the six that exist with one
   dispatch, and builds `PolynomialRing` on it (§1).
2. **Process state in the engine, context at the façade.** A context-carrying element cannot
   implement `FiniteField` as the engines require it, so a runtime `GF(p^k)` is one type with its
   modulus in process state, as `RuntimePrimeField` is. The single-modulus contract is not
   acceptable as something a notebook user sees, and it does not have to be seen: a façade element
   holds its ring and plain residues, never a field element, and the dispatch owns the lock (§2).
3. **The dispatch is free until something is compiled through it, and then it costs the whole
   grid.** With a width list per field it compiles what the private copies compile, pair for pair.
   One test through it inside the library's test harness added 324,631 instantiations and 2.7 GiB
   to a compile that reads 18.7 GiB here against #2167's target of about 10. As its own test
   binary the same test is a 3 GiB compile (§3). So the façade lives outside the library's
   default build, and its tests outside the harness (§4).

## 1. One dispatch, and a façade over it

### What exists

Six `match`es over a variable count, in two front ends, at `b8a9e3ba`:

| Where | What it picks | Widths |
|---|---|---|
| `src/bin/zeebra/main.rs`, `register!` | `with_instantiation::<N, RuntimePrimeField>` | 1 to 14 |
| `src/bin/zeebra/main.rs`, `series!` | `Monomial::<N>` for the Hilbert series | 1 to 14 |
| `src/bin/zeebra/wide.rs`, `widths!` (the Python package includes this file by path) | `run_over::<N, F>` for Goldilocks, BN254 Fr, BLS12-381 Fr | 1 to 10 |
| `bindings/python/src/lib.rs`, `widths!` | `run_over::<N, RuntimePrimeField>` | 1 to 14 |
| `bindings/python/src/ideal.rs`, `widths!` in `run_runtime` | `run::<N, N + 1, RuntimePrimeField>` | 1 to 14 |
| `bindings/python/src/ideal.rs`, `widths!` in `run_wide` | `run::<N, N + 1, F>` | 1 to 10 |

Beside them are three chains that turn a modulus in decimal into a field type (`wide::run`,
`ideal::dispatch`, and `algebra::dispatch` in #2361's open pull request #2390), and one lock:
the Python package's `with_modulus`, which makes `RuntimePrimeField::replace_modulus` sound on
the stated assumption that "this module is the field's only user in the process". The library's
own `dispatch!` over the built-in pairs (`src/grobner/external/zeebra.rs`) is a seventh `match`,
left alone here: it is a solve entry point, and its pairs are compiled types, not a runtime field.

Three pull requests in one night each added to this (#2383, #2387, #2390). #2387's `eliminate`
shows the pressure: the library's `eliminate::<N, K, _>` answers in a ring of `K` variables, which
would need every pair `(N, K)` compiled, so the binding rebuilt the construction at the one width
`N`.

### Why not a second polynomial type

A polynomial type with its arity and field held at run time would need its own arithmetic,
parser, printer and orders, and would still reach F4, FGLM, the ideal operations and the solver
only by conversion into `MultivariatePolynomial<N, F>`, at a width chosen by a `match`. It removes
no dispatch and adds a second implementation to keep in agreement with the first. The reference
checks of this track (#2345) would have to run twice.

### The dispatch

The prototype's whole mechanism (`src/ring.rs` at `f09eebe3`):

```rust
pub trait RingJob {
    type Output;
    /// `M` is `N + 1`, for an operation that adds a variable.
    fn run<const N: usize, const M: usize, F: KnownOrder>(self) -> Self::Output;
}

pub fn at_width<F: KnownOrder, J: RingJob>(width: usize, limit: usize, job: J) -> Option<J::Output>;
pub fn with_ring<J: RingJob>(field: Field, width: usize, job: J) -> Result<J::Output, RingError>;
```

`Field` is a value: a prime up to `2^31 - 1`, or one of the three wide fields. `with_ring` picks
the field type, takes the runtime-modulus lock when the field is a runtime prime, and calls
`at_width`, which holds the one `match`. A job is a struct with one generic method. All of it is
generic, so the library compiles nothing for it; each job is compiled in the crate that writes
it, once per (field, width) the dispatch lists.

Stable Rust cannot write `N + 1` in a const argument, which is why the pair `(N, M)` is in the
trait: saturation, quotient, intersection and radical membership all add one variable.
`ideal.rs`'s `run::<N, M, F>` already has exactly this signature.

What the prototype did with it:

- The command line's three matches became three jobs. On three small inputs (GF(65521), BN254 Fr,
  GF(32003)) the binary's output is byte-identical to the baseline's.
- The Python package's three matches became two jobs, and its `with_modulus` and field chain went
  away: `bindings/python/src/ideal.rs` 507 to 455 lines, `lib.rs` 465 to 440. This port was
  type-checked only (`cargo check` in `bindings/python`); the package was not built or run.
- A `PolynomialRing` in 200 lines: a field, variable names and an order behind an `Arc`, with
  `parse`, `Display`, `add`, `mul`, `groebner_basis`, `saturate` and the command line's solve, each
  a job. `tests/proto_ring_facade.rs` holds rings over GF(7) in `x, y` and GF(11) in `s, t, u` at
  once and uses them alternately; computes a basis and a saturation at 2 and 5 variables over
  GF(32003) and BN254 Fr; and gets a typed error, not a panic, at 15 variables.

### What the prototype got wrong, and the implementation must not

`at_width` has one list, 1 to 14, and checks a field's shorter limit at run time. A run-time check
does not stop the compiler: every arm is instantiated, so the wide fields were compiled at widths
11 to 14 as well, 56 (field, width) pairs where the private copies compile 44. The release binary
grew from 92.8 to 103.7 MB. **The width list is a property of the field's type**, one list per
class of field, as the two private `widths!` calls have it. `bb04887c` is the prototype with that
fixed, and §3 reads both.

### What the dispatch does not cover

- **A pair of unrelated widths.** `(N, N + 1)` is the only pairing. An operation that answers in a
  ring of `K < N` variables is written at the one width `N`, as #2387's `eliminate` is, and the
  façade drops the variables from the names it prints.
- **The 64-bit primes compiled at fixed widths** (`ZeebraSolver::built_in_instantiations`). They
  stay the solver's, as `docs/guide/python.md` (*Fields*) says today.
- **Arity past the lists.** "Runtime arity" means 1 to 14 for a prime up to `2^31 - 1` and 1 to 10
  for a wide field. Past that the answer is a typed error. Each further width is one more copy of
  both engines for each field (§3), so the lists stop where they do for a measured reason, and
  widening them is a decision with a price, not an oversight.

### Elements

A façade element holds its ring and the polynomial as plain data. The prototype holds canonical
text, which is what both front ends pass today; the implementation should hold exponent vectors
and canonical residues, and convert inside the job. Either way an operation through the façade
pays a conversion each way, which is the same order of work as an addition and far below a basis.
It is the wrong tool for a loop of ring arithmetic, and the const-generic types remain the route
for that. #2361's pull request reached the same shape independently for field elements,
polynomials and matrices: Python holds integers, and "every value crosses as canonical decimal
residues".

## 2. A runtime GF(p^k)

### Why the element cannot carry its context

The engines are generic over `F: FiniteField`, most of them with `KnownOrder` as well. That
contract has no place for a context:

- `Ring` requires `Copy`, so an element cannot own a shared context; it could at most hold a
  `&'static` to a leaked one.
- `Zero::ZERO` and `One::ONE` are associated constants. Zero and one exist before any field is
  chosen.
- `FiniteField::new(u64)`, `from_str` and `random` are associated functions: they make an element
  from nothing, so they have nowhere to read a modulus from but the type.
- `KnownOrder::order_limbs()` and `characteristic_limbs()` return `&'static [u64]` for the type.

A context-carrying element therefore needs a different trait, and every engine, lane and kernel
generic over the present one would have to be rewritten against it. That is the code this track
may not edit while M45 runs (#2345), and the cost would fall on the fields that need no context. **Process state is the only
runtime field the engines can run over unchanged.** A middle road, a type with a const "slot"
parameter so that a few runtime fields coexist, multiplies the instantiations by the number of
slots, which §3 prices.

### What `RuntimePrimeField` learned

From #1315, #1742 and #1344, as `src/fields/runtime_prime.rs` and
[`finite-fields.md`](../guide/finite-fields.md) (*A prime chosen at run time*) record them:

| Lesson | Source |
|---|---|
| Each compiled (prime, width) pair is another copy of F4 and FGLM: about 10 s of release-build CPU and 0.6 MB. No grid of compiled primes reaches an arbitrary one, so one type serves them all. | #1315 |
| The modulus is read from a plain static, not an atomic. LLVM does not hoist an atomic load out of a loop, and with atomics F4 on Katsura-9 ran 1.8x slower than over the const-generic fields. The price is that `set_modulus` is `unsafe`. | #1315 |
| With the modulus a load and not a constant, x86's back end compiles each `x >= p` correction to a branch that mispredicts on random residues: Cyclic-7 ran 2.5x slower on x86-64 and no slower on AArch64. The corrections are `select_unpredictable`. | #1742 |
| Elements are canonical residues, so `ZERO` and `ONE` are constants under every modulus. | #1315 |
| A long-lived process needs `replace_modulus`, whose contract adds that no element made before the call is used after it: an element does not record its modulus, so a stale one is read as a residue of the new field, possibly unreduced, with no error. | #1344 |
| Deserialization is the one path around a constructor, and validates the residue. | #1315 |
| The elimination lanes take their modulus at run time, so the runtime field builds them by value and reaches the lanes a compiled prime of the same size does ([`small-prime-panel.md`](small-prime-panel.md) §5). A read through it is still the shipped binary's figure at that prime, not a compiled-in field's ([`m38-g-reads.md`](m38-g-reads.md) §7). | #1315 |

All of it carries to an extension, and the fourth and fifth rows decide the contract below.

### The prototype

`src/fields/runtime_extension.rs` at `f09eebe3`, 284 lines: `p` below `2^31`, degree up to 8, the
characteristic, degree and modulus polynomial in a plain static, the element a fixed `[u32; 8]`
whatever the degree, so zero and one need no parameters. It implements `FiniteField` and
`KnownOrder` and nothing else was changed for it.

`tests/proto_runtime_extension.rs` sets it to GF(13^4) with the modulus of the crate's
`Gf13Pow4` and compares the two: 2,000 random pairs under `+`, `-`, `*`, `/` agree, and F4's
reduced grevlex bases agree term for term on two systems of dense random quadrics in six
variables (six equations, a basis of 39; seven, the unit ideal). F4 took 0.70 of the
const-generic type's time on both (4.9 against 6.8 ms and 5.4 against 7.8 ms, best of three,
release, AArch64). These are milliseconds on a laptop; read it as "not slower", not as a ratio.
Both elements are 32 bytes.

It is a prototype in these ways, each an item for the implementation: the modulus is not checked
for irreducibility; its corrections are plain `if`s, which is #1742's defect waiting on x86-64; it
has no text form for an element; and a degree-2 field carries six unused words in every element.

### The contract, and whether a notebook user can live with it

Not as it stands. `RuntimePrimeField`'s contract is right for a command that reads one prime and
exits. A notebook user holds `GF(7)` and `GF(49)` in two variables and expects both to keep
working; with field elements in their hands, the second assignment silently turns the first into
wrong numbers. `unsafe` in Rust and silent corruption in Python is not a contract for that
audience.

They never need to see it. The façade's elements are plain data with a ring handle (§1), so
nothing a user holds depends on the modulus in force. `with_ring` takes a read lock to run a job
under the modulus already set and a write lock to change it, and a job returns plain data and
joins its workers before it returns. That is the Python package's `with_modulus` moved into the
library, where it can be true: today its safety comment assumes the package is the field's only
user in the process, which a second front end in the same process would falsify. The prototype's
façade test does what the bare field forbids, an element made under 7 used after the modulus
moved to 11 and back, and passes.

What the user does see: calls over different runtime fields do not overlap in one process (one
waits for the other; calls over the same field run side by side, and the wide fields never wait),
and each change of modulus leaks a few machine words. The Python guide already states the first.
A workload that wants many primes at once in one process, a CRT lift for instance, is served by
processes, or by the const-generic types from Rust.

**Decision.** `RuntimeExtensionField` is one type with process state, under `RuntimePrimeField`'s
contract and lessons, with the modulus checked irreducible and defaulted from the Conway table of
#2350 where it has an entry (subject to #2381) and from `src/poly/univariate/irreducible.rs`
otherwise. Only the dispatch sets it. The runtime prime and the runtime extension share one lock
discipline in `with_ring`.

## 3. What the dispatch costs

Each (field, width) pair through which an engine is reached is a copy of both engines. The
question is whose compile carries the copies.

**Debug, CI's settings, four jobs: the one rustc named, alone.** "Pairs" is the number of (field,
width) pairs the row compiles through the dispatch.

| Build | Commit | Pairs | rustc wall | Peak RSS | Instantiations | Artifact |
|---|---|---:|---:|---:|---:|---:|
| Library test harness | `b8a9e3ba` | 0 | 211 s | 18.74 GiB | 2,549,341 | 2,369 MiB |
| Library test harness with one test through the dispatch | `f09eebe3` | 56 | 226 s | 21.41 GiB | 2,873,972 | 2,768 MiB |
| The same test as its own integration test binary | `f09eebe3` | 56 | 58 s | 3.45 GiB | 509,196 | 380 MiB |
| The same, with a list per class of field | `bb04887c` | 44 | 56 s | 2.92 GiB | 408,205 | 308 MiB |
| Library rlib, dispatch generic and unused | `f09eebe3` | 0 | 60 s | 7.73 GiB | 900,706 | 1,297 MiB |
| Library rlib with the non-generic façade compiled in | `f09eebe3` | 56 | 104 s | 11.46 GiB | 1,447,224 | 2,103 MiB |
| The same, with a list per class of field | `bb04887c` | 44 | 104 s | 10.33 GiB | 1,344,022 | 1,947 MiB |

**Release, six jobs: `cargo build --release --lib`, then `--bin zeebra`.** Wall, CPU and peak RSS
are of the whole cargo command (the peak is its largest rustc). The baseline library row is a cold
build that also compiled the dependencies; the library's own unit was 300 s of its 305.

| Variant | Commit | Pairs | Library: wall, CPU, peak | rlib | Binary: wall, CPU, peak | Binary |
|---|---|---:|---:|---:|---:|---:|
| Baseline: the private copies | `b8a9e3ba` | 44 | 305 s, 1,261 s, 9.9 GiB | 471 MiB | 319 s, 1,722 s, 7.1 GiB | 92.75 MB |
| Shared dispatch, one width list | `f09eebe3` | 56 | 217 s, 853 s, 9.7 GiB | 472 MiB | 388 s, 2,095 s, 7.5 GiB | 103.69 MB |
| Shared dispatch, a list per class of field | `bb04887c` | 44 | 217 s, 700 s, 8.3 GiB | 472 MiB | 234 s, 1,203 s, 6.9 GiB | 92.75 MB |
| Non-generic façade compiled into the library | `f09eebe3` | 56 | 278 s, 1,150 s, 14.3 GiB | 746 MiB | 174 s, 879 s, 8.8 GiB | 89.36 MB |

Reading them:

- **The mechanism is free, and sharing it costs nothing.** Generic and uninstantiated, the
  dispatch adds under 1 MiB to the rlib and nothing to the harness. With a list per class of
  field the release binary is 92,746,768 bytes against the baseline's 92,753,216, 6,448 fewer, and
  its output on the three inputs of §1 is byte-identical. Those two rows compile the same
  instantiations, so the distance between their binary steps (1,722 and 1,203 s of CPU) is the
  load on the machine, and is how far any single timing in this table can be trusted.
- **A run-time limit is not a compile-time one.** The one-list row is §1's mistake: twelve pairs
  nobody asked for, 10.9 MB and about a fifth more build.
- **A pair costs what [`2167-harness-memory.md`](2167-harness-memory.md) said it costs.** The
  56-pair test binary is 9,093 instantiations and 63 MiB of peak a pair, against that note's
  "about 9,000 instantiations and 62 MiB". Inside the harness the marginal pair is cheaper, 5,797
  instantiations and 49 MiB, because the harness already compiles part of each. In the release
  binary a pair is 0.9 MB.
- **One test is the whole grid.** A `match` on a run-time width cannot be pruned, so a single test
  that calls through the dispatch instantiates every arm. In the harness that was 12.7% more
  instantiations and 2.7 GiB at 56 pairs; 44 pairs were not read there, and pro rata would be
  about 2.1 GiB.
- **Against #2167's budget there is nothing to spend.** The target is a harness under about
  10 GiB on four jobs. It reads 18.74 GiB here at the baseline, up from 16.64 GiB and 2,280,437
  instantiations at `1f5c9f30` a day earlier (this machine and these settings; the bench host
  read 14.1 where this laptop read 16.6). So the dispatch's share of the harness must be zero:
  **no test in the library's test harness reaches it.** Its tests are integration tests, where
  the same instantiations are a 3 GiB compile of their own.
- **A non-generic façade inside the library is paid by every build of the library.** In debug:
  1.5 to 1.6 times the instantiations, 73% more rustc wall, 2.6 to 3.7 GiB more peak and 650 to
  800 MiB more rlib, for every example, benchmark and test binary that links it, whether or not
  it uses a ring. In release: 61 s more wall, 4.6 GiB more peak and 274 MiB more rlib than the
  same library without it. The binary step is then the cheaper one, since the copies are already
  compiled, so for the one binary the total is no worse (452 against 605 s). The objection is not
  the total. It is that the library stops being the cheap build for everything that is not the
  binary.

Not measured: the Python extension module's build (its three matches are the same instantiations
in a third artifact, and it was only type-checked here); anything on Linux or x86-64; CI's hosted
runner; an optimized test harness; a repeat of any row.

## 4. Where it lives, given #1302

Nothing here decides the split. Under either outcome:

- **The dispatch** (`RingJob`, `at_width`, `with_ring`, `Field`) is generic, depends on `fields`
  alone, and costs nothing uninstantiated. It belongs with the fields: in the library today, and
  in #1302's `zeebra-core` if the crate is split as proposed.
- **`PolynomialRing` and its jobs** are non-generic code that reaches F4, FGLM, the ideal
  operations and the solver, so they sit above the engines, and §3 says they must not be in the
  default build of anything the test harness or the examples compile. **Today: in the library
  behind a feature that is off by default**, turned on by the `zeebra` binary and the Python
  package, with its tests in an integration test that requires the feature. **After a split: its
  own crate above the engine crate**, which the binary and the Python package depend on, and
  which the `zeebra` façade crate of [`workspace-split.md`](workspace-split.md) may re-export
  behind the same feature. It should not go into that façade crate unconditionally, for the
  reason it should not go into the library unconditionally.
- **`RuntimeExtensionField`** is a field: `src/fields/`, beside `runtime_prime.rs`.

The feature gate and the later crate boundary fall on the same line, so the move is a rename.

## 5. What follows

Filed as sub-issues of #2345, in order:

| Issue | What | Blocked by |
|---|---|---|
| #2392 | One shared (field, width) dispatch; the command line and the Python package become jobs for it | #2361 |
| #2393 | `PolynomialRing` and `RingElement`, behind a feature | #2392 |
| #2394 | `RuntimeExtensionField` | — |
| #2395 | GF(p^k) through `PolynomialRing` and the command line's reserved `p^k/m` line | #2393, #2394 |
| #2396 | Ring objects and extension fields in the Python package | #2395 |

#2361 and #2389 follow this verdict without change: both pass plain residues or text across the
boundary and compute under the package's lock, which is the shape §1 and §2 adopt. #2392 then
folds their dispatches into the shared one.

Open, and left open: whether to cut the grid by padding (serving `n` variables at the next
compiled width, one of #1315's three options, never measured), and whether the lists should grow
past 14 and 10.

## Reproduction

The prototype branch carries everything: `src/ring.rs`, `src/fields/runtime_extension.rs`, the
ported front ends, `tests/proto_*.rs`, and under `research/2358-runtime-ring/` the two scripts
that took the rows and `log.txt`, the raw reads with every artifact's size in bytes (added at
`7f980185`, which changes no source). The features `proto-ring-facade` (the non-generic façade in
the library) and `proto-ring-harness-test` (the dispatch test inside the harness) select the
variants. Each script's header lists the command for each row.

```sh
git switch --detach bb04887c        # or f09eebe3, or b8a9e3ba for the baseline rows
export SCRATCH=<a directory outside the worktree>
research/2358-runtime-ring/debug-row.sh H1 "--crate-name zeebra --edition=2021 src/lib.rs" zeebra \
    cargo test --lib --no-run --features proto-ring-harness-test
research/2358-runtime-ring/release-row.sh R1-bin cargo build --release --bin zeebra
```

The debug rows use a `RUSTC_WRAPPER` that runs the one rustc under `/usr/bin/time -l` with
`-Zdump-mono-stats` (`RUSTC_BOOTSTRAP=1` on the stable compiler), after
`research/2167-harness-memory/wrap.sh`. One cargo command ran at a time.
