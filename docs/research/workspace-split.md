# Splitting the crate into a workspace: design note (#1302)

**Verdict:** pending — measure the harness split before further changes

**Measured at:** `4ab03cca`, 2026-12-02: the module graph and the build times. Apple M4 Pro
laptop (arm64, 14 cores), rustc 1.95.0, shared and unpinned, load 4–10. Not the bench host.
**Scripts:** [`research/1302-workspace-split/`](../../research/1302-workspace-split/README.md).

This is the first acceptance item of #1302: the crate graph, the edges to invert, and the migration
order. Nothing was split, so no build-time gain is measured here.

## Recommendation

1. Take the harness out first. It is 36,000 lines, and only two engine modules depend on it outside
   tests. This makes three packages, not two: the algebra, the harness above it, and the `zeebra`
   facade above both (§4).
2. Measure that step before planning another. Stop there if it does not pay.
3. Do not split fields from linalg. They form a real cycle, and both belong in the core crate.

The build-time case is weaker than when #1302 was filed, and the note cannot settle it (§5).

## 1. The graph today

Line counts leave out `tests/` directories and files named `tests.rs`. Inline test modules are counted.

| Proposed crate | Modules | Lines |
|---|---|---:|
| `zeebra-core` | `fields`, `integers`, `fft`, `poly`, `linalg`, `util`, `rings`, `identities`, `left_scalar_mul`, `macros` | 72,800 |
| `zeebra-grobner` | `grobner` without the harness | 78,500 |
| `zeebra-harness` | `grobner::{external, differential, record}` | 36,400 |
| `zeebra` (facade) | `acir`, `ccs`, `r1cs`, `codes`, the re-exports, the guides | 3,200 |

`uniqueness` landed after `4ab03cca` and is not counted. It calls the engine, so it sits in the facade.

`boolean` (1,500 lines, behind `research-zdd`) refers to no other module. `zeebra-lab`, for the research
binaries, is a separate question: #1300 found that multi-command binaries do not pay.

**The issue's reading still holds.** Outside tests, no module of the core refers to `grobner`. The
`f4` → `external` references #1302 counted are gone outside tests.

## 2. Edges to invert

**Engine to harness, outside tests.** Both modules are corpora, not engine code. Moving them with the
harness removes the edges.

| Module | Lines | Refers to | Gate today |
|---|---:|---|---|
| `f4/matrix_corpus.rs` | 1,418 | `differential::{CaseField, GeneratedSystem, SystemShape}`, `benchmark_systems` | none: public |
| `sigf4/corpus.rs` | 179 | `external::{FieldSpec, Instance, corpus::random_mq_instance}`, `differential::polynomial_to_string` | `research-sigf4` |

`matrix_corpus` has tests that use the engine's private observer, so they need a public hook or must
stay behind as engine tests.

**Engine tests to harness.** `fglm/options.rs`, `f4/tests/live_budget.rs` and `sigf4/dispatch/tests.rs`
read `external::corpus`. They move to the harness crate, or `external::corpus` moves down.

**`benchmark_systems` stays in the engine crate.** F4's and the signature engine's tests use it, and it
refers only to `fields` and `poly`.

**Core tests to engine.** Eleven `grobner` references in the tests of eight files:

| File | References |
|---|---:|
| `fields/runtime_prime.rs` | 1 |
| `poly/multivariate/heap_division.rs` | 1 |
| `poly/multivariate/monomial_hash.rs` | 1 |
| `poly/multivariate/sparse_multivariate_polynomial_arithmetic.rs` | 2 |
| `linalg/gf2.rs` | 1 |
| `linalg/dense/band.rs` | 2 |
| `linalg/concurrent.rs` | 1 |
| `linalg/work.rs` | 2 |

They move to the engine crate. A dev-dependency from the core on the engine is not a way out. Unit
tests would then see two copies of the core's types, the one under test and the one the engine links.
Two doc links, in `fields/mod.rs` and the sparse arithmetic file, become plain text.

**Cycles that stay inside one crate.** `fields` ↔ `linalg` (`concurrent_elimination`, `small_prime_lane`,
`prime31_lane` and `prime64_lane` return `linalg` types), `util` → `linalg` and `poly`, and `f4` ↔
`sigf4` (`GradedEngine::Adaptive` dispatches from `f4/mod.rs`).

## 3. What the boundary costs

**Crate-private API.** A name that crosses a crate boundary must become `pub`, and
`tests/public_api.rs` watches the result. By a text match, 46 of the core's 159 crate-private names
appear in the engine, 19 in the harness, and 15 of the engine's 107 appear in the harness (here
including the two corpora and `benchmark_systems`). Generic
names such as `record` and `insert` match by chance, so these counts are too high. Inherent methods
behind a `pub(crate)` type can be missed, so they can also be too low. The compiler will give the real
list. The existing pattern fits: `unstable` submodules, re-exported `#[doc(hidden)]`.

**Features.** `research-work` gates 40 sites in `linalg`, 18 in `poly` and 44 in `f4`, so it must be
declared in each crate and forwarded. So must `proptest` (32 sites in the core), `research-multirow`
(4 in `linalg`) and `research-lane-census` (2 in `linalg`, more in `sigf4`).

**Inlining.** Generic field arithmetic is instantiated in the crate that uses it, so it inlines across
the boundary as before. Non-generic functions do so only with `#[inline]` or under thin LTO, which
`release` uses. `ci-release` sets LTO off, so its tests may slow down. `tools/vec_census.sh` and the
pinned-kernel A/B that #1302 asks for are the checks.

**Packaging.** crates.io needs a release of each published crate, in dependency order. `exclude`,
`build.rs`'s profile stamp, the MSRV job, the guide doctests in `src/lib.rs`, `bindings/python` and the
four comparand drivers all assume one package.

## 4. Migration order

Each step keeps `main` green and can be the last.

| Step | Change | Check |
|---|---|---|
| 0 | In the single crate: move the two corpora and the test sites of §2, and replace crate-private uses by `unstable` hooks | The module graph script shows no engine → harness edge |
| 1 | Three packages: `zeebra-grobner` (core and engine together), `zeebra-harness`, and the `zeebra` facade, which re-exports every path and keeps the binaries | `tests/public_api.rs`, pinned-kernel A/B, `tools/vec_census.sh`, build times of §5, a publish dry run |
| 2 | `zeebra-core` out of `zeebra-grobner`, only if step 1 paid | As step 1 |

Step 0 is worth doing on its own and needs no quiet window. Steps 1 and 2 do, with a rebase recipe
for open branches.

**Why step 1 is not just one new crate.** The facade must depend on the harness to keep
`zeebra::grobner::external` public, and the harness depends on the engine, so the engine cannot stay in
`zeebra`. The alternative is a two-package split, `zeebra` and a harness above it. That moves less code
but removes `zeebra::grobner::external`, which breaks the public API #1302 says must not change. The
three-package form is the recommendation; the smaller one needs the owner's decision.

## 5. Build times, and what they do not show

One crate, a comment appended to one file, `cargo` run three times per file:

| File edited | `cargo check --lib` | `cargo test --lib --no-run` | `cargo build --release --lib` |
|---|---:|---:|---:|
| `fields/prime_field_64.rs` | 0.8 s | 13.1–13.2 s | 64.1–64.2 s |
| `grobner/f4/mod.rs` | 0.8 s | 13.1–13.3 s | 63.9–64.2 s |
| `grobner/external/mod.rs` | 0.8 s | 13.1 s | 63.8–64.3 s |
| none (cold) | 5.8 s | 120.8 s | 66.9 s |

- **The edited file does not matter today.** Every edit costs a full release build of the crate, so
  editing the harness costs the same as editing a field.
- **The gain from a split is bounded by what the edit leaves untouched.** A harness edit would rebuild
  only the harness. A field edit would still rebuild everything above it, plus a link per crate.
- **`cargo check` gives no reason to split.** It takes under a second.
- **The edits were comments.** The check and test columns are incremental builds, which can reuse
  work that a change to code would not, so read them as lower bounds.
- **Not measured.** The split itself, examples and their thin-LTO links (which #1462 names as most of
  the cold `m34_matrix` build), and the bench host.

**What would decide it.** After step 1, re-run the script with an edit in the harness and one in the
engine. Continue to step 2 only if the harness edit's release build falls well below the 64 s here, and
the engine edit's does not rise.

## Instrument retired

The research features this note names (`research-multirow`, `research-lane-census`) left the tree in
#1303. `6f22e1e7` is the last commit that carried them; build from there to rerun a figure that
needs one.
