# src/grobner

Gröbner bases and polynomial-system solving. Find the existing piece here before adding one.

| Subsystem | Where | Start at |
|---|---|---|
| Conventional F4 (matrix batches) | `f4/` | `f4/mod.rs` (`f4_run`), `f4/options.rs` and `f4/options/` |
| Signature F4, the default graded engine under `GradedEngine::Adaptive` | `sigf4/` | `sigf4/dispatch.rs` (routing), `sigf4/engine.rs` |
| Critical pairs and their queue, shared by Buchberger and F4 | `pairs.rs` | |
| Buchberger, and the plain reference version | `buchberger.rs`, `reference.rs` | |
| Order conversion for zero-dimensional ideals | `fglm/` | `fglm/mod.rs` |
| Solving: basis, conversion, roots | `solve.rs`, `solve_zero_dimensional.rs` | |
| Choosing a route and reporting its cost | `planning/` | `planning/policy.rs` |
| Splitting a system into variable components | `decompose.rs` | |
| Resultants, Hilbert functions, saturation and quotients | `resultant.rs`, `hilbert.rs`, `ideal_operations.rs` | |
| Syzygies, cofactors (`lift`), membership in a submodule of a free module | `syzygy.rs` | `docs/research/syzygy-module-encoding.md` |
| GF(2) point solving by enumeration | `gf2_points/` | |
| System transformations and weight detection | `transform/`, `weight_detector/` | |
| Benchmark families (Katsura, Cyclic, MQ, …) for tests and measurements | `benchmark_systems.rs` | |
| Step-counted checkpoints, shared by F4, FGLM and resultants | `step_checkpoint.rs` | |

Not engine code, though it lives here:

- `external/` drives other engines (msolve, Singular, Groebner.jl, grobx, …) as subprocesses
  through one trait, `ExternalSolver` in `external/contract.rs`, plus the comparison board and
  corpus. The `zeebra` command line also runs through its adapter, `external/zeebra.rs`.
- `differential/` is differential testing against Singular; its fixtures are test data.
- `record/` is the JSON record of an experiment.

Working here:

- **Contention.** `f4/`, `sigf4/engine.rs`, `sigf4/mod.rs`, `f4/options.rs` and this directory's
  `mod.rs` are edited by most engine pull requests. Keep diffs in them small, and rebase and
  re-run CI before merging: two green pull requests have merged into a broken `main` here.
- **Two option surfaces.** A signature-engine knob exists on `SigF4Options` and as a
  `signature_*` mirror on `F4Lanes` or `F4Reduction`, copied in `sigf4/dispatch.rs`. Add both.
- **Instruments.** Prefer an observer (`f4/observer.rs`, `BatchObserver`) to a `cfg` block inside
  an engine body. In the signature engine, add a hook to `sigf4/recorder.rs`: a trait with no-op
  defaults on the zero-sized `Off`, and the feature's `cfg` only on the alias that picks the
  instrument. Stage marks (`team_idle::stage`, `enter`, `wait`) compile in every build and need no
  `cfg` at the call site. A `research-*` feature names its owner issue in `Cargo.toml` and leaves with its
  study (`docs/guide/development.md`, *Retiring a research instrument*).
- **Tests.** Code and tests gated on a `research-*` feature compile only under it, and PR CI runs
  no research set. Before pushing a change to gated code, run that feature's commands from
  `tools/ci-research.sh`, unfiltered.
- **Cost traps.** `normal_form` prepares the whole basis on every call; prepare once outside a loop.
