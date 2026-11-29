![Zeebra](./zeebra.jpg "Zeebra is ZEro knowledge algeBRA")

# Zeebra

[![CI](https://github.com/mfaulk/zeebra/actions/workflows/rust.yml/badge.svg?branch=main&event=push)](https://github.com/mfaulk/zeebra/actions/workflows/rust.yml)

**High-performance computational algebra for cryptographic security analysis.**

Many cryptographic constructions are secure only if some system of polynomial equations over a
finite field is infeasible to solve. Writing a hash function or signature scheme as such a system
makes its security measurable: you can track how the cost of solving grows with the number of
rounds, or recover a solution when one is within reach. Zeebra's long-term goal is to automate
this kind of algebraic security analysis. Today it is the engine such analysis needs, not a turnkey
attack tool.

Zeebra is a Rust library. It provides arithmetic in prime fields from 31 bits up to the BN254 and
BLS12-381 scalar fields, as well as binary and extension fields. On top of that it offers
polynomial arithmetic, dense and sparse linear algebra, Gröbner bases (Buchberger, F4, FGLM), and
[polynomial system solving](docs/guide/solving-systems.md). Recovered solutions are checked against
the original equations. Gröbner computations take explicit memory, matrix-size and time limits, so
an infeasible instance returns a typed error instead of exhausting the machine.

The planner's `PlanBudget::max_elapsed` gates retries and fallbacks; its first attempt always
starts. It does not tighten F4's separate cooperative `max_wall_time` limit, and passes no deadline
to FGLM. A direct caller can bound or cancel one conversion with `FglmControl`. Use an external
supervisor to bound the complete solve; see the
[planner budget contract](docs/guide/solving-systems.md#letting-the-solver-choose).

## Applications

**Hash functions.** Arithmetization-oriented permutations such as Poseidon, Poseidon2 and Griffin
choose their round counts from estimated algebraic attack costs. Zeebra lets researchers measure
those costs on reduced-round instances, as in this
[Griffin FreeLunch study](docs/research/griffin-freelunch.md).

**Zero-knowledge proofs.** Zeebra can [import R1CS](docs/guide/r1cs.md), check assignments, and
expand constraints into polynomial systems. Solving those systems addresses questions such as
whether a witness is uniquely determined, or whether a circuit admits solutions it should not.

**Post-quantum cryptography.** Multivariate schemes rest on the hardness of MQ and MinRank
problems. Solving small and reduced instances tests the complexity estimates behind parameter
choices. Gröbner-basis attacks threaten some schemes and not others, and measurement helps show
which.

## Quickstart

Zeebra builds on stable Rust 1.91 or newer.

```sh
cargo build
cargo test
cargo run --release --example quickstart
```

Find every point in `GF(13)²` where `x + y` and `xy − 1` both vanish:

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{fields::Zp13, grobner::solve, MultivariatePolynomial};

let vars = ["x", "y"];
let system = vec![
    MultivariatePolynomial::<2, Zp13>::parse("x + y", vars).unwrap(),
    MultivariatePolynomial::<2, Zp13>::parse("x*y - 1", vars).unwrap(),
];

let mut rng = StdRng::seed_from_u64(0);
for point in solve(&system, &mut rng) {
    println!("x = {}, y = {}", point[0], point[1]);
}
```

Swap `Zp13` for `Bn254Fr` to run the same code over BN254's 254-bit scalar field. The
[Gröbner basis guide](docs/guide/grobner-bases.md) explains the machinery.

## How Zeebra compares

Singular, Magma, msolve and Groebner.jl are mature, fast Gröbner-basis systems. Zeebra differs
from them in four ways:

- **Cryptographic fields.** Singular and msolve limit prime characteristic to below 2³¹. Zeebra
  runs F4, FGLM and solving over 64-bit primes and over the BN254 and BLS12-381 scalar fields.
- **A library, not a system.** Zeebra is plain stable Rust, with no C dependencies and no external
  algebra system. It is MIT-licensed; Singular, msolve and Groebner.jl are GPL, and Magma is
  commercial.
- **Explicit budgets.** Resource limits are part of the API contract.
- **Evidence.** Published measurements name their commit and can be reproduced. Shared benchmark
  problems are checked for ideal equivalence across engines before they are timed.

The [corpus lineage contract](docs/research/corpus-lineage.md) defines instance provenance and
evaluation splits. Validate a catalog with `python3 tools/corpus_lineage.py validate CATALOG.json`,
or check for leakage with `python3 tools/corpus_lineage.py check CATALOG.json SPLIT.json`.
The [retained-corpus audit](research/corpus-lineage/README.md) records known relationships and
unresolved metadata without running solvers. The [M34 public application panel](research/m34-public-corpus/README.md)
admits exact SymbolicData systems and two generated application families (Chandrasekhar H-equation,
multisite phosphorylation) as lineage-checked catalog records, and the
[controlled structural families](research/m34-structural-corpus/README.md) add seeded generators
that each vary one structural property.

Zeebra is competitive but does not lead. It has outperformed Singular on benchmarks such as
Katsura-11 and random MQ systems. In the
[latest integration report](docs/MILESTONE-COMPETITIVE-BENCHMARKING.md#172-competitive-scoreboard)
(M33), grobx stays 1.08–1.48× ahead at one worker on wide primes (2.35× on a held-out random MQ
row), and msolve 1.9–2.8× ahead on MQ10 at 4–8 workers. Zeebra beat msolve on Katsura-11 at 8 workers, but that win did not
hold on the held-out rows. The [competitive board](research/competitive/COMPETITIVE.md) records
every attempt, including those that failed or hit a limit. The previous milestone,
[M34](docs/MILESTONE-GENERALIZABLE-SELECTION.md), measured whether choosing among Zeebra's
algorithms per input pays, and looked for one class of systems where Zeebra leads. Its
[integration report](docs/MILESTONE-GENERALIZABLE-SELECTION.md#18-integration-report-m34-i-1046)
found no selection headroom robust enough to build a selector on
([findings](docs/research/m34-selection-findings.md)), and no confirmed competitive class. The
current milestone, [M35](docs/MILESTONE-FINITE-FIELD-COMPETITIVENESS.md), tries to close the
one-worker gap to grobx on prime-field reduced bases by improving the engines themselves: exact
certified zero skipping, carrying signature work into conventional F4, and narrower matrix
storage. Zeebra's exact correctness guarantee is unchanged. Its development-mode
[baseline](docs/research/m35-baseline.md) puts most of the structured-row gap at p ≈ 2³¹, where
grobx's 31-bit lane gains and Zeebra does not. The largest residual gap is dense MQ. The plan was
[amended](docs/MILESTONE-FINITE-FIELD-COMPETITIVENESS.md#21-amendment-1-2026-11-27) on that
evidence: it adds a lane for 31-bit primes (Mersenne31, BabyBear, KoalaBear) and cheaper signature
pair bookkeeping, and scores conditional mechanisms on a regime gate and a dispatch gate. The
31-bit lane's kernel, overflow proof and bit-identical tests are in, opt-in and off by default
([design note](docs/research/31-bit-lane.md)); its timings wait for the bench host. An opt-in
Monte Carlo zero-skipping mode for conventional F4 (`f4_monte_carlo`) returns a distinct result
type that carries its stated error bound, and certification makes its output exact
([note](docs/research/monte-carlo-zero-skipping.md)). It is never a default. A
[profile of the gap M35 left](docs/research/m35-gap-profile.md) counts where the work goes: rows
that reduce to zero take 39–77% of the signature engine's coefficient products on Eco, Katsura and
Chandrasekhar-H, and Chandrasekhar-H 14 stops in final interreduction on a fixed budget, not on
scaling. Making it exact is
not cheap. Even batched as F4 matrices, the final check costs 1.2–1.8× the whole exact solve on
Eco-12, sparse MQ10 and Katsura-11. No batch-level exact check is cheaper than reducing the batch,
so the exact randomized route is closed where the Hilbert count does not apply
([note](docs/research/randomized-zero-acceptance.md)). A research prototype
of FFLAS-style blocked dense elimination on F4's dense residual is in too, not wired into either
engine. Laptop development figures put it only 1.1–1.6× ahead of the lane kernel on that
residual, so the dense-MQ gap is in how much work there is, not in the arithmetic
([note](docs/research/blocked-dense-elimination.md)). The signature engine can also hold its
basis terms as monomial-table ids (`SigF4Options::id_terms`, opt-in), which gives bit-identical
bases. On laptop development rows it lowers peak RSS by 12–54% at unchanged wall
([note](docs/research/sigf4-id-terms.md)). The pinned measurement and the decision on whether to
keep it wait for the bench host. A matrix-level comparison against
FFLAS-FFPACK, SpaSM, M4RI and FLINT (separate processes, verified entry for entry before timing)
has a laptop development read: on pinned F4 batches Zeebra's elimination is ahead of all four. It
is behind on dense small-prime and 64-bit matrices and on GF(2) dense, and the general `Matrix`
rank and product are 4–23× behind. The pinned read waits for the bench host
([note](docs/research/linear-algebra-comparands.md)). A panel of structured rows at BabyBear,
KoalaBear, Mersenne31 and Goldilocks has a laptop development read against grobx for the grevlex
basis, the lex basis and one point. grobx is 2–9× faster on the grevlex basis at the three 31-bit
fields. BN254 and BLS12-381 are capability rows: Zeebra completes every grevlex basis there, and grobx cannot run them
([note](docs/research/ao-field-panel.md)). Conventional F4 can stop on a limit and resume:
`f4_resumable` returns a versioned, checksummed checkpoint, and resuming from it returns the same
reduced basis as an uninterrupted run. A stop between batches resumes on the same trajectory as well
([guide](docs/guide/grobner-bases.md#stopping-on-a-limit-and-resuming),
[note](docs/research/f4-checkpoint-resume.md)). Periodic crash checkpoints and the signature engine
come next.

Licensed under the [MIT licence](LICENSE-MIT).
