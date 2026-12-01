![Zeebra](https://raw.githubusercontent.com/mfaulk/zeebra/main/zeebra.jpg "Zeebra is ZEro knowledge algeBRA")

# Zeebra

[![CI](https://github.com/mfaulk/zeebra/actions/workflows/rust.yml/badge.svg?branch=main&event=push)](https://github.com/mfaulk/zeebra/actions/workflows/rust.yml)
[![crates.io](https://img.shields.io/crates/v/zeebra.svg)](https://crates.io/crates/zeebra)
[![docs.rs](https://docs.rs/zeebra/badge.svg)](https://docs.rs/zeebra)

**High-performance computational algebra for cryptographic security analysis.**

Many cryptographic constructions are secure only if some system of polynomial equations over a
finite field is infeasible to solve. Zeebra is a Rust library for building and solving those
systems, so that the cost of an algebraic attack can be measured instead of estimated.

## What it does

- **Finite fields** from 31-bit primes up to the BN254 and BLS12-381 scalar fields, plus binary
  and extension fields.
- **Polynomials and linear algebra**: univariate and multivariate arithmetic, the NTT, dense and
  sparse elimination.
- **Gröbner bases**: Buchberger, F4 and FGLM.
- **Polynomial system solving**, with every recovered solution checked against the original
  equations.
- **Explicit budgets**: memory, matrix-size and time limits are part of the API, so an infeasible
  instance returns a typed error instead of exhausting the machine.

## What it is for

- **Hash functions.** Measure algebraic attack costs on reduced-round Poseidon, Poseidon2 or
  Griffin, as in this [Griffin FreeLunch study](docs/research/griffin-freelunch.md).
- **Zero-knowledge proofs.** [Import R1CS](docs/guide/r1cs.md), check assignments, and ask whether
  a witness is unique or a circuit admits solutions it should not.
- **Post-quantum cryptography.** Solve small MQ and MinRank instances to test the complexity
  estimates behind parameter choices.

## Quickstart

Zeebra builds on stable Rust 1.91 or newer.

```sh
cargo add zeebra rand@0.8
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

Swap `Zp13` for `Bn254Fr` to run the same code over BN254's 254-bit scalar field. In a clone of
this repository, `cargo run --release --example quickstart` runs a longer version.

## How Zeebra compares

Singular, Magma, msolve and Groebner.jl are mature, fast Gröbner-basis systems. Zeebra differs
from them in four ways:

- **Cryptographic fields.** Singular and msolve limit prime characteristic to below 2³¹. Zeebra
  runs F4, FGLM and solving over 64-bit primes and the BN254 and BLS12-381 scalar fields.
- **A library, not a system.** Plain stable Rust with no C dependencies, under the MIT licence.
  Singular, msolve and Groebner.jl are GPL, and Magma is commercial.
- **Explicit budgets.** Resource limits are part of the API contract.
- **Evidence.** Published measurements name their commit and can be reproduced. Benchmark
  problems are checked for ideal equivalence across engines before they are timed.

On speed, Zeebra is competitive but does not lead. The [status page](docs/guide/status.md) has
the current standing against each engine.

## Documentation

| | |
|---|---|
| [Guides](docs/guide/README.md) | One per area, with examples that are compiled and run |
| [API reference](https://docs.rs/zeebra) | docs.rs |
| [Status](docs/guide/status.md) | What is implemented, and how it compares |
| [Examples](examples/) | Runnable programs, starting with `quickstart` |
| [Changelog](CHANGELOG.md) | Changes by release |
| [Development](docs/guide/development.md) | Building, testing and CI |

## Cargo features

| Feature | Default | Purpose |
|---|---|---|
| `external-runners` | on | Drive msolve, Groebner.jl, Singular and other engines as subprocesses. Adds no dependency |
| `proptest` | off | `Arbitrary` implementations for the public types |
| `research-*` | off | Research instrumentation, with no stability guarantee |

## Citing Zeebra

See [Citing Zeebra](docs/guide/README.md#citing-zeebra), or use GitHub's *Cite this repository* button.

## Licence

[MIT](LICENSE-MIT).
