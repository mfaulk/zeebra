![Zeebra](https://raw.githubusercontent.com/mfaulk/zeebra/main/zeebra.jpg "Zeebra is ZEro knowledge algeBRA")

# Zeebra

[![CI](https://github.com/mfaulk/zeebra/actions/workflows/rust.yml/badge.svg?branch=main&event=push)](https://github.com/mfaulk/zeebra/actions/workflows/rust.yml)
[![crates.io](https://img.shields.io/crates/v/zeebra.svg)](https://crates.io/crates/zeebra)
[![docs.rs](https://docs.rs/zeebra/badge.svg)](https://docs.rs/zeebra)

**Polynomial system solving over finite fields for cryptanalysis.**

Zeebra is a Rust library for computing Gröbner bases and finding solutions to polynomial systems.
Use it to study reduced-round hashes, check constraints in zero-knowledge proofs, or measure
the cost of solving MQ and MinRank instances. It checks each recovered point against the original equations.

[Get started](#getting-started) · [Performance](#performance) · [Research](#research) · [API](https://docs.rs/zeebra)

## Time to a verified solution

How long does it take to find **one point** on a reduced-round Poseidon2 system?
These runs include basis computation, order conversion, solution recovery and verification.
Both engines used eight workers on an AMD Threadripper PRO 5995WX.

| Field | Full / partial rounds | Quotient dimension | Zeebra | grobx (exact lex) | Paired runs |
|---|---:|---:|---:|---:|---|
| Goldilocks | 2 / 2 | 2,401 | **4.22 s** | 28.96 s | [9 pairs](docs/MILESTONE-SOLVING-AT-SCALE.md#133-p-time-to-one-verified-point-against-the-frozen-baseline) at `73c40399` |
| KoalaBear | 2 / 3 | 2,187 | **7.84 s** | 13.77 s | [3 development pairs](docs/research/1878-poseidon2-koalabear-dispatch.md#8-bench-host-the-rule-as-the-default-from-one-worker-1895) at `a666f95b` |

On Goldilocks, order conversion accounted for most of the gap. It took 2.2 s in Zeebra and
24.5 s in grobx. These measurements apply only to the listed instances and say nothing about
the security of full-round Poseidon2.

## Getting started

| Interface | Installation |
|---|---|
| [Rust](docs/guide/solving-systems.md) | `cargo add zeebra rand@0.8` with stable Rust 1.91 or newer |
| [Python](docs/guide/python.md) | `pip install zeebra` |
| [Command line](docs/guide/cli.md) | `cargo install zeebra` |
| [SageMath](docs/guide/sage.md) | From a clone, install the CLI and run `sage -pip install ./bindings/sage` |
| [Julia / Oscar](docs/guide/julia.md) | From a clone, install the CLI and run `julia -e 'using Pkg; Pkg.develop(path="bindings/julia")'` |

Both examples solve `x + y = 0` and `xy = 1` over GF(13), returning **(5, 8)** and **(8, 5)** in either order.

```python
import zeebra
print(zeebra.solutions(["x", "y"], 13, ["x + y", "x*y - 1"]))
```

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{fields::Zp13, grobner::solve, MultivariatePolynomial};
fn main() {
    let vars = ["x", "y"];
    let system = vec![
        MultivariatePolynomial::<2, Zp13>::parse("x + y", vars).unwrap(),
        MultivariatePolynomial::<2, Zp13>::parse("x*y - 1", vars).unwrap(),
    ];
    let mut rng = StdRng::seed_from_u64(0);
    for point in solve(&system, &mut rng) {
        println!("x = {}, y = {}", point[0], point[1]);
    }
}
```

For zero-dimensional systems, [`solve_one`](docs/guide/solving-systems.md#solving-zero-dimensional-systems)
stops after one point. Run `cargo run --release --example quickstart` in a clone to try F4 and resource limits.

The CLI reads msolve files. Omit `--task solutions` to compute the reduced grevlex basis instead.

```sh
printf 'x,y\n13\nx+y,\nx*y-1\n' | zeebra -f - --task solutions
```

## Performance

For **exact Gröbner bases**, Zeebra won most tests over the 64-bit prime and grobx 0.202.1
won most over BabyBear. Both engines used the same thread count on the Threadripper PRO 5995WX.

| Field | Threads | Faster engine | Systems won | Median speedup |
|---|---:|---|---:|---:|
| GF(2⁶⁴ − 59) | 1 | **Zeebra** | 10 of 11 | 1.48× |
| GF(2⁶⁴ − 59) | 8 | **Zeebra** | 10 of 11 | 1.78× |
| BabyBear (31-bit) | 1 | **grobx** | 10 of 13 | 1.16× |
| BabyBear (31-bit) | 8 | **grobx** | 11 of 13 | 1.35× |

Each median includes wins and losses. [Compare relative times by system](docs/charts/vs-grobx-light.svg).

Over GF(65521), Zeebra beat msolve 0.11.0 on 10 of 12 systems at one thread, using 23–70%
of msolve's time. Cyclic-7 and Cyclic-8 took 6.2× and 14.4× as long in Zeebra.

[Benchmark report at `420b39ee`](docs/MILESTONE-SERIAL-STAGES.md#13-integration-report-1657) · [8–32 worker scaling](docs/MILESTONE-SOLVING-AT-SCALE.md#134-the-panel-at-f-and-w) · [Records](research/competitive/COMPETITIVE.md)

## Library capabilities

| Area | Rust API |
|---|---|
| [Finite fields](docs/guide/finite-fields.md) | Small primes, BabyBear, KoalaBear, Goldilocks, BN254 and BLS12-381 scalar fields, binary and extension fields |
| [Polynomials](docs/guide/polynomials.md) | Multivariate arithmetic, factorization, interpolation and [NTTs](docs/guide/ntt.md) |
| [Gröbner bases](docs/guide/grobner-bases.md) | Buchberger, parallel F4, signature F4 and adaptive selection |
| [Solving](docs/guide/solving-systems.md) | FGLM order conversion, Wiedemann methods and verified base-field points |
| [Constraint systems](docs/guide/r1cs.md) | Import R1CS, check assignments and expand constraints into polynomials |

[F4 limits](docs/guide/f4.md) bound matrix sizes, intermediate storage and computation time.
Use an operating-system limit for a hard cap on process memory.

## Research

- [Griffin and the Algebraic FreeLunch](docs/research/griffin-freelunch.md) shows how a weighted order can eliminate the F4 step.
- [Small-prime elimination](docs/research/1787-small-field-gap.md) separates arithmetic throughput from parallel scaling.
- The [research index](docs/research/README.md) includes experiments, rejected optimizations and open questions.

## Documentation

[Guides](docs/guide/README.md) · [API reference](https://docs.rs/zeebra) · [Examples](examples/) · [Status](docs/guide/status.md) · [Changelog](CHANGELOG.md) · [Development](docs/guide/development.md)

The core library uses stable Rust with no C dependencies. The default `external-runners` feature
drives other solvers as subprocesses. Enable `proptest` for `Arbitrary` implementations.
The opt-in `research-*` features expose experimental instrumentation.

[Citing Zeebra](docs/guide/README.md#citing-zeebra) · [MIT licence](LICENSE-MIT)
