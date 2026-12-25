# A ring chosen at run time

The engines are generic over the variable count and the coefficient field at compile time:
`MultivariatePolynomial<3, Zp32003>` is a type. A front end that reads its ring from a file or a
Python call holds both as values, so somewhere it must pick one of a list of compiled widths.
`zeebra::runtime_ring` is where that happens, once (`src/runtime_ring/dispatch.rs`, #2392). The
command line and the Python package are both written on it. The design, and what it was read
against, is in [`2358-runtime-ring-rfc.md`](../research/2358-runtime-ring-rfc.md).

## A job

A front end writes the work as a `RingJob`: a value with one method, generic over the width and
the field. `with_ring` runs it at the width and field asked for.

```rust
use zeebra::runtime_ring::{with_ring, Field, RingError, RingJob};
use zeebra::{KnownOrder, Monomial, MultivariatePolynomial};

/// The number of terms of `(x_1 + ... + x_N)^2`.
struct SquareOfTheSum;

impl RingJob for SquareOfTheSum {
    type Output = usize;

    fn run<const N: usize, const M: usize, F: KnownOrder>(self) -> usize {
        let terms: Vec<(Monomial<N>, F)> = (0..N)
            .map(|i| {
                let mut exponents = [0u32; N];
                exponents[i] = 1;
                (Monomial::new(&exponents), F::new(1))
            })
            .collect();
        let sum = MultivariatePolynomial::new(&terms);
        (&sum * &sum).terms().len()
    }
}

// The field and the width are values.
let field = Field::from_decimal("65521").unwrap();
assert_eq!(with_ring(field, 3, SquareOfTheSum), Ok(6));
assert_eq!(with_ring(Field::Goldilocks, 4, SquareOfTheSum), Ok(10));
assert_eq!(
    with_ring(Field::Bn254Fr, 11, SquareOfTheSum),
    Err(RingError::Width { width: 11, limit: 10 })
);
```

`M` is `N + 1`. Saturation, an ideal quotient, an intersection and radical membership each add
a variable, and stable Rust cannot write `N + 1` in a const argument, so the dispatch passes the
pair. `(N, N + 1)` is the only pairing: an operation that answers in fewer variables is written
at the one width `N`.

Work with a field and no polynomial ring (field elements, univariate polynomials, matrices) is a
`FieldJob`, run by `with_field`. A `RingJob` that ignored its width would still be compiled once
per width.

## Fields and widths

| `Field` | Type the job runs over | Widths |
|---|---|---|
| `Prime(p)`, a prime up to `2^31 - 1` | `fields::RuntimePrimeField` | 1 to 14 (`MAX_WIDTH`) |
| `Goldilocks` | `Zp18446744069414584321` | 1 to 10 (`MAX_WIDE_WIDTH`) |
| `Bn254Fr` | `Bn254Fr` | 1 to 10 |
| `Bls12_381Fr` | `Bls12_381Fr` | 1 to 10 |

`Field::from_decimal` names a field by its characteristic in decimal, which is how both front
ends receive it; a 255-bit modulus does not fit an integer type. Past a list the answer is
`RingError::Width`, not a panic.

**The list of widths is a function, not an argument.** `at_width` holds the 14 arms and
`at_wide_width` the 10. A limit checked at run time does not stop the compiler instantiating
every arm: with one list for all four fields, a job that reaches the solver is compiled at 56
(field, width) pairs where two lists compile 44, which the RFC measured as 10.9 MB more release
binary. Each further width is another copy of every engine a job reaches, so the lists stop
where they do for a measured reason, and widening one is a decision with a price.

The module is generic over the job, so the library compiles none of it. A job is compiled in the
crate that writes it. That is also why its tests are an integration test
(`tests/runtime_ring_dispatch.rs`) and nothing in the library's own test harness calls it: one
solver job there costs the harness every pair (#2167).

## The runtime modulus

`RuntimePrimeField` has one modulus per process ([finite fields](finite-fields.md#a-prime-chosen-at-run-time)).
`with_ring` and `with_field` own it for a process that takes its primes at run time:

- Jobs over one prime run side by side.
- A job over another prime waits until those have returned, then changes the modulus.
- **No `RuntimePrimeField` element outlives its job.** A job returns plain data: text, integers,
  exponent vectors. An element kept past the job would be read under a later job's modulus.
- **Nothing else in the process sets the modulus** while jobs run.
- A job may call `with_ring` again over its own prime, and must not over another.

A refused prime (`RingError::Modulus`) runs nothing and leaves the modulus in force. The wide
fields are compiled types and take no lock.

The command line is the other case. It is one process with one prime: it calls
`RuntimePrimeField::set_modulus` once at start and uses `at_width` directly, because the solver
it registers the field with keeps it past the call.

## What it does not cover

- **`ZeebraSolver`'s built-in pairs** (`ZeebraSolver::built_in_instantiations`), including the
  64-bit primes compiled at fixed widths. Those are compiled types the solver dispatches itself.
- **A ring with named variables and an order.** That is `PolynomialRing` (#2393), built on this.
- **Extension fields.** `fields::RuntimeExtensionField` reaches the front ends through #2395.
