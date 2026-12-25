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
use zeebra::runtime_ring::{with_ring, Field, RingError, RingJob, ServedField};
use zeebra::{Monomial, MultivariatePolynomial};

/// The number of terms of `(x_1 + ... + x_N)^2`.
struct SquareOfTheSum;

impl RingJob for SquareOfTheSum {
    type Output = usize;

    fn run<const N: usize, const M: usize, F: ServedField>(self) -> usize {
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

## A ring as a value

`PolynomialRing` is the ring a mathematical user writes down: a field, variable names and a
monomial order, all three values. It is a wrapper over the const-generic types and not a second
polynomial type; every operation is one job for the dispatch above. It is behind the
**`runtime-ring` feature**, which is off by default (`zeebra = { features = ["runtime-ring"] }`).

```rust
# #[cfg(feature = "runtime-ring")]
# fn main() -> Result<(), zeebra::runtime_ring::PolynomialRingError> {
use zeebra::runtime_ring::{Field, PolynomialRing};
use zeebra::MonomialOrder;

// R = GF(65521)[x, y, z], under grevlex.
let ring = PolynomialRing::new(
    Field::Prime(65521),
    &["x", "y", "z"],
    MonomialOrder::GradedReverseLexicographic,
)?;
let f = ring.parse("x^2 + 3*y*z - 1")?;
let g = ring.parse("x - y")?;
assert_eq!(f.mul(&g)?.to_string(), "x^3+65520*x^2*y+3*x*y*z+65518*y^2*z+65520*x+y");
assert_eq!(f.pow(2)?.total_degree(), Some(4));
assert_eq!(f.substitute("x", &g)?, ring.parse("x^2 - 2*x*y + y^2 + 3*y*z - 1")?);
assert_eq!(f.evaluate(&[ring.constant(2)?, ring.constant(1)?, ring.constant(5)?])?.to_string(), "18");

// The twisted cubic, and the curve it projects to.
let cubic = ring.ideal(&[ring.parse("y - x^2")?, ring.parse("z - x^3")?])?;
let basis: Vec<String> = cubic.groebner_basis()?.iter().map(|g| g.to_string()).collect();
assert_eq!(basis, ["x^2+65520*y", "x*y+65520*z", "y^2+65520*x*z"]);
assert_eq!(cubic.dimension()?, Some(1));
assert!(cubic.contains(&ring.parse("y^3 - z^2")?)?);
let shadow = cubic.eliminate(&["x"])?;
assert_eq!(shadow.generators()[0].to_string(), "y^3+65520*z^2");

// A second ring over another prime is live beside the first.
let other = PolynomialRing::new(Field::Prime(7), &["u", "v"], MonomialOrder::Lexicographic)?;
let points = other.ideal(&[other.parse("u^2 - 2")?, other.parse("v - u")?])?.solve()?;
assert_eq!(points.len(), 2);
assert!(f.add(&other.parse("u")?).is_err());
# Ok(())
# }
# #[cfg(not(feature = "runtime-ring"))]
# fn main() {}
```

- **A ring** is `PolynomialRing::new(field, names, order)`. A name is letters, then an optional
  underscore, then optional digits, as the parser reads them. A malformed or repeated name, a
  width the field is not served at, a modulus that is not prime and a block or weighted order
  written for another width are each a `PolynomialRingError`. Two rings are equal when their
  field, names and order are.
- **An element** is a `RingElement`: its ring, and the polynomial as exponent vectors and
  residues in `[0, p)`. It holds no field element, so it outlives any change of the runtime
  modulus, and elements of rings over two primes coexist. It has `add`, `sub`, `mul`, `neg`,
  `pow`, `substitute` and `evaluate`, each a `Result`; equality, `total_degree`, `leading_term`
  and `terms`, which ask the field nothing; and it prints as
  `grobner::differential::polynomial_to_string` prints, terms descending under the ring's order.
  Elements of two rings do not mix: `PolynomialRingError::DifferentRings`.
- **An ideal** is `ring.ideal(&generators)`, a `RingIdeal`. Each operation calls the library's
  entry point of the same name: `groebner_basis` (reduced, under the ring's order),
  `normal_form`, `contains`, `eliminate`, `saturate`, `quotient`, `intersect`, `dimension`,
  `hilbert_series`, `affine_hilbert_series`, `radical` and `solve`. The radical and solving need a
  zero-dimensional ideal, and say so in their error. An operation that answers with an ideal
  answers with generators in the same ring; `eliminate` keeps the ring and returns generators
  free of the variables named. `with_options` sets the limits (`IdealOptions`: the `F4Options`,
  `RadicalOptions` and `SolveOptions` of the entry points), and an entry point's error comes
  back inside `PolynomialRingError`.

**Every operation converts.** `f.mul(&g)` builds two `MultivariatePolynomial`s from plain data,
multiplies them, and turns the product back, under the dispatch's lock when the field is a
runtime prime. That is the price of an element that is safe to keep. A loop of arithmetic
belongs on `MultivariatePolynomial` inside one `RingJob`, converting once at each end.

**Why a feature.** The façade's functions are not generic, so the crate that holds them compiles
every engine at every (field, width) of the dispatch: 44 rings. A debug build of the library
with the feature on peaked near 14 GiB on a laptop
([`2358-runtime-ring-rfc.md`](../research/2358-runtime-ring-rfc.md), §3). The library's own
tests do not turn it on; `tests/runtime_ring.rs` does, and CI runs it in a job of its own.

Sage 10.10 agrees on 4,894 records over GF(2), GF(101), GF(2147483629), Goldilocks and BN254
`Fr`, in rings of two, three and four variables under lex, grevlex and graded lex: the
arithmetic, and each ideal operation above
(`tools/reference/2393-runtime-ring.py`). Singular's `radical` refuses the three larger
primes, so the radical is checked over the two small ones.

## What it does not cover

- **`ZeebraSolver`'s built-in pairs** (`ZeebraSolver::built_in_instantiations`), including the
  64-bit primes compiled at fixed widths. Those are compiled types the solver dispatches itself.
- **Extension fields.** `fields::RuntimeExtensionField` reaches `PolynomialRing` and the front
  ends through #2395.
