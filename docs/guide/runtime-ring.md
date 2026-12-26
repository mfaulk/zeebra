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
| `Extension { p, k, modulus }`, `GF(p^k)` for a prime `p` up to `2^31 - 1` and `k` up to 8 | `fields::RuntimeExtensionField` | 1 to 10 |

`Field::from_decimal` names a prime field by its characteristic in decimal, which is how both
front ends receive it; a 255-bit modulus does not fit an integer type. `Field::extension(p, k)`
names `GF(p^k)` with the default modulus, the Conway polynomial where the crate's table has one,
and `Field::extension_modulo(p, &modulus)` with a modulus of the caller's. Past a list the answer
is `RingError::Width`, not a panic.

A job is generic over `ServedField`, the fields of this table. It is `KnownOrder` with two
methods more, `to_words` and `from_words`, which carry an element across the job's boundary as
plain data: a prime field's residue as little-endian limbs, an extension's coefficients over its
generator. An extension's `Display` is a coordinate list and its `from_str` reads an integer as
an index, so a job that returns elements of any served field uses the words.

**The list of widths is a function, not an argument.** `at_width` holds the 14 arms and
`at_wide_width` the 10. A limit checked at run time does not stop the compiler instantiating
every arm: with one list for the four prime fields, a job that reaches the solver is compiled at
56 (field, width) pairs where two lists compile 44, which the RFC measured as 10.9 MB more release
binary. Each further width is another copy of every engine a job reaches, so the lists stop
where they do for a measured reason, and widening one is a decision with a price.

The module is generic over the job, so the library compiles none of it. A job is compiled in the
crate that writes it. `PolynomialRing`'s own two jobs are the exception, and where
they are compiled depends on the build
([measured](../research/2420-facade-instantiations.md)):

- **Unoptimized**, they are compiled once, in the library, and every test and doctest links to
  that copy. This is what makes the library with `runtime-ring` on expensive to build: rustc
  peaks at 17.8 GiB on it.
- **Optimized**, the façade's methods are `#[inline]` and the jobs are compiled in the crate
  that calls them. An optimized build shares no instantiation across crates, so a front end
  with jobs of its own would otherwise carry every engine twice.

The dispatch's tests are an integration test (`tests/runtime_ring_dispatch.rs`) because a job is
compiled where it is written, and nothing in the library's own test harness calls it: one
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

`RuntimeExtensionField` has one field per process too
([finite fields](finite-fields.md#an-extension-field-chosen-at-run-time)), and a
`Field::Extension` is under the same rules with a count of its own: jobs over one
`GF(p)[a] / (m)` run side by side, a job over another waits, and no element outlives its job. The
two counts are independent, so a job over a prime and a job over an extension run side by side.
A field that is not one, a reducible modulus for instance, is `RingError::Extension`.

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

### Over an extension field

Over a `Field::Extension` a coefficient is a polynomial in the field's generator, which has a
name: `a`, or the one `PolynomialRing::with_generator` gives.

```rust
# #[cfg(feature = "runtime-ring")]
# fn main() -> Result<(), zeebra::runtime_ring::PolynomialRingError> {
use zeebra::runtime_ring::{Field, PolynomialRing};
use zeebra::MonomialOrder;

// GF(4) = GF(2)[a] / (a^2 + a + 1), the field Sage's GF(4) is.
let gf4 = Field::extension(2, 2).expect("a field");
let ring = PolynomialRing::new(gf4, &["x", "y"], MonomialOrder::Lexicographic)?;
let f = ring.parse("(a + 1)*x*y + a*x + 3")?;
assert_eq!(f.to_string(), "(a+1)*x*y+a*x+1");
assert_eq!(ring.parse("(x + a)^2")?.to_string(), "x^2+a+1");

// y^2 + y + 1 has no root in GF(2) and two in GF(4).
let line = ring.ideal(&[ring.parse("x + a*y")?, ring.parse("y^2 + y + 1")?])?;
let mut points: Vec<String> =
    line.solve()?.iter().map(|point| format!("({}, {})", point[0], point[1])).collect();
points.sort();
assert_eq!(points, ["(1, a+1)", "(a+1, a)"]);

// The same polynomial over the prime field, carried up.
let over_gf2 = PolynomialRing::new(Field::Prime(2), &["x", "y"], MonomialOrder::Lexicographic)?;
assert_eq!(ring.embed(&over_gf2.parse("x*y + 1")?)?, ring.parse("x*y + 1")?);
# Ok(())
# }
# #[cfg(not(feature = "runtime-ring"))]
# fn main() {}
```

- **Text.** `parse` reads sums, differences and products of integers, variables, the generator,
  powers by a non-negative integer and sums in parentheses, so a coefficient is any expression in
  the generator. An integer is its image in the field: `3` is `1` over `GF(4)`. A ring over a
  prime field reads the same grammar. An element prints its coefficients highest power first, in
  parentheses where a sum multiplies a monomial, and reads back. The generator's name follows the
  rules of a variable's and is distinct from every variable.
- **`terms`** gives a coefficient as its coordinates over the generator, constant term first.
- **Ideals** are the same operations, each the same entry point over
  `fields::RuntimeExtensionField`.
- **Embeddings.** `ring.embed(&element)` carries an element of a ring with the same variables and
  order over a subfield into `ring`. The prime field embeds in every extension. `GF(p^d)` embeds
  in `GF(p^k)` when `d` divides `k` and both moduli are Conway polynomials, by the map that makes
  Conway polynomials compatible: the smaller field's generator goes to the power
  `(p^k - 1) / (p^d - 1)` of the larger one's. Any other pair is
  `PolynomialRingError::NoEmbedding`.
- **Outside this module** `MultivariatePolynomial::parse` over an extension reads an integer as
  the element at that index, which is what the command line's field line documents
  ([the command line](cli.md#fields-and-variable-counts)). `runtime_ring::parse_expression` is the
  reader used here, for a caller writing a job of its own.

Sage 10.10 agrees on 1,844 records over GF(2^8), GF(3^5) and GF(65521^2), each with the modulus
Sage builds it with: the arithmetic, every ideal operation above, the radical and solving
included, and the embeddings of GF(2), GF(4) and GF(16) into GF(2^8) and of the prime field into
the other two (`tools/reference/2395-extension-ring.py`). The command line's answers over
GF(2^8) under both of its usual moduli, GF(3^5) and GF(65521^2) agree with the compiled
`BinaryFieldElement` and `ExtensionFieldElement` types of the same moduli (`tests/cli.rs`).

## What it does not cover

- **`ZeebraSolver`'s built-in pairs** (`ZeebraSolver::built_in_instantiations`), including the
  64-bit primes compiled at fixed widths. Those are compiled types the solver dispatches itself.
- **Extension fields in the Python package.** That is #2396.
