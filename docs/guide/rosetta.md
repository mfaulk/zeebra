# From Sage, Magma and Singular to Zeebra

One table per area: the call you know in Sage, Magma or Singular, and the Zeebra call that does the
same thing. An operation Zeebra does not have is a row that says so and links its issue.

**How the columns were written.**

- **Sage** and **Singular**: every call was run in Sage 10.10 and Singular 4.4.1, by
  `tools/reference/2362-rosetta.sage` and `tools/reference/2362-rosetta.sing`. The second one's
  `LIB` lines name the libraries its calls need.
- **Magma** cannot be run here ([#439](https://github.com/mfaulk/zeebra/issues/439)). Its column is
  written from the function names in the published
  [Magma handbook](https://magma.maths.usyd.edu.au/magma/handbook/) and **is unverified**: no
  call in it was run, so check one against the handbook before relying on it.
- **Zeebra**: every call is on `main`, and the Rust block under each table compiles and runs it
  under `cargo test --doc`.

A dash means the system has no direct counterpart that was checked. Zeebra computes over finite
fields only.

**Not writing Rust?** The Gröbner and solving rows are reachable without it: the
[`zeebra` command line](cli.md) reads msolve's input format, the [Python package](python.md) runs
in process, [`sage-zeebra`](sage.md) takes a Sage ideal and returns Sage objects, and
[`Zeebra.jl`](julia.md) does the same for Oscar.

The Python package has `GF`, `Poly` and `Matrix` objects over a prime field
([Elements, polynomials and matrices](python.md#elements-polynomials-and-matrices)). They reach
these rows of [Finite fields](#finite-fields): `GF(p)` for a prime up to `2^31 - 1` and the three
named fields, an element from an integer, its integer representative, order and characteristic,
inverse and power, generator of `F*`, is a square, square root, multiplicative order, is a
generator, discrete logarithm, and `r`-th root. Of [Univariate polynomials](#univariate-polynomials):
a polynomial, degree and leading coefficient, evaluate (at one point and at many), arithmetic,
quotient and remainder, GCD and LCM, extended GCD, resultant, `f^n mod h`, factor, roots,
irreducibility test, interpolate, discriminant, squarefree test, inverse modulo `h`, an
irreducible polynomial of degree `n`, and cyclotomic polynomial. Of
[Linear algebra](#linear-algebra): a matrix, identity, shape and entry, product and power,
transpose, rank, determinant, inverse, row space and column space, both kernels, solve
`A x = b`, characteristic and minimal polynomial, and eigenvalues in the field. The other rows of
those three tables, and the multivariate polynomial rows, are Rust only.

The Python package also reaches these rows of [Ideals and Gröbner bases](#ideals-and-gröbner-bases):
is this a Gröbner basis, normal form, membership, radical membership, inclusion and equality, is a
proper ideal, sum, product and power, intersection, quotient, saturation, elimination ideal, Krull
dimension, zero-dimensional or not, Hilbert series, Hilbert polynomial and degree (the affine
series too), radical, is a radical ideal, primary decomposition, and minimal primes
([Ideal operations](python.md#ideal-operations)). The last two are `primary_decomposition` and
`minimal_primes` there, for a zero-dimensional ideal as in Rust. The rows on `R/I` are Rust only.

The same rows are methods of an ideal of a Python `PolynomialRing`
([Rings as objects](python.md#rings-as-objects)), which also reaches these rows of
[Multivariate polynomials](#multivariate-polynomials): named variables with the arity chosen at
run time, a ring over `GF(p^k)` with a named generator, a subfield's polynomial in the larger
field's ring, arithmetic, total degree, leading term, evaluation and substitution. Over `GF(p^k)`
it has every ideal row but the primary decomposition and the minimal primes.

## What is different in Zeebra

Four conventions account for most of the differences in the tables.

- **A ring is a type, fixed at compile time.** `GF(13)` is the type `fields::Zp13`, and
  `GF(32003)[x, y, z]` is `MultivariatePolynomial<3, Zp32003>`: the number of variables is a const
  generic and the variables have no names except when parsing. A ring chosen at run time, with
  named variables, is `runtime_ring::PolynomialRing`, behind the `runtime-ring` feature
  ([a ring chosen at run time](runtime-ring.md#a-ring-as-a-value)).
  `fields::RuntimePrimeField` already takes a prime up to `2^31 - 1` at run time
  ([finite fields](finite-fields.md#a-prime-chosen-at-run-time)).
- **An ideal is the slice of its generators.** There is no ideal object: `f4(&generators, order)`
  returns the reduced basis as a `Vec`, and the ideal operations take `&[MultivariatePolynomial]`.
- **The monomial order is an argument**, not part of the ring: `leading_monomial(order)`,
  `f4(&system, order)`.
- **Randomized algorithms take the caller's rng**, and anything whose cost depends on the input
  returns a `Result` with a typed error, under a budget (`F4Options`, `SolveOptions`).

## Finite fields

[Finite fields](finite-fields.md) is the guide. `F` is a field type and `a` an element.

| Operation | Sage | Magma | Singular | Zeebra |
|---|---|---|---|---|
| `GF(p)` | `F = GF(13)` | `F := GF(13);` | `ring r = 13,x,dp;` | `type F = fields::Zp13;` or `PrimeFieldElement64<P>`, `PrimeFieldElement32<P>` for any prime `P` |
| `GF(p)`, `p` up to 384 bits | `GF(p)` | `GF(p)` | — (primes up to `2^31 - 1`) | `fields::Bn254Fr`, `Bls12_381Fr`, `Bls12_381Fq`, …, or a `PrimeModulus256` of your own |
| `GF(2^k)` | `GF(2^8, 'a', modulus=x^8+x^4+x^3+x+1)` | `ext<GF(2) \| x^8+x^4+x^3+x+1>` | `ring r = (2,a),x,dp; minpoly = a8+a4+a3+a+1;` | `fields::Gf256`, `Gf16`, `Gf32`, or `BinaryFieldElement<P>` |
| `GF(p^k)` | `GF(13^4, 'a', modulus=m)` | `ext<GF(13) \| m>` | `ring r = (13,a),x,dp; minpoly = m;` | `fields::Gf13Pow4`, or `ExtensionFieldElement<P, N, M>`; `BinomialExtension` for `x^D - W` |
| An element from an integer | `F(5)` | `F ! 5` | `number a = 5;` | `F::new(5)` |
| An element from text | `F('5')` | — | — | `F::from_str("5")` |
| Its integer representative | `ZZ(a)` | `Integers() ! a` | `int(a)` | `a.value()` on the word-size prime fields |
| Order, characteristic | `F.order()`, `F.characteristic()` | `#F`, `Characteristic(F)` | `char(r)` | `F::order_u128()`, `F::characteristic_u128()`; `order_limbs()` for wide fields |
| Inverse, power | `a^-1`, `a^n` | `a^-1`, `a^n` | `1/a`, `a^n` | `a.inverse()`, `a.pow(n)`, `a.pow_limbs(&limbs)` |
| Many inverses at once | — | — | — | `fields::batch_inverse(&values)` |
| Random element | `F.random_element()` | `Random(F)` | — | `F::random(&mut rng)` |
| All elements | `list(F)` | `[a : a in F]` | — | `F::element_at(i)` for `i` in `0..q` |
| Generator of `F*` | `F.multiplicative_generator()` | `PrimitiveElement(F)` | — | `F::primitive_element(&mut rng)`, `try_primitive_element_with_budget` for wide fields |
| Primitive `n`-th root of unity | `F.zeta(n)` | `RootOfUnity(n, F)` | — | `F::try_root_of_unity(n, &mut rng)` |
| Is a square | `a.is_square()` | `IsSquare(a)` | — | `fields::legendre_symbol(&a) >= 0` |
| Square root | `a.sqrt()` | `Sqrt(a)` | — | `a.sqrt(&mut rng)`, an `Option` |
| Degree over the prime field | `F.degree()` | `Degree(F)` | — | `fields::extension_degree::<F>()` |
| Frobenius, `a^p` | `a.frobenius()` | `Frobenius(a)` | — | `fields::frobenius(&a)`; `a.frobenius(k)` on a `BinomialExtension` reads a table |
| Trace and norm to `GF(p)` | `a.trace()`, `a.norm()` | `AbsoluteTrace(a)`, `AbsoluteNorm(a)` | — | `fields::absolute_trace(&a)`, `absolute_norm(&a)`, as elements of `F` |
| Conjugates | — | — | — | `fields::conjugates(&a)` |
| Smallest subfield holding an element | `a.minpoly().degree()` | `Degree(MinimalPolynomial(a))` | — | `fields::degree_over_prime_field(&a)`, `in_subfield(&a, k)` |
| Minimal polynomial of an element | `a.minpoly()` | `MinimalPolynomial(a)` | — | `fields::minimal_polynomial::<F, P>(&a)` over the prime field type `P`; `minimal_polynomial_in(&a)` |
| Multiplicative order | `a.multiplicative_order()` | `Order(a)` | — | `fields::multiplicative_order(&a, &budget, &mut rng)`, a `BigUInt` |
| Is a generator of `F*` | `a.multiplicative_order() == F.order() - 1` | `Order(a) eq #F - 1` | — | `fields::is_primitive(&a, &budget, &mut rng)` |
| Discrete logarithm | `a.log(g)` | `Log(a)` | — | `fields::discrete_log(&g, &a, &budget, &mut rng)`, a `DiscreteLog` holding a `BigUInt` |
| `r`-th root | `a.nth_root(r)` | `Root(a, r)` | — | `fields::nth_root(&a, r, &budget, &mut rng)`; `all_nth_roots(&a, r, max_roots, ..)`, `is_nth_power(&a, r)` |
| A run-time `GF(p^k)` | `GF(p^k)` | `GF(p, k)` | `ring r = (p^k,a),x,dp;` | `fields::RuntimeExtensionField`, after `set_field(p, &default_modulus(p, k)?)`: one field per process, `p < 2^31`, `k <= 8`; as a ring's coefficients, `runtime_ring::Field::extension(p, k)` |
| Factor an integer | `factor(n)` | `Factorization(n)` | `primefactors(n)` | `integers::factor(&n, &mut rng)` ([integers](number-theory.md)) |

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    fields::{
        absolute_norm, absolute_trace, all_nth_roots, batch_inverse, conjugates,
        degree_over_prime_field, discrete_log, extension_degree, frobenius, in_subfield,
        is_nth_power, is_primitive, legendre_symbol, minimal_polynomial, minimal_polynomial_in,
        multiplicative_order, nth_root, try_primitive_element_with_budget, BabyBear, BabyBear4,
        BinaryFieldElement, Bls12_381Fq, Bls12_381Fr, Bn254Fr, DiscreteLog, DiscreteLogBudget,
        ExtensionFieldElement, Gf13Pow4, Gf16, Gf256, Gf32, Modulus13Pow4, PrimeFieldElement256,
        PrimeFieldElement32, PrimeFieldElement64, PrimeModulus256, RuntimeExtensionField, Zp13,
        Zp2, X8_X4_X3_X_1,
    },
    integers::{big_uint::BigUInt, factor, EcmBudget},
    FiniteField, KnownOrder, One, Polynomial, UnivariatePolynomial, Zero,
};

let mut rng = StdRng::seed_from_u64(1);

// GF(13) by its alias, and GF(101), which has none.
type F = Zp13;
type Zp101 = PrimeFieldElement64<101>;
let a = F::new(5);
assert_eq!(<F as FiniteField>::from_str("5").unwrap(), a);
assert_eq!(a.value(), 5);
assert_eq!(Zp101::new(100) + Zp101::one(), Zp101::zero());
// The same field in four bytes an element.
type Narrow101 = PrimeFieldElement32<101>;
assert_eq!(Narrow101::new(100) * Narrow101::new(100), Narrow101::one());

// Wide primes: the declared curve fields, or any odd prime up to 256 bits by its limbs.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
struct Secp256k1Base;
impl PrimeModulus256 for Secp256k1Base {
    // 2^256 - 2^32 - 977, least significant limb first.
    const MODULUS: [u64; 4] = [0xffff_fffe_ffff_fc2f, u64::MAX, u64::MAX, u64::MAX];
}
type Wide = PrimeFieldElement256<Secp256k1Base>;
assert_eq!(Wide::new(2) * Wide::new(2).inverse(), Wide::one());
assert_eq!((Bn254Fr::order_limbs().len(), Bls12_381Fr::order_limbs().len()), (4, 4));
assert_eq!(Bls12_381Fq::order_limbs().len(), 6);

assert_eq!((F::order_u128(), F::characteristic_u128()), (Some(13), Some(13)));
assert_eq!(a.inverse(), F::new(8));
assert_eq!(a.pow(12), F::one());
assert_eq!(a.pow_limbs(&[12]), F::one());

let elements: Vec<F> = (0..13).map(|i| F::element_at(i).unwrap()).collect();
assert_eq!(batch_inverse(&elements)[5], a.inverse());
assert!(elements.contains(&F::random(&mut rng)));

let generator = F::primitive_element(&mut rng);
assert!(generator.is_generator(&mut rng));
let root = F::try_root_of_unity(6, &mut rng).unwrap();
assert!(root.is_primitive_nth_root(6, &mut rng));
// Over a wide field a generator means factoring q - 1, so the search takes a budget.
let wide = try_primitive_element_with_budget::<Bls12_381Fr, _>(&EcmBudget::for_digits(9), &mut rng);
assert!(wide.is_ok());

// 3 = 4^2 is a square modulo 13, and 2 is not.
assert_eq!((legendre_symbol(&F::new(3)), legendre_symbol(&F::new(2))), (1, -1));
let r = F::new(3).sqrt(&mut rng).unwrap();
assert_eq!(r * r, F::new(3));
assert_eq!(F::new(2).sqrt(&mut rng), None);

// GF(2^8) modulo the AES polynomial: an element is its bit pattern.
let byte: BinaryFieldElement<X8_X4_X3_X_1> = Gf256::new(0x57);
assert_eq!(byte * Gf256::new(0x83), Gf256::new(0xc1));
assert_eq!((Gf256::order_u128(), Gf256::characteristic_u128()), (Some(256), Some(2)));
assert_eq!((Gf16::order_u128(), Gf32::order_u128()), (Some(16), Some(32)));
assert_eq!((extension_degree::<Gf256>(), frobenius(&byte)), (8, byte * byte));

// x in GF(2^8): its minimal polynomial over GF(2) is the modulus, so it has eight conjugates,
// and its trace and norm are the x^7 and constant coefficients of that polynomial.
let x = Gf256::new(0b10);
let minimal = minimal_polynomial::<_, Zp2>(&x).unwrap();
assert_eq!(minimal, UnivariatePolynomial::new(&[1, 1, 0, 1, 1, 0, 0, 0, 1].map(Zp2::new)));
assert_eq!(minimal_polynomial_in(&x).degree(), 8);
assert_eq!((conjugates(&x).len(), degree_over_prime_field(&x)), (8, 8));
assert_eq!((absolute_trace(&x), absolute_norm(&x)), (Gf256::zero(), Gf256::one()));
// x has order 51, so x^17 has order 3 and lies in GF(4), and x + 1 generates the group.
let budget = EcmBudget::for_digits(10);
assert_eq!(multiplicative_order(&x, &budget, &mut rng), Ok(BigUInt::new_from_u64(51)));
assert!(in_subfield(&x.pow(17), 2) && !in_subfield(&x, 4));
assert_eq!(is_primitive(&Gf256::new(0b11), &budget, &mut rng), Ok(true));
// (x + 1)^25 = x, and 8 has the three cube roots 2, 5 and 6 in GF(13), where 2 has none.
let log_budget = DiscreteLogBudget::default();
let log = discrete_log(&Gf256::new(0b11), &x, &log_budget, &mut rng);
assert_eq!(log, DiscreteLog::Log(BigUInt::new_from_u64(25)));
let (two, eight) = (Zp13::new(2), Zp13::new(8));
assert_eq!(nth_root(&eight, 3, &log_budget, &mut rng).unwrap().unwrap().pow(3), eight);
assert_eq!(all_nth_roots(&eight, 3, 16, &log_budget, &mut rng).unwrap().len(), 3);
assert!(is_nth_power(&eight, 3) && !is_nth_power(&two, 3));

// GF(13^4): an element is its four coefficients over GF(13).
let quartic: ExtensionFieldElement<13, 4, Modulus13Pow4> = Gf13Pow4::new([1, 0, 1, 0]);
assert_eq!(quartic * quartic.inverse(), Gf13Pow4::one());
assert_eq!((Gf13Pow4::order_u128(), Gf13Pow4::characteristic_u128()), (Some(28561), Some(13)));

// GF(7^2) named at run time, with the Conway polynomial a^2 + 6a + 3 that Sage's GF(49) uses.
let modulus = RuntimeExtensionField::default_modulus(7, 2).unwrap();
// SAFETY: this is the only thread, and no element of the type exists yet.
unsafe { RuntimeExtensionField::set_field(7, &modulus) }.unwrap();
let a = RuntimeExtensionField::generator();
assert_eq!((a * a).to_polynomial_string("a"), "a + 4");
assert_eq!(RuntimeExtensionField::order_u128(), Some(49));

// Frobenius and the norm on a binomial extension, BabyBear[x]/(x^4 - 11).
let b = BabyBear4::new([1, 2, 3, 4].map(BabyBear::new));
assert_eq!(b.frobenius(1), b.pow(2013265921));
let conjugates = b * b.frobenius(1) * b.frobenius(2) * b.frobenius(3);
assert_eq!(conjugates, BabyBear4::from_base(b.norm()));

// 360 = 2^3 * 3^2 * 5.
let (primes, powers) = factor(&BigUInt::new_from_u64(360), &mut rng);
assert_eq!((primes.len(), powers.iter().sum::<u128>()), (3, 6));
```

## Univariate polynomials

[Polynomials](polynomials.md#factoring-univariate-polynomials) and the
[number-theoretic transform](ntt.md) are the guides. A `UnivariatePolynomial<F>` is dense, and
`new` takes its coefficients in ascending order. The free functions are exported from the crate
root, and `degree`, `eval` and `compose` come from the `Polynomial` trait.

| Operation | Sage | Magma | Singular | Zeebra |
|---|---|---|---|---|
| The ring `F[x]` | `R.<x> = GF(13)[]` | `R<x> := PolynomialRing(GF(13));` | `ring r = 13,x,dp;` | `UnivariatePolynomial<Zp13>` |
| A polynomial | `x^2 + 3*x + 2` | `x^2 + 3*x + 2` | `poly f = x2+3x+2;` | `UnivariatePolynomial::new(&[c0, c1, c2])`, or `try_from("x^2 + 3*x + 2")` |
| From its roots | `prod(x - a for a in roots)` | `&*[x - a : a in roots]` | — | `UnivariatePolynomial::from_zeros(&roots)` |
| Degree, leading coefficient | `f.degree()`, `f.leading_coefficient()` | `Degree(f)`, `LeadingCoefficient(f)` | `deg(f)`, `leadcoef(f)` | `f.degree()`, `f.coefficients().last()` |
| Evaluate | `f(a)` | `Evaluate(f, a)` | `subst(f, x, a)` | `f.eval(&a)` |
| Evaluate at many points | `[f(a) for a in points]` | `[Evaluate(f, a) : a in points]` | — | `multipoint_evaluate(&f, &points)` |
| Arithmetic | `f + g`, `f * g`, `f^n` | `f + g`, `f * g`, `f^n` | `f + g`, `f * g`, `f^n` | `&f + &g`, `&f * &g`, `f.pow(n)` |
| Quotient and remainder | `f.quo_rem(g)`, `f // g`, `f % g` | `Quotrem(f, g)`, `f div g`, `f mod g` | `f / g`, `reduce(f, std(g))` | `f.div_with_remainder(&g)`, `&f / &g`, `&f % &g` |
| GCD, LCM | `f.gcd(g)`, `f.lcm(g)` | `Gcd(f, g)`, `Lcm(f, g)` | `gcd(f, g)`, `lcm(f, g)` | `gcd(&f, &g)`, `lcm(&f, &g)`, both monic |
| Extended GCD | `f.xgcd(g)` | `Xgcd(f, g)` | `extgcd(f, g)` | `xgcd(&f, &g)`, which is `(d, u, v)` with `d = u*f + v*g` |
| Resultant | `f.resultant(g)` | `Resultant(f, g)` | `resultant(f, g, x)` | `resultant(&f, &g)` |
| Compose | `f(g)` | `Evaluate(f, g)` | `subst(f, x, g)` | `f.compose(&g)` |
| `f(g) mod h` | `f(g) % h` | `Evaluate(f, g) mod h` | — | `compose_mod(&f, &g, &h)`, `ModularComposer` |
| `f^n mod h` | `power_mod(f, n, h)` | `Modexp(f, n, h)` | — | `pow_mod(&f, n, &h)` |
| Factor | `f.factor()` | `Factorization(f)` | `factorize(f)` | `factorize(&f, &mut rng)` |
| Roots in `F` | `f.roots(multiplicities=False)` | `Roots(f)` | — | `roots(&f, &mut rng)` |
| Irreducibility test | `f.is_irreducible()` | `IsIrreducible(f)` | — | `is_irreducible(&f)` |
| Interpolate | `R.lagrange_polynomial(points)` | `Interpolation(xs, ys)` | — | `lagrange_interpolate(points)` |
| Transform on roots of unity | — | — | — | `evaluate(&f, &domain)`, `interpolate(&values, &domain)` over an `FFTDomain` |
| Minimal recurrence of a sequence | `berlekamp_massey(s)`, from `sage.matrix.berlekamp_massey` | `BerlekampMassey(s)` | — | `berlekamp_massey(&s)` |
| Derivative | `f.derivative()` | `Derivative(f)` | `diff(f, x)` | — (multivariate: `f.derivative(i)`) |
| Discriminant | `f.discriminant()` | `Discriminant(f)` | — | `discriminant(&f)` |
| Squarefree test | `f.is_squarefree()` | — | — | `is_squarefree(&f)`; `false` for the zero polynomial, where Sage answers `True` |
| Inverse modulo `h` | `f.inverse_mod(h)` | — | — | `inverse_mod(&f, &h)`, `Err` if they share a factor |
| Chinese remainder | `crt([a, b], [m, n])` | — | — | `crt(&[(a, m), (b, n)])`, reduced modulo the lcm; the moduli need not be coprime |
| Rational function reconstruction | `f.rational_reconstruction(m, n, d)` | — | — | `rational_reconstruct(&f, &m, n)`, with `d = deg m - 1 - n`; `Err` unless the fraction is in lowest terms, where Sage returns the row of `partial_bezout(&m, &f, n + 1)` |
| An irreducible polynomial of degree `n` | `R.irreducible_element(n)`, `R.irreducible_element(n, algorithm='first_lexicographic')` | `IrreduciblePolynomial(F, n)`, `RandomIrreduciblePolynomial(F, n)` | — | `first_irreducible::<F>(n)`, the lexicographically least; `random_irreducible::<F, _>(n, &mut rng)` |
| How many irreducible polynomials of degree `n` | `pari.ffnbirred(q, n)` | `NumberOfPrimePolynomials(q, n)` | — | `count_irreducibles(&q, n)`, a `BigUInt` |
| A primitive polynomial | `R.irreducible_element(n, algorithm='primitive')` | `PrimitivePolynomial(F, n)` | — | `random_primitive::<F, _>(n, &budget, &mut rng)` |
| Primitivity test | `f.is_primitive()` | `IsPrimitive(f)` | — | `is_primitive_polynomial(&f, &budget, &mut rng)`, `Err` if the budget cannot factor `q^n - 1` |
| Cyclotomic polynomial over `F` | `R.cyclotomic_polynomial(n)` | `CyclotomicPolynomial(n)` | — | `cyclotomic_polynomial::<F>(n)` |
| How it factors over `F` | `[(g.degree(), e) for g, e in R.cyclotomic_polynomial(n).factor()]` | — | — | `cyclotomic_factor_pattern::<F>(n)`, without factoring |
| Conway polynomial | `conway_polynomial(p, n)` | `ConwayPolynomial(p, n)` | — | `conway_polynomial::<F>(n)`, `conway_polynomial_coefficients(p, n)`; a table to `p <= 97`, `None` outside it |

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    berlekamp_massey, compose_mod, conway_polynomial, conway_polynomial_coefficients,
    count_irreducibles, crt, cyclotomic_factor_pattern, cyclotomic_polynomial, discriminant,
    evaluate, factorize,
    fields::Zp13,
    first_irreducible, gcd,
    integers::{big_uint::BigUInt, EcmBudget},
    interpolate, inverse_mod, is_irreducible, is_primitive_polynomial, is_squarefree,
    lagrange_interpolate, lcm, multipoint_evaluate, partial_bezout, pow_mod, random_irreducible,
    random_primitive, rational_reconstruct, resultant, roots, xgcd, FFTDomain, FiniteField,
    KnownOrder, ModularComposer, One, Polynomial, UnivariatePolynomial, Zero,
};

type F = Zp13;
type P = UnivariatePolynomial<F>;
let mut rng = StdRng::seed_from_u64(1);
let poly = |c: &[u64]| P::new(&c.iter().map(|&v| F::new(v)).collect::<Vec<_>>());

// f = x^2 - 1 = (x - 1)(x + 1) and g = x^2 + 3x + 2 = (x + 1)(x + 2), ascending coefficients.
let (f, g) = (poly(&[12, 0, 1]), poly(&[2, 3, 1]));
assert_eq!(P::try_from("x^2 + 3*x + 2").unwrap(), g);
assert_eq!(P::from_zeros(&[F::new(1), F::new(12)]), f);
assert_eq!((f.degree(), f.coefficients().last()), (2, Some(&F::one())));
assert_eq!(f.eval(&F::new(3)), F::new(8));

let (quotient, remainder) = f.div_with_remainder(&g);
assert_eq!(&(&quotient * &g) + &remainder, f);
assert_eq!((&f / &g, &f % &g), (quotient, remainder));
assert_eq!((g.pow(2), &f + &g), (&g * &g, poly(&[1, 3, 2])));

let x_plus_1 = poly(&[1, 1]);
assert_eq!(gcd(&f, &g), x_plus_1);
assert_eq!(&lcm(&f, &g) * &x_plus_1, &f * &g);
let (d, u, v) = xgcd(&f, &g);
assert_eq!((&(&u * &f) + &(&v * &g), &d), (x_plus_1.clone(), &x_plus_1));
// A common root, so the resultant vanishes.
assert_eq!(resultant(&f, &g), F::zero());
// Euclid on (x^4, g), halted below degree 1: the remainder is v*g modulo x^4.
let x4 = poly(&[0, 0, 0, 0, 1]);
let (v, r) = partial_bezout(&x4, &g, 1);
assert_eq!((&(&v * &g) % &x4, r.degree()), (r.clone(), 0));

// The discriminant of x^2 - 1 is b^2 - 4ac = 4, and a square is not squarefree.
assert_eq!(discriminant(&f), F::new(4));
assert!(is_squarefree(&g) && !is_squarefree(&f.pow(2)));
// g is a unit modulo h = x^3 + 2, and shares x + 1 with f.
let h = poly(&[2, 0, 0, 1]);
assert!((&(&g * &inverse_mod(&g, &h).unwrap()) % &h).is_one());
assert!(inverse_mod(&g, &f).is_err());
// 1 modulo x and 2 modulo x + 1: that is 1 - x.
let system = [(poly(&[1]), poly(&[0, 1])), (poly(&[2]), x_plus_1.clone())];
assert_eq!(crt(&system), Ok(poly(&[1, 12])));
// x^3 + x^2 is x^2 / (1 - x) modulo x^4, written with a monic denominator.
let series = poly(&[0, 0, 1, 1]);
assert_eq!(rational_reconstruct(&series, &x4, 2), Ok((poly(&[0, 0, 12]), poly(&[12, 1]))));
assert!(rational_reconstruct(&series, &x4, 1).is_err());

let x = poly(&[0, 1]);
assert_eq!(f.compose(&x_plus_1), poly(&[0, 2, 1])); // (x + 1)^2 - 1
assert_eq!(compose_mod(&f, &g, &x), poly(&[3])); // f(g(0)) = f(2)
assert_eq!(ModularComposer::new(&g, &x).compose(&f), poly(&[3]));
assert_eq!(pow_mod(&x, 13, &f), x); // x^13 = x modulo x^2 - 1

let mut zeros = roots(&f, &mut rng);
zeros.sort_by_key(|zero| zero.value());
assert_eq!(zeros, vec![F::new(1), F::new(12)]);
assert_eq!(factorize(&g, &mut rng).len(), 2);
// -2 is not a square modulo 13.
assert!(is_irreducible(&poly(&[2, 0, 1])) && !is_irreducible(&f));

let points = [F::new(1), F::new(2), F::new(3)];
let values = multipoint_evaluate(&f, &points);
assert_eq!(values, vec![F::new(0), F::new(3), F::new(8)]);
assert_eq!(lagrange_interpolate(points.into_iter().zip(values).collect()), f);

// The same round trip on the 4th roots of unity, by the transform.
let domain = FFTDomain::from_generator(F::try_root_of_unity(4, &mut rng).unwrap(), 4);
assert_eq!(interpolate(&evaluate(&f, &domain), &domain), f);

// Fibonacci modulo 13 satisfies s[k+2] - s[k+1] - s[k] = 0.
let fibonacci = [0, 1, 1, 2, 3, 5, 8, 13].map(F::new);
assert_eq!(berlekamp_massey(&fibonacci), vec![F::new(12), F::new(12), F::new(1)]);

// x^5 + 4x + 2 is the least monic irreducible quintic, one of (13^5 - 13) / 5.
assert_eq!(first_irreducible::<F>(5).unwrap(), poly(&[2, 4, 0, 0, 0, 1]));
assert!(is_irreducible(&random_irreducible::<F, _>(5, &mut rng).unwrap()));
assert_eq!(count_irreducibles(&BigUInt::new_from_u64(13), 5), BigUInt::new_from_u64(74256));
// Primitivity factors 13^n - 1 under a budget; x^2 + 2 is irreducible and not primitive.
let budget = EcmBudget::for_digits(10);
let primitive = random_primitive::<F, _>(3, &budget, &mut rng).unwrap();
assert_eq!(is_primitive_polynomial(&primitive, &budget, &mut rng), Ok(true));
assert_eq!(is_primitive_polynomial(&poly(&[2, 0, 1]), &budget, &mut rng), Ok(false));
// Phi_7 is three quadratics over GF(13), where 13 has order 2 modulo 7.
assert_eq!(cyclotomic_polynomial::<F>(7).unwrap(), poly(&[1; 7]));
let pattern = cyclotomic_factor_pattern::<F>(7).unwrap();
assert_eq!((pattern.factors, pattern.degree, pattern.multiplicity), (3, 2, 1));
// C(13,3) = x^3 + 2x + 11.
assert_eq!(conway_polynomial::<F>(3).unwrap(), poly(&[11, 2, 0, 1]));
assert_eq!(conway_polynomial_coefficients(13, 3), Some(vec![11, 2, 0, 1]));
```

## Multivariate polynomials

[Polynomials](polynomials.md) is the guide. `MultivariatePolynomial<N, F>` is sparse, in `N`
variables indexed from 0. `parse` reads Sage-style text against a list of variable names, and the
first name is the greatest variable.

| Operation | Sage | Magma | Singular | Zeebra |
|---|---|---|---|---|
| The ring, grevlex | `R.<x,y,z> = PolynomialRing(GF(32003), order='degrevlex')` | `R<x,y,z> := PolynomialRing(GF(32003), 3, "grevlex");` | `ring r = 32003,(x,y,z),dp;` | `MultivariatePolynomial<3, Zp32003>`, with `MonomialOrder::GradedReverseLexicographic` passed where an order matters |
| Lex, graded lex | `order='lex'`, `order='deglex'` | `"lex"`, `"glex"` | `lp`, `Dp` | `MonomialOrder::Lexicographic`, `MonomialOrder::GradedLexicographic` |
| Weighted order | `TermOrder('wdegrevlex', (1,2,4))` | `"weight"` with a weight matrix | `wp(1,2,4)` | `MonomialOrder::weighted(&[1, 2, 4], tie_break)` |
| Elimination (block) order | `TermOrder('lex', 1) + TermOrder('degrevlex', 2)` | `"elim", 1` | `(lp(1),dp(2))` | `MonomialOrder::Block(BlockOrder::checked(3, 1, prefix, suffix)?)` |
| A polynomial | `x^2*y + 3*x*z + 2` | `x^2*y + 3*x*z + 2` | `poly f = x2y+3xz+2;` | `MultivariatePolynomial::parse("x^2*y + 3*x*z + 2", ["x", "y", "z"])` |
| Total degree, degree in a variable | `f.degree()`, `f.degree(x)` | `TotalDegree(f)`, `Degree(f, 1)` | `deg(f)`, `deg(f, intvec(1,0,0))` | `f.degree()`, `f.degree_in(0)` |
| Evaluate | `f(1, 2, 3)` | `Evaluate(f, [1, 2, 3])` | `subst(f, x, 1, y, 2, z, 3)` | `f.eval(&[a, b, c])` |
| Fix one variable | `f.subs(z=0)` | `Evaluate(f, 3, 0)` | `subst(f, z, 0)` | `f.substitute(2, c)` |
| Substitute polynomials | `f(g0, g1, g2)` | `Evaluate(f, [g0, g1, g2])` | `map phi = r, g0, g1, g2; phi(f)` | `f.compose(&[g0, g1, g2])` |
| Partial derivative | `f.derivative(x)` | `Derivative(f, 1)` | `diff(f, x)` | `f.derivative(0)` |
| Leading monomial, coefficient, term | `f.lm()`, `f.lc()`, `f.lt()` | `LeadingMonomial(f)`, `LeadingCoefficient(f)`, `LeadingTerm(f)` | `leadmonom(f)`, `leadcoef(f)`, `lead(f)` | `f.leading_monomial(order)`, `f.leading_coefficient(order)`, `f.leading_term(order)` |
| Terms | `list(f)` | `Terms(f)` | `f[i]` | `f.terms()` |
| GCD | `f.gcd(g)` | `Gcd(f, g)` | `gcd(f, g)` | `f.gcd(&g)` |
| Exact division | `f // g` | `ExactQuotient(f, g)` | `f / g` | `f.exact_div(&g)`, an `Option` |
| Content in a variable | `f.polynomial(y).content_ideal().gen(0)` | — | — | `f.content(1)`, `f.primitive_part(1)` |
| Squarefree decomposition | — | `SquarefreeFactorization(f)` | `sqrfree(f)` | `f.squarefree_decomposition()`, `f.squarefree_part()` |
| Factor | `f.factor()` | `Factorization(f)` | `factorize(f)` | `f.factorize(&mut rng)`, a `Result`; a small field is factored through an extension ([polynomials](polynomials.md#factoring-multivariate-polynomials)) |
| Absolute irreducibility | `len(f.change_ring(GF(q^d)).factor()) == 1` for `f` irreducible of degree `d` | `IsAbsolutelyIrreducible(f)` | — | `f.is_absolutely_irreducible(&mut rng)`, a `Result` ([polynomials](polynomials.md#small-fields-and-absolute-irreducibility)) |
| Division by several polynomials | `f.reduce([g1, g2])` | — | `reduce(f, ideal(g1, g2))`, `division(f, ideal(g1, g2))` | `f.normal_form(&[g1, g2], order)`, `f.multi_div_rem(&[g1, g2], order)` |
| S-polynomial | — | `SPolynomial(f, g)` | `spoly(f, g)` (`teachstd.lib`) | `grobner::s_polynomial(&f, &g, order)` |
| Named variables, arity chosen at run time | `PolynomialRing(F, names)` | `PolynomialRing(F, n)` | `ring r = p,(x(1..n)),dp;` | `runtime_ring::PolynomialRing::new(field, &names, order)`, with the `runtime-ring` feature ([a ring chosen at run time](runtime-ring.md#a-ring-as-a-value)) |
| A ring over `GF(p^k)` with a named generator | `PolynomialRing(GF(p^k, 'a'), names)` | `PolynomialRing(GF(p, k), n)` | `ring r = (p^k,a),(x,y),dp;` | `PolynomialRing::new(Field::extension(p, k)?, &names, order)`; coefficients parse and print in `a` ([over an extension field](runtime-ring.md#over-an-extension-field)) |
| A subfield's polynomial in the larger field's ring | `f.change_ring(K)` | `ChangeRing(f, K)` | `imap(r, f)` | `ring.embed(&f)`, for the prime field and for Conway moduli |

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    fields::Zp32003, grobner::s_polynomial, BlockOrder, BlockOrderKind, FiniteField, Monomial,
    MonomialOrder, MultivariatePolynomial, WeightedTieBreak,
};

type F = Zp32003;
type R = MultivariatePolynomial<3, F>;
let parse = |text: &str| R::parse(text, ["x", "y", "z"]).unwrap();
let grevlex = MonomialOrder::GradedReverseLexicographic;
let lex = MonomialOrder::Lexicographic;

let f = parse("x^2*y + 3*x*z + 2");
assert_eq!((f.degree(), f.degree_in(0), f.terms().len()), (3, 2, 3));
assert_eq!(f.eval(&[F::new(1), F::new(2), F::new(3)]), F::new(13));
assert_eq!(f.substitute(2, F::new(0)), parse("x^2*y + 2"));
assert_eq!(f.derivative(0), parse("2*x*y + 3*z"));
assert_eq!(f.leading_monomial(grevlex), Monomial::new(&[2, 1, 0]));
assert_eq!(f.leading_coefficient(grevlex), F::new(1));
let lead: (F, Monomial<3>) = f.leading_term(grevlex).into();
assert_eq!(lead, (F::new(1), Monomial::new(&[2, 1, 0])));
// y^3 + x leads with y^3 by degree, and with x under lex.
let h = parse("y^3 + x");
assert_eq!(h.leading_monomial(grevlex), Monomial::new(&[0, 3, 0]));
assert_eq!(h.leading_monomial(lex), Monomial::new(&[1, 0, 0]));
assert_eq!(h.leading_monomial(MonomialOrder::GradedLexicographic), Monomial::new(&[0, 3, 0]));

// The weighted and the block order: x alone outweighs y^3 at weights (4, 1, 1), and under a
// block order that puts x first.
let weighted = MonomialOrder::weighted(&[4, 1, 1], WeightedTieBreak::LastVariableFirst).unwrap();
let block = MonomialOrder::Block(
    BlockOrder::checked(
        3,
        1,
        BlockOrderKind::Lexicographic,
        BlockOrderKind::GradedReverseLexicographic,
    )
    .unwrap(),
);
assert_eq!(h.leading_monomial(weighted), Monomial::new(&[1, 0, 0]));
assert_eq!(h.leading_monomial(block), Monomial::new(&[1, 0, 0]));

let shared = parse("x + y");
let (a, b) = (&parse("x - z") * &shared, &parse("y*z + 1") * &shared);
assert_eq!(a.gcd(&b), shared);
assert_eq!(a.exact_div(&shared), Some(parse("x - z")));
assert_eq!(a.exact_div(&parse("y*z + 1")), None);
let c = parse("x*y^2 + x");
assert_eq!((c.content(1), c.primitive_part(1)), (parse("x"), parse("y^2 + 1")));
let square = &shared * &shared;
assert_eq!(square.squarefree_decomposition().unwrap(), vec![(shared.clone(), 2)]);
assert_eq!(square.squarefree_part().unwrap(), shared);
// (x + y)^2 * (x - z): the irreducible factors with multiplicities, in no fixed order.
let mut rng = StdRng::seed_from_u64(0);
let product = &square * &parse("x - z");
let mut factors = product.factorize(&mut rng).unwrap().into_factors();
factors.sort_by_key(|(_, multiplicity)| *multiplicity);
assert_eq!(factors, vec![(parse("x - z"), 1), (shared.clone(), 2)]);

// x*y under x -> x + y, y -> x - y.
let substituted = parse("x*y").compose(&[parse("x + y"), parse("x - y"), parse("z")]);
assert_eq!(substituted, parse("x^2 - y^2"));

// x^2*y + y = x*(x*y - 1) + (x + y).
let divisors = [parse("x*y - 1")];
let (quotients, remainder) = parse("x^2*y + y").multi_div_rem(&divisors, grevlex);
assert_eq!((quotients, &remainder), (vec![parse("x")], &parse("x + y")));
assert_eq!(parse("x^2*y + y").normal_form(&divisors, grevlex), remainder);
// S(x^2 - y, x*y - 1) = y*(x^2 - y) - x*(x*y - 1) = x - y^2.
let s = s_polynomial(&parse("x^2 - y"), &parse("x*y - 1"), grevlex);
assert_eq!(s, parse("x - y^2"));
```

## Linear algebra

[Linear algebra](linear-algebra.md) is the guide. `linalg::Matrix<F>` is dense and row-major, and
the `matrix!` macro writes a literal with `;` between rows. A subspace comes back as a `Matrix`
whose rows are its basis in reduced row echelon form, which is the basis Sage prints.

Mind the side. Sage's `kernel` and Magma's `Nullspace` are **left** kernels, and Magma's
`Solution(A, w)` solves `v * A = w`. Zeebra's `solve` solves `A x = b`, and each kernel says its
side in its name.

| Operation | Sage | Magma | Singular | Zeebra |
|---|---|---|---|---|
| A matrix | `A = matrix(GF(541), [[1,2],[3,4]])` | `A := Matrix(GF(541), 2, 2, [1,2,3,4]);` | `matrix A[2][2] = 1,2,3,4;` | `matrix![f(1), f(2); f(3), f(4)]`, `Matrix::new(2, 2, &elements)` |
| Zero, identity | `zero_matrix(F, m, n)`, `identity_matrix(F, n)` | `ZeroMatrix(F, m, n)`, `IdentityMatrix(F, n)` | `matrix Z[m][n];`, `unitmat(n)` | `Matrix::zero(m, n)`, `Matrix::identity(n)` |
| Shape, entry | `A.dimensions()`, `A[i, j]` | `Nrows(A)`, `Ncols(A)`, `A[i, j]` | `nrows(A)`, `ncols(A)`, `A[i, j]` | `A.shape()`, `A[[i, j]]`, both from 0 |
| Product, power | `A * B`, `A^k` | `A * B`, `A^k` | `A * B`, `power(A, k)` | `&A * &B`, `A.pow(k)` |
| Transpose | `A.transpose()` | `Transpose(A)` | `transpose(A)` | `A.transpose()` |
| Join | `A.augment(B)`, `A.stack(B)` | `HorizontalJoin(A, B)`, `VerticalJoin(A, B)` | `concat(A, B)` | `A.hconcat(&B)`, `A.vconcat(&B)` |
| Rank | `A.rank()` | `Rank(A)` | `rank(A)` | `A.rank()` |
| Determinant | `A.det()` | `Determinant(A)` | `det(A)` | `A.determinant()` |
| Inverse | `A.inverse()`, `A^-1` | `A^-1` | `inverse(A)` | `A.inverse()` |
| Reduced row echelon form | `A.echelon_form()`, `A.rref()` | `EchelonForm(A)` | `rowred(A)` | `linalg::gauss_jordan_elimination(&A)` |
| Pivot columns | `A.pivots()` | — | — | `A.rank_profile()` |
| Row space, column space | `A.row_space()`, `A.column_space()` | `RowSpace(A)`, `RowSpace(Transpose(A))` | — | `A.row_space()`, `A.column_space()` |
| Right kernel, `A x = 0` | `A.right_kernel()`, `A.right_kernel_matrix()` | `NullspaceOfTranspose(A)` | `syz(A)` | `A.right_kernel()` |
| Left kernel, `y A = 0` | `A.left_kernel()`, `A.kernel()` | `Nullspace(A)`, `Kernel(A)` | `syz(transpose(A))` | `A.left_kernel()` |
| Solve `A x = b` | `A.solve_right(b)` | `Solution(Transpose(A), b)` | `lift(A, b)` | `A.solve(&b)`, a `LinearSolution`: `Unique`, `Affine { particular, kernel }` or `Inconsistent` |
| LU decomposition | `A.LU()` | — | `ludecomp(A)` | `linalg::crout_lu(&A)`, `linalg::crout_lu_pivoting(&A)` |
| Characteristic polynomial | `A.charpoly()` | `CharacteristicPolynomial(A)` | `charpoly(A, "x")` | `A.characteristic_polynomial()` |
| Minimal polynomial | `A.minpoly()` | `MinimalPolynomial(A)` | — | `A.minimal_polynomial()`, exact and deterministic |
| Eigenvalues in the field | `A.eigenvalues(extend=False)` | `Eigenvalues(A)` | — | `A.eigenvalues(&mut rng)`, each once, in no fixed order |
| Diagonalizable over the field | `A.is_diagonalizable()` | `IsDiagonalizable(A)` | — | `A.is_diagonalizable_over_base(&mut rng)` |
| Frobenius (rational canonical) form | `A.rational_form()` | `RationalForm(A)` | — | `A.frobenius_form()`: `form()`, `transform()`, `invariant_factors()`; Sage's block order and `format='right'` |
| Invariant factors | `A.rational_form(format='invariants')` | `InvariantFactors(A)` | — | `A.invariant_factors()`, each dividing the next |
| Similar matrices | `A.is_similar(B)` | `IsSimilar(A, B)` | — | `A.is_similar(&B)` |
| Sparse matrix | `matrix(F, m, n, sparse=True)` | `SparseMatrix(F, m, n)` | — | `linalg::sparse::SparseMatrix`, and `linalg::gf2::BitMatrix` over GF(2) |

```rust
use zeebra::{
    fields::{Zp2, Zp541},
    linalg::{
        crout_lu, crout_lu_pivoting, gauss_jordan_elimination,
        gf2::BitMatrix,
        sparse::{SparseMatrix, SparseRow},
        LinearSolution, Matrix, Vector,
    },
    matrix, FiniteField, One, UnivariatePolynomial,
};
use rand::{rngs::StdRng, SeedableRng};

type F = Zp541;
let f = F::new;

let a: Matrix<F> = matrix![f(1), f(2); f(3), f(4)];
assert_eq!(a, Matrix::new(2, 2, &[f(1), f(2), f(3), f(4)]));
assert_eq!((a.shape(), a[[1, 0]], a.transpose()[[1, 0]]), ((2, 2), f(3), f(2)));
assert_eq!((a.rank(), a.determinant().unwrap()), (2, f(539))); // 1*4 - 2*3 = -2
assert_eq!(&a * &a.inverse().unwrap(), Matrix::identity(2));
assert_eq!(a.pow(2).unwrap(), &a * &a);
assert_eq!(a.hconcat(&Matrix::identity(2)).unwrap().shape(), (2, 4));
assert_eq!(a.vconcat(&Matrix::zero(1, 2)).unwrap().shape(), (3, 2));
assert_eq!(gauss_jordan_elimination(&a), Matrix::identity(2));
let (lower, upper) = crout_lu(&a).unwrap();
assert_eq!(&lower * &upper, a);
let (lower, upper, permutation) = crout_lu_pivoting(&a).unwrap();
assert_eq!(&permutation * &a, &lower * &upper);

// Rank 2: row 3 is the sum of rows 1 and 2, and column 2 is twice column 1.
let b: Matrix<F> = matrix![
    f(1), f(2), f(0), f(3);
    f(0), f(0), f(1), f(4);
    f(1), f(2), f(1), f(7)
];
assert_eq!(b.rank_profile(), vec![0, 2]);
assert_eq!(b.row_space(), matrix![f(1), f(2), f(0), f(3); f(0), f(0), f(1), f(4)]);
assert_eq!(b.column_space(), matrix![f(1), f(0), f(1); f(0), f(1), f(1)]);
assert_eq!(b.left_kernel(), matrix![f(1), f(1), f(540)]);
let kernel = b.right_kernel();
assert_eq!(kernel.shape(), (2, 4));
assert_eq!(&b * &kernel.transpose(), Matrix::zero(3, 2));

let rhs = Vector::new(&[f(3), f(4), f(7)]);
match b.solve(&rhs).unwrap() {
    LinearSolution::Affine { particular, kernel: directions } => {
        assert_eq!(&b * &particular, rhs);
        assert_eq!(directions, kernel);
    }
    other => panic!("expected an affine family, got {other:?}"),
}
let outside = Vector::new(&[f(3), f(4), f(8)]);
assert_eq!(b.solve(&outside), Ok(LinearSolution::Inconsistent));
assert!(matches!(a.solve(&Vector::new(&[f(5), f(6)])), Ok(LinearSolution::Unique(_))));

// det(x I - a) = x^2 - 5x - 2, irreducible modulo 541, so a has no eigenvalue in the field.
let mut rng = StdRng::seed_from_u64(0);
let quadratic = UnivariatePolynomial::new(&[f(539), f(536), f(1)]);
assert_eq!(a.characteristic_polynomial(), Ok(quadratic.clone()));
assert_eq!(a.minimal_polynomial(), Ok(quadratic));
assert_eq!(a.eigenvalues(&mut rng), Ok(vec![]));
assert_eq!(a.is_diagonalizable_over_base(&mut rng), Ok(false));
// diag(2, 2, 5): the minimal polynomial (x - 2)(x - 5) drops the repeated factor.
let d = Matrix::from_diag(&[f(2), f(2), f(5)]);
assert_eq!(d.minimal_polynomial(), Ok(UnivariatePolynomial::new(&[f(10), f(534), f(1)])));
assert_eq!(d.eigenvalues(&mut rng).unwrap().len(), 2);
assert_eq!(d.is_diagonalizable_over_base(&mut rng), Ok(true));
// Its invariant factors are x - 2 and (x - 2)(x - 5), and the form is their companion blocks.
let frobenius = d.frobenius_form().unwrap();
let linear = UnivariatePolynomial::new(&[f(539), f(1)]);
assert_eq!(frobenius.invariant_factors(), [linear, d.minimal_polynomial().unwrap()]);
assert_eq!(frobenius.form(), &matrix![f(2), f(0), f(0); f(0), f(0), f(531); f(0), f(1), f(7)]);
let p = frobenius.transform();
assert_eq!(&d * p, p * frobenius.form());
assert_eq!(d.is_similar(frobenius.form()), Ok(true));
assert_eq!(d.is_similar(&Matrix::from_diag(&[f(2), f(5), f(5)])), Ok(false));

// Sparse rows are (column, value) pairs, and over GF(2) they pack to one bit an entry.
let one = Zp2::one();
let rows = vec![SparseRow::new(&[(0, one), (1, one)]), SparseRow::new(&[(1, one), (2, one)])];
let packed = BitMatrix::from_sparse(&SparseMatrix::new(3, rows));
assert!(packed.get(0, 0) && packed.get(1, 2) && !packed.get(0, 2));
```

## Ideals and Gröbner bases

[Gröbner bases](grobner-bases.md) and [F4 and Hilbert functions](f4.md) are the guides. `I` and `J`
are slices of generators, and `G` is a basis already computed under `order`. The operations that
compute a basis take an `F4Options`, whose limits come back as typed errors. `saturate`,
`ideal_quotient`, `intersect` and `radical_contains` work in one more variable and name both
widths: `saturate::<N, M, _>` with `M = N + 1`.

| Operation | Sage | Magma | Singular | Zeebra |
|---|---|---|---|---|
| An ideal | `I = R.ideal([f, g])` | `I := ideal<R \| f, g>;` | `ideal I = f, g;` | `let ideal = [f, g];` |
| Reduced Gröbner basis | `I.groebner_basis()` | `GroebnerBasis(I)` | `option(redSB); std(I)`, `groebner(I)`, `slimgb(I)` | `grobner::f4(&I, order)`, `f4_with_options(&I, order, &options)` |
| The same by Buchberger's algorithm | `I.groebner_basis('toy:buchberger2')` | — | `std(I)` | `grobner::buchberger(&I, order)` |
| Is this a Gröbner basis | `Ideal(G).basis_is_groebner()` | `IsGroebner(G)` | — | `grobner::is_grobner_basis(&G, order)` |
| Change the order to lex | `I.transformed_basis('fglm')` | `ChangeOrder(I, "lex")` | `fglm(r, G)`, `stdfglm(I)` | `grobner::fglm_to_lex(&G, order)` |
| Normal form | `f.reduce(G)`, `I.reduce(f)` | `NormalForm(f, I)` | `reduce(f, G)` | `f.normal_form(&G, order)` |
| Membership | `f in I` | `f in I` | `reduce(f, std(I)) == 0` | `grobner::ideal_contains(&I, &f, &options)` |
| Radical membership | `f in I.radical()` | `IsInRadical(f, I)` | `rad_con(f, I)` | `grobner::radical_contains::<N, M, _>(&I, &f, &options)` |
| Inclusion, equality | `I <= J`, `I == J` | `I subset J`, `I eq J` | `size(reduce(I, std(J))) == 0` | `grobner::is_subideal(&I, &J, &options)`, `ideals_equal(&I, &J, &options)` |
| Is a proper ideal | `not I.is_one()` | `IsProper(I)` | `reduce(1, std(I)) != 0` | `grobner::is_proper(&I, &options)` |
| Sum, product, power | `I + J`, `I * J`, `I^k` | `I + J`, `I * J`, `I^k` | `I + J`, `I * J`, `I^k` | `grobner::ideal_sum(&I, &J, order, &options)`, `ideal_product(…)`, `ideal_power(&I, k, order, &options)` |
| Intersection | `I.intersection(J)` | `I meet J` | `intersect(I, J)` | `grobner::intersect::<N, M, _>(&I, &J, order, &options)` |
| Quotient `I : g` | `I.quotient(R.ideal(g))` | `ColonIdeal(I, g)` | `quotient(I, ideal(g))` | `grobner::ideal_quotient::<N, M, _>(&I, &g, order, &options)` |
| Saturation `I : g^∞` | `I.saturation(R.ideal(g))[0]` | `Saturation(I, g)` | `sat(I, ideal(g))` | `grobner::saturate::<N, M, _>(&I, &g, order, &options)`, `saturate_by_variable` |
| Elimination ideal | `I.elimination_ideal([x])` | `EliminationIdeal(I, {y, z})`, which names the variables kept | `eliminate(I, x)` | `grobner::eliminate::<N, K, _>(&I, &[0], order, &options)`, in the ring of the `K` variables kept |
| Krull dimension | `I.dimension()` | `Dimension(I)` | `dim(std(I))` | `grobner::krull_dimension(&G, order)` |
| Zero-dimensional or not | `I.dimension() == 0` | `IsZeroDimensional(I)` | `dim(std(I)) == 0` | `grobner::classify_ideal(&G, order)` |
| Dimension of `R/I` as a vector space | `I.vector_space_dimension()` | `Dimension(R/I)` | `vdim(std(I))` | `QuotientBasis::new(&G, order, max)?.dimension()` |
| Monomial basis of `R/I` | `I.normal_basis()` | `MonomialBasis(R/I)` | `kbase(std(I))` | `QuotientBasis::new(&G, order, max)?.monomials()` |
| Multiplication in `R/I` | `R.quotient(I)` | `R/I` | `qring q = std(I);` | `grobner::QuotientAlgebra` |
| Hilbert series | `I.hilbert_series()` | `HilbertSeries(I)` | `hilb(std(I), 1)` | `HilbertSeries::of_basis(&G, order)`, then `numerator()`, `values(d)` |
| Hilbert polynomial, degree | `I.hilbert_polynomial()` | `HilbertPolynomial(I)` | `hilbPoly(I)`, `mult(std(I))` | `series.hilbert_polynomial()`, `series.degree()`, `series.dimension()` on a `HilbertSeries`; `grobner::affine_hilbert_series(&G, order)` builds it when `I` is not homogeneous |
| Radical | `I.radical()` | `Radical(I)` | `radical(I)` (`primdec.lib`) | `grobner::radical_zero_dimensional(&I, order, &RadicalOptions::default())`, zero-dimensional ideals only |
| Is a radical ideal | `I.radical() == I` | `IsRadical(I)` | `size(reduce(radical(I), std(I))) == 0` | `grobner::is_radical_zero_dimensional(&I, &RadicalOptions::default())`, zero-dimensional ideals only |
| Primary decomposition | `I.primary_decomposition()`, `I.complete_primary_decomposition()` | `PrimaryDecomposition(I)` | `primdecGTZ(I)`, `primdecSY(I)` (`primdec.lib`) | `grobner::primary_decomposition_zero_dimensional(&I, order, &mut rng, &PrimaryOptions::default())?.components`, zero-dimensional ideals only |
| Minimal primes | `I.minimal_associated_primes()` | `RadicalDecomposition(I)` | `minAssGTZ(I)` (`primdec.lib`) | `grobner::minimal_primes_zero_dimensional(&I, order, &mut rng, &PrimaryOptions::default())`, zero-dimensional ideals only |
| Syzygies | `I.syzygy_module()` | `SyzygyModule([f, g])` | `syz(I)` | `grobner::syzygies::<N, M, _>(&I, &options)`, with `M` at least `N` + the number of generators + 1 |
| Cofactors of a member | `f.lift(I)` | `Coordinates(I, f)` | `lift(I, f)` | `grobner::lift::<N, M, _>(&I, &f, &options)`, `None` outside the ideal; `multi_div_rem` gives them against a Gröbner basis |

```rust
use zeebra::{
    fields::Zp32003,
    grobner::{
        affine_hilbert_series, buchberger, classify_ideal, eliminate, f4, f4_with_options,
        fglm_to_lex, hilbert::HilbertSeries, ideal_contains, ideal_power, ideal_product,
        ideal_quotient, ideal_sum, ideals_equal, intersect, is_grobner_basis, is_proper,
        is_radical_zero_dimensional, is_subideal, krull_dimension, minimal_primes_zero_dimensional,
        lift, primary_decomposition_zero_dimensional, radical_contains, radical_zero_dimensional,
        saturate, saturate_by_variable, syzygies, F4Options, FglmOptions, IdealClass,
        PrimaryOptions, QuotientAlgebra, QuotientBasis, RadicalOptions,
    },
    Monomial, MonomialOrder, MultivariatePolynomial,
};

type F = Zp32003;
let parse = |text: &str| MultivariatePolynomial::<2, F>::parse(text, ["x", "y"]).unwrap();
let (grevlex, lex) = (MonomialOrder::GradedReverseLexicographic, MonomialOrder::Lexicographic);
let options = F4Options::default();

// Six points: y is a cube root of one and x a square root of y.
let ideal = [parse("x^2 - y"), parse("y^3 - 1")];
let basis = f4(&ideal, grevlex).unwrap();
assert_eq!(basis, buchberger(&ideal, grevlex));
assert_eq!(basis, f4_with_options(&ideal, grevlex, &options).unwrap().0);
assert!(is_grobner_basis(&basis, grevlex));
assert_eq!(fglm_to_lex(&basis, grevlex).unwrap(), f4(&ideal, lex).unwrap());

// x^6 - 1 is a member: x^2 = y and y^3 = 1.
assert!(parse("x^6 - 1").normal_form(&basis, grevlex).is_zero());
assert!(ideal_contains(&ideal, &parse("x^6 - 1"), &options).unwrap());
assert!(!ideal_contains(&ideal, &parse("x - 1"), &options).unwrap());
assert!(is_proper(&ideal, &options).unwrap());
// Division by a Gröbner basis leaves no remainder on a member, and returns the cofactors.
let (cofactors, rest) = parse("x^6 - 1").multi_div_rem(&basis, grevlex);
let combination = &(&cofactors[0] * &basis[0]) + &(&cofactors[1] * &basis[1]);
assert_eq!((rest.is_zero(), combination), (true, parse("x^6 - 1")));
// Against the generators themselves, in a working ring of 2 + 2 + 1 variables.
let cofactors = lift::<2, 5, _>(&ideal, &parse("x^6 - 1"), &options).unwrap().unwrap();
let combination = &(&cofactors[0] * &ideal[0]) + &(&cofactors[1] * &ideal[1]);
assert_eq!(combination, parse("x^6 - 1"));
assert_eq!(lift::<2, 5, _>(&ideal, &parse("x - 1"), &options).unwrap(), None);
// Two coprime generators have one syzygy, the Koszul relation, up to a constant.
let relations = syzygies::<2, 5, _>(&ideal, &options).unwrap();
assert_eq!(relations.len(), 1);
let relation = &(&relations[0][0] * &ideal[0]) + &(&relations[0][1] * &ideal[1]);
assert!(relation.is_zero());

assert_eq!(classify_ideal(&basis, grevlex), IdealClass::ZeroDimensional);
assert_eq!(krull_dimension(&basis, grevlex), Some(0));
let quotient = QuotientBasis::new(&basis, grevlex, 1 << 20).unwrap();
assert_eq!(quotient.dimension(), 6);
assert_eq!(quotient.monomials()[0], Monomial::one());
let algebra = QuotientAlgebra::new(&basis, grevlex, &FglmOptions::default()).unwrap();
assert_eq!(algebra.multiply_by_variable(0, &algebra.one()).len(), 6);

// The projection onto y forgets x.
let image = eliminate::<2, 1, _>(&ideal, &[0], grevlex, &options).unwrap();
assert_eq!(image, vec![MultivariatePolynomial::<1, F>::parse("y^3 - 1", ["y"]).unwrap()]);

// <x^2, y^2> is homogeneous: its Hilbert series is (1 - t^2)^2 / (1 - t)^2 = 1 + 2t + t^2.
let squares = [parse("x^2"), parse("y^2")];
let series = HilbertSeries::of_basis(&squares, grevlex).unwrap();
assert_eq!(series.numerator(), &[1, 0, -2, 0, 1]);
assert_eq!(series.values(3).unwrap(), vec![1, 2, 1, 0]);
// Reduced, that is 1 + 2t + t^2 over no power of 1 - t: dimension 0, degree 4, polynomial 0.
assert_eq!(series.to_string(), "1 + 2*t + t^2");
assert_eq!((series.dimension().unwrap(), series.degree().unwrap()), (Some(0), 4));
assert!(series.hilbert_polynomial().unwrap().is_zero());
// The six points are not homogeneous. Their affine Hilbert polynomial is the constant 6.
let affine = affine_hilbert_series(&basis, grevlex).unwrap();
assert_eq!(affine.hilbert_polynomial().unwrap().to_string(), "6");
assert_eq!(affine.degree().unwrap(), 6);
// x + y is nilpotent modulo it and not in it.
assert!(radical_contains::<2, 3, _>(&squares, &parse("x + y"), &options).unwrap());
// Its radical is the origin, which is radical; the six points above are simple, so `ideal` is too.
let limits = RadicalOptions::default();
let origin = radical_zero_dimensional(&squares, grevlex, &limits).unwrap();
assert_eq!(origin, vec![parse("x"), parse("y")]);
assert!(!is_radical_zero_dimensional(&squares, &limits).unwrap());
assert!(is_radical_zero_dimensional(&ideal, &limits).unwrap());
// `squares` is primary, the origin four times. The six points are four primes over GF(32003):
// (±1, 1), and two conjugate pairs where y is a primitive cube root of one.
let mut rng = rand::rngs::OsRng;
let budget = PrimaryOptions::default();
let primary = primary_decomposition_zero_dimensional(&squares, grevlex, &mut rng, &budget).unwrap();
assert_eq!(primary.components.len(), 1);
assert_eq!(primary.components[0].prime, origin);
assert_eq!(primary.components[0].multiplicity, 4);
let primes = minimal_primes_zero_dimensional(&ideal, grevlex, &mut rng, &budget).unwrap();
assert_eq!(primes.len(), 4);
assert!(primes.contains(&vec![parse("x - 1"), parse("y - 1")]));

// The origin and the line x = 0.
let (point, line) = ([parse("x"), parse("y")], [parse("x")]);
assert!(is_subideal(&line, &point, &options).unwrap());
assert!(ideals_equal(&point, &[parse("x + y"), parse("x - y")], &options).unwrap());
assert_eq!(ideal_sum(&point, &line, grevlex, &options).unwrap().len(), 2);
let product = ideal_product(&point, &line, grevlex, &options).unwrap();
assert_eq!(product, vec![parse("x^2"), parse("x*y")]);
let power = ideal_power(&point, 2, grevlex, &options).unwrap();
assert_eq!(power, vec![parse("x^2"), parse("x*y"), parse("y^2")]);
let meet = intersect::<2, 3, _>(&point, &line, grevlex, &options).unwrap();
assert_eq!(meet, vec![parse("x")]);

// The line x = 0 and the point (1, 0): removing the line leaves the point.
let mixed = [parse("x*y"), parse("x^2 - x")];
let saturated = saturate::<2, 3, _>(&mixed, &parse("x"), grevlex, &options).unwrap();
assert_eq!(saturated, vec![parse("x - 1"), parse("y")]);
let divided = ideal_quotient::<2, 3, _>(&mixed, &parse("x"), grevlex, &options).unwrap();
assert_eq!(divided, saturated);
// A homogeneous ideal saturates by a variable with no extra one: <x*y> : x^∞ = <y>.
let by_x = saturate_by_variable(&[parse("x*y")], 0, grevlex, &options).unwrap();
assert_eq!(by_x, vec![parse("y")]);
```

## Solving

[Solving polynomial systems](solving-systems.md) is the guide. Zeebra returns the points with
coordinates in the base field. A point is an array `[F; N]` in variable order.

| Operation | Sage | Magma | Singular | Zeebra |
|---|---|---|---|---|
| Every point over the base field | `I.variety()` | `Variety(I)` | `ffsolve(I)` (`ffsolve.lib`) | `grobner::solve_zero_dimensional(&I, &mut rng)` |
| One point | `I.variety()[0]` | `Variety(I)[1]` | — | `grobner::solve_one(&I, &mut rng)`, which stops at the first |
| Inconsistent, or no point over the base field | `I.is_one()`, `I.variety() == []` | `IsProper(I)`, `Variety(I)` | — | `grobner::solve_one_with_outcome`, a `SolveOutcome` |
| Points when a variable is free, small fields | `I.variety()` raises an error | — | — | `grobner::solve(&I, &mut rng)`, which enumerates up to an order of 2^20 |
| Adjoin the field equations `x^q - x` | `I + sage.rings.ideal.FieldIdeal(R)` | — | — | `grobner::field_equations::with_field_equations(&I)` |
| Points over GF(2) without a basis | — | — | — | `grobner::gf2_all_points`, `gf2_solve_one` |
| The eliminant in the last of two variables | `I.elimination_ideal([x]).gens()[0]` | `UnivariateEliminationIdealGenerator(I, 2)` | `eliminate(I, x)[1]` | the last element of `fglm_to_lex(&G, order)`; `zeebra --task eliminant` |
| Resultant of two bivariate polynomials | `f.resultant(g, y)` | `Resultant(f, g, 2)` | `resultant(f, g, y)` | `grobner::resultant::bivariate_resultant(&f, &g, 1)` |
| Points over an extension of the base field | `I.variety(GF(p^k))` | `Variety(I, GF(p, k))` | — | `ring.ideal(..)?.solve()` in a `runtime_ring::PolynomialRing` over `Field::extension(p, k)`, or the command line's field line `p^k/m` |

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    fields::{Zp2, Zp2147483647},
    grobner::{
        f4, fglm_to_lex, field_equations::with_field_equations, gf2_all_points, gf2_solve_one,
        resultant::bivariate_resultant, solve, solve_one, solve_one_with_outcome,
        solve_zero_dimensional, Gf2PointOptions, SolveError, SolveOptions, SolveOutcome,
    },
    FiniteField, MonomialOrder, MultivariatePolynomial, Polynomial, Zero,
};

type F = Zp2147483647;
let parse = |text: &str| MultivariatePolynomial::<2, F>::parse(text, ["x", "y"]).unwrap();
let mut rng = StdRng::seed_from_u64(1);

let system = [parse("x^2 - 4"), parse("y - x")];
let mut points = solve_zero_dimensional(&system, &mut rng).unwrap();
points.sort_by_key(|point| point[0].value());
assert_eq!(points, vec![[F::new(2); 2], [F::new(2147483645); 2]]);
let one = solve_one(&system, &mut rng).unwrap().unwrap();
assert!(system.iter().all(|p| p.eval(&one).is_zero()));
assert_eq!(solve(&system, &mut rng).len(), 2);

// The eliminant: the lex basis ends with the polynomial in the last variable alone.
let grevlex = MonomialOrder::GradedReverseLexicographic;
let lex_basis = fglm_to_lex(&f4(&system, grevlex).unwrap(), grevlex).unwrap();
assert_eq!(lex_basis.last(), Some(&parse("y^2 - 4")));
// The same polynomial in x, as a resultant that eliminates y (variable 1).
let eliminated = bivariate_resultant(&parse("y^2 - 4"), &parse("y - x"), 1).unwrap();
assert_eq!((eliminated.degree(), eliminated.eval(&F::new(2))), (2, F::zero()));

// A curve is refused, not enumerated, and "no point" is told apart from "no solution at all".
assert_eq!(solve_one(&[parse("x*y - 1")], &mut rng), Err(SolveError::PositiveDimensional));
let no_point = [parse("x^2 + 1"), parse("y")]; // -1 is not a square modulo 2^31 - 1
let (outcome, _) = solve_one_with_outcome(&no_point, &mut rng, &SolveOptions::default()).unwrap();
assert_eq!(outcome, SolveOutcome::NoBaseFieldPoint);

// Over GF(2), x*y = 0 is two lines over the closure and three points over the field.
let boolean = [MultivariatePolynomial::<2, Zp2>::parse("x*y", ["x", "y"]).unwrap()];
let extended = with_field_equations(&boolean).unwrap();
assert_eq!(solve_zero_dimensional(&extended, &mut rng).unwrap().len(), 3);
let (enumerated, _) = gf2_all_points(&boolean, &Gf2PointOptions::default()).unwrap();
assert_eq!(enumerated.len(), 3);
let (first, _) = gf2_solve_one(&boolean, &Gf2PointOptions::default()).unwrap();
assert!(enumerated.contains(&first.unwrap()));
```

## Codes

[Error-correcting codes](reed-solomon.md) is the guide. `codes::ReedSolomon` is a code in
evaluation form over an `FFTDomain` the caller builds. `codes::LinearCode` is a code given by a
matrix, and `codes::BchCode<F, E>` names its root field `E` as a type and takes the primitive
root, where Sage and Magma choose both.

| Operation | Sage | Magma | Singular | Zeebra |
|---|---|---|---|---|
| A Reed–Solomon code | `C = codes.GeneralizedReedSolomonCode(points, k)` | `C := ReedSolomonCode(n, d);` | — | `codes::ReedSolomon::new(domain, k)` |
| Length, dimension, distance | `C.length()`, `C.dimension()`, `C.minimum_distance()` | `Length(C)`, `Dimension(C)`, `MinimumDistance(C)` | — | `code.block_length()`, `code.message_length()`, `code.distance()` |
| Encode | `C.encode(m)` | `m * GeneratorMatrix(C)` | — | `code.encode(&m)`, `code.encode_systematic(&m)` |
| Decode errors | `C.decode_to_code(r)`, `C.decode_to_message(r)` | `Decode(C, r)` | — | `code.decode(&r)`, a `Correction` with the message, codeword and error positions |
| Recover erasures | `C.decoder('ErrorErasure')` | — | — | `code.recover_erasures(&r, &positions)` |
| Syndrome, codeword test | `C.syndrome(r)`, `r in C` | `Syndrome(r, C)`, `r in C` | — | `code.syndromes(&r)`, `code.is_codeword(&r)` |
| A linear code from a matrix | `C = codes.LinearCode(G)`, `codes.from_parity_check_matrix(H)` | `LinearCode(G)`, `Dual(LinearCode(H))` | — | `LinearCode::from_generator(&g)`, `LinearCode::from_parity_check(&h)` |
| Generator, parity check, dual | `C.generator_matrix()`, `C.parity_check_matrix()`, `C.dual_code()` | `GeneratorMatrix(C)`, `ParityCheckMatrix(C)`, `Dual(C)` | — | `code.generator()`, `code.parity_check()`, `code.dual()` |
| Systematic form | `C.systematic_generator_matrix()`, `C.standard_form()` | `StandardForm(C)` | — | `code.systematic_generator()`, `code.information_set()`, `code.standard_form()` |
| Minimum distance | `C.minimum_distance()` | `MinimumDistance(C)` | — | `code.minimum_distance(max_codewords)`, the bounds in `BudgetExceeded` past the budget |
| Weight distribution | `C.weight_distribution()` | `WeightDistribution(C)` | — | `code.weight_distribution(max_codewords)` |
| Syndrome decoding | `C.decoder("Syndrome").decode_to_code(r)` | `Decode(C, r)` | — | `code.syndrome_table(budget)?.decode(&r)`, `.decode_to_nearest(&r)` |
| Covering radius | `C.decoder("Syndrome").maximum_error_weight()` | `CoveringRadius(C)` | — | `code.syndrome_table(budget)?.covering_radius()` |
| Hamming, simplex, repetition codes | `H = codes.HammingCode(GF(2), 3)`, `H.dual_code()`, `codes.LinearCode(ones_matrix(GF(2), 1, 5))` | `HammingCode(GF(2), 3)`, `SimplexCode(3)`, `RepetitionCode(GF(2), 5)` | — | `LinearCode::<F>::hamming(3)`, `LinearCode::<F>::simplex(3)`, `LinearCode::<F>::repetition(5)` |
| A cyclic code | `codes.CyclicCode(generator_pol=g, length=n)` | `CyclicCode(n, g)` | — | `LinearCode::cyclic(n, &g)` |
| A BCH code | `codes.BCHCode(GF(2), 15, 5, offset=1, primitive_root=a)` | `BCHCode(GF(2), 15, 5)` | — | `BchCode::<Zp2, Gf16>::new(15, root, 1, 5)`, `BchCode::narrow_sense(15, root, 5)` |
| Decode a BCH code | `C.decode_to_code(r)` | `Decode(C, r)` | — | `code.decode(&r)`, up to `(δ - 1) / 2` errors |

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{codes::ReedSolomon, fields::Zp65537, FFTDomain, FiniteField, KnownOrder};

type F = Zp65537;
let mut rng = StdRng::seed_from_u64(1);

// A [16, 10] code on the 16th roots of unity: distance 7, so three errors or six erasures.
let domain = FFTDomain::from_generator(F::two_adic_root_of_unity(4, &mut rng), 16);
let code = ReedSolomon::new(domain, 10).unwrap();
assert_eq!((code.block_length(), code.message_length(), code.distance()), (16, 10, 7));
assert_eq!((code.max_errors(), code.max_erasures()), (3, 6));

let message: Vec<F> = (1..=10).map(F::new).collect();
let codeword = code.encode(&message).unwrap();
assert!(code.is_codeword(&codeword).unwrap());
assert_eq!(code.encode_systematic(&message).unwrap()[..10], message[..]);

let mut received = codeword.clone();
received[2] += F::new(9);
received[7] += F::new(1234);
assert!(!code.is_codeword(&received).unwrap());
assert_eq!(code.syndromes(&received).unwrap().len(), 6);
let decoded = code.decode(&received).unwrap();
assert_eq!((&decoded.message, &decoded.codeword), (&message, &codeword));
assert_eq!(decoded.error_positions, vec![2, 7]);

// Six erasures use the whole distance, so the other ten symbols must be right.
let erased = [0, 1, 4, 9, 11, 15];
let mut punctured = codeword.clone();
erased.iter().for_each(|&position| punctured[position] = F::new(0));
assert_eq!(code.recover_erasures(&punctured, &erased).unwrap().codeword, codeword);
```

```rust
use zeebra::{
    codes::{BchCode, LinearCode},
    fields::{Gf16, Zp2},
    linalg::Matrix,
    FiniteField, UnivariatePolynomial,
};

let bits = |bits: &[u64]| bits.iter().map(|&b| Zp2::new(b)).collect::<Vec<_>>();

// A [5, 2] code from its generator, and the same code from its parity-check matrix.
let g = Matrix::new(2, 5, &bits(&[1, 0, 1, 1, 0, 0, 1, 0, 1, 1]));
let code = LinearCode::from_generator(&g);
assert_eq!((code.length(), code.dimension()), (5, 2));
assert_eq!(code.generator() * &code.parity_check().transpose(), Matrix::zero(2, 3));
let same = LinearCode::from_parity_check(code.parity_check());
assert_eq!(same.systematic_generator(), code.systematic_generator());
assert_eq!(code.information_set(), [0, 1]);
assert_eq!(code.standard_form().0.generator(), code.systematic_generator());
assert_eq!(code.dual().dimension(), 3);

assert_eq!(code.minimum_distance(1_000), Ok(3));
assert_eq!(code.weight_distribution(1_000), Ok(vec![1, 0, 0, 2, 1, 0]));

// One error is corrected through the table of the 2^3 coset leaders.
let table = code.syndrome_table(1_000).unwrap();
assert_eq!(table.covering_radius(), 2);
let codeword = code.encode(&bits(&[1, 1])).unwrap();
let mut received = codeword.clone();
received[4] += Zp2::new(1);
assert_eq!(table.decode(&received).unwrap().codeword, codeword);
assert_eq!(table.decode_to_nearest(&received).unwrap().error_positions, vec![4]);

// The families.
let hamming = LinearCode::<Zp2>::hamming(3).unwrap();
assert_eq!((hamming.length(), hamming.dimension()), (7, 4));
assert_eq!(LinearCode::<Zp2>::simplex(3).unwrap().dimension(), 3);
assert_eq!(LinearCode::<Zp2>::repetition(5).unwrap().minimum_distance(10), Ok(5));
let cyclic = LinearCode::cyclic(7, &UnivariatePolynomial::new(&bits(&[1, 1, 0, 1]))).unwrap();
assert_eq!(cyclic.dimension(), 4);

// The binary [15, 7] BCH code of designed distance 5, on the class of x in GF(16).
let root = Gf16::new(2);
let bch = BchCode::<Zp2, Gf16>::new(15, root, 1, 5).unwrap();
assert_eq!(bch, BchCode::narrow_sense(15, root, 5).unwrap());
assert_eq!((bch.length(), bch.dimension()), (15, 7));
let codeword = bch.encode(&bits(&[1, 0, 1, 1, 0, 0, 1])).unwrap();
let mut received = codeword.clone();
received[3] += Zp2::new(1);
received[11] += Zp2::new(1);
assert_eq!(bch.decode(&received).unwrap().codeword, codeword);
```

## Not planned

These are outside what Zeebra sets out to do, and no issue schedules them.

| Operation | Sage | Magma | Singular | Zeebra |
|---|---|---|---|---|
| Characteristic 0: `QQ`, `ZZ`, number fields, rational reconstruction | `PolynomialRing(QQ, 'x, y, z')` | `PolynomialRing(Rationals(), 3)` | `ring r = 0,(x,y,z),dp;` | not planned ([#1214](https://github.com/mfaulk/zeebra/issues/1214) is unscheduled) |
| Elliptic and hyperelliptic curves | `EllipticCurve(F, [a, b])` | `EllipticCurve([F \| a, b])` | — | not planned |
| Primary decomposition of a positive-dimensional ideal | `I.primary_decomposition()` | `PrimaryDecomposition(I)` | `primdecGTZ(I)` | not planned; the zero-dimensional case is [#2355](https://github.com/mfaulk/zeebra/issues/2355) |
