# Error-correcting codes

Reed–Solomon codes over an FFT domain: encoding, erasure recovery, and a Euclidean decoder that
verifies its own correction. Then [linear codes](#linear-codes) from a generator or a parity-check
matrix, and [BCH codes](#bch-codes).

`codes::ReedSolomon` is an `[n, k]` Reed-Solomon code in evaluation form: a codeword is a
polynomial of degree below `k` evaluated on an FFT domain of `n` points. The domain is the
caller's, as it is for `evaluate` and `interpolate` — only the caller knows which field it is
working over and which sizes that field can host.

```rust
use zeebra::{
    codes::{CodeError, ReedSolomon},
    fields::Zp65537,
    FFTDomain, FiniteField, KnownOrder,
};
use rand::{prelude::StdRng, SeedableRng};

let mut rng = StdRng::seed_from_u64(1);

// A [16, 10] code: six parity symbols, so three errors or six erasures.
let domain = FFTDomain::from_generator(Zp65537::two_adic_root_of_unity(4, &mut rng), 16);
let code = ReedSolomon::new(domain, 10).unwrap();
assert_eq!((code.distance(), code.max_errors(), code.max_erasures()), (7, 3, 6));

let message: Vec<Zp65537> = (1..=10).map(Zp65537::new).collect();
let codeword = code.encode(&message).unwrap();

// Three errors at unknown positions are located and corrected.
let mut received = codeword.clone();
received[2] += Zp65537::new(9);
received[7] += Zp65537::new(1234);
received[13] += Zp65537::new(5);
let decoded = code.decode(&received).unwrap();
assert_eq!(decoded.message, message);
assert_eq!(decoded.error_positions, vec![2, 7, 13]);

// A fourth error is past the radius, and is reported rather than mis-corrected.
received[0] += Zp65537::new(7);
assert_eq!(code.decode(&received), Err(CodeError::Uncorrectable));

// Six erasures are twice as many, because a known position needs no locator. The values at the
// erased positions are ignored, so any placeholder will do.
let mut punctured = codeword.clone();
for position in [0, 1, 4, 9, 11, 15] {
    punctured[position] = Zp65537::new(0);
}
let recovered = code.recover_erasures(&punctured, &[0, 1, 4, 9, 11, 15]).unwrap();
assert_eq!(recovered.codeword, codeword);
```

`encode` reads the message as the polynomial's coefficients, so it does not appear in the codeword.
`encode_systematic` reads it as the polynomial's values on the first `k` domain points instead, at
which point `codeword[..k]` *is* the message — one `O(k^2)` interpolation bought in exchange for
being readable without decoding.

## Why the syndromes are already there

Interpolating a received word over the domain gives `r(x)` with `r_j = (1/n) * sum_i y_i w^{-ij}`.
A codeword's `r_j` vanishes for `j >= k` by definition, so the top `n - k` coefficients of `r`
*are* the syndromes, and the decoder needs no transform the encoder did not already need. Writing
out the `j`th of them for an error `e` supported on a set `E`:

```text
S_j = r_{k+j} = sum_{i in E} Y_i X_i^j,   X_i = w^{-i},   Y_i = e_i w^{-ik} / n
```

which is the classical syndrome form, so the classical key equation
`Λ(x)S(x) ≡ Ω(x) mod x^{2t}` applies unchanged. It is solved here by the extended Euclidean
sequence on `(x^{2t}, S(x))`, halted at the first remainder of degree below `t` — which is
`gcd.rs`'s algorithm stopped early, rather than a second recurrence in Berlekamp-Massey's shape.
Error positions then come from evaluating the locator on the domain rather than from `roots`: the
roots of `Λ` are exactly domain points, so a scan is both cheaper than general root finding and
unable to return a root that is not a position. Magnitudes come from Forney's formula.

## A correction is a candidate until it is verified

Past `t` errors the nearest codeword need not be the transmitted one, so there is nothing a decoder
could return that would be *right*. The Euclidean step does not know that — it still produces some
locator of degree at most `t` — so `decode` re-interpolates its candidate and checks it is a
codeword before answering, and returns `CodeError::Uncorrectable` when it is not. Together with the
degree bound that caps the locator, and hence the number of symbols touched, at `t`, that is the
whole correctness argument: a word verified to be a codeword and at distance at most `t` from the
received word is the only such codeword, because two of them would be within `2t < d` of each
other.

The practical consequence is that a code of **odd** redundancy detects one more error than it can
locate. All `n - k` syndromes are checked, while only `2t = n - k - 1` of them feed the key
equation, so the spare one is left over to veto a correction that explains the others. Erasure
recovery spends its surplus the same way: `k` surviving symbols determine the codeword polynomial,
and every survivor beyond those `k` checks the answer, so an error at an *unerased* position is
reported rather than quietly interpolated into a different codeword.

## Cost, and the one block length to avoid

Encoding and syndrome extraction are one transform each, so they cost whatever `evaluate` costs at
the chosen block length: `O(n log n)` for a power of two or a product of small coprime factors, but
`O(n^2)` for a block length with a large prime factor, which `fft::prime_factor` handles by the
definition. `bluestein_transform` removes that case and is not dispatched to automatically, so a
prime block length is a choice to make deliberately rather than one to stumble into.

Not implemented for `ReedSolomon`: combined errors-and-erasures decoding and list decoding past
`t`. Characteristic two is also out for now — `interpolate` scales by `F::new(n)`,
and `FiniteField::new` is unimplemented for `BinaryFieldElement`, so the inverse transform has no
`1/n` to use over `GF(2^m)`. A Reed–Solomon code over `GF(2^m)` is not served by `BchCode` either,
whose symbols are in a prime field.

## Linear codes

`codes::LinearCode` is a `k`-dimensional subspace of `F^n` over any `FiniteField`, built from a
generator matrix (`from_generator`, the span of the rows) or a parity-check matrix
(`from_parity_check`, the kernel). It holds both, with `G Hᵀ = 0`: each is
[`Matrix::right_kernel`](linear-algebra.md) of the other. Rows that are independent are kept as
given, so `encode` and `syndrome` use the caller's basis; dependent rows are replaced by the
reduced echelon basis of their span.

```rust
use zeebra::{
    codes::{LinearCode, LinearCodeError},
    fields::{Zp18446744069414584321, Zp2},
    linalg::Matrix,
    FiniteField,
};

let bits = |bits: &[u64]| bits.iter().map(|&b| Zp2::new(b)).collect::<Vec<_>>();
let generator = Matrix::new(3, 6, &bits(&[
    1, 0, 0, 1, 1, 0,
    0, 1, 0, 0, 1, 1,
    0, 0, 1, 1, 0, 1,
]));
let code = LinearCode::from_generator(&generator);
assert_eq!((code.length(), code.dimension()), (6, 3));
assert_eq!(code.generator() * &code.parity_check().transpose(), Matrix::zero(3, 3));

// The systematic generator is the reduced row echelon form: the identity on the information set.
assert_eq!(code.information_set(), [0, 1, 2]);
let message = bits(&[1, 0, 1]);
assert_eq!(code.encode_systematic(&message).unwrap()[..3], message[..]);

// Encoding is message * G, and the syndrome H * word is zero exactly on the code.
let codeword = code.encode(&message).unwrap();
assert_eq!(codeword, bits(&[1, 0, 1, 0, 1, 1]));
assert!(code.is_codeword(&codeword).unwrap());
assert_eq!(code.unencode(&codeword).unwrap(), message);
assert_eq!(code.dual().dimension(), 3);

// The exponential questions take a budget.
assert_eq!(code.minimum_distance(1_000), Ok(3));
assert_eq!(code.weight_distribution(1_000), Ok(vec![1, 0, 0, 4, 3, 0, 0]));

// Syndrome decoding: one coset leader for each of the 2^3 syndromes.
let table = code.syndrome_table(1_000).unwrap();
let mut received = codeword.clone();
received[4] += Zp2::new(1);
let decoded = table.decode(&received).unwrap();
assert_eq!((decoded.codeword, decoded.error_positions), (codeword, vec![4]));
assert_eq!(decoded.message, message);
// Two errors can be as near to another codeword. That is reported, not guessed.
received[2] += Zp2::new(1);
assert_eq!(table.decode(&received), Err(LinearCodeError::Uncorrectable));
assert_eq!(table.decode_to_nearest(&received).unwrap().error_positions.len(), 2);

// Over a 64-bit field the search stops at the budget, with the bounds it has proven.
type F = Zp18446744069414584321;
let wide = LinearCode::from_generator(&Matrix::new(4, 6, &[
    1, 0, 0, 0, 1, 1,
    0, 1, 0, 0, 1, 2,
    0, 0, 1, 0, 1, 3,
    0, 0, 0, 1, 1, 4,
].map(F::new)));
assert_eq!(
    wide.minimum_distance(1_000_000),
    Err(LinearCodeError::BudgetExceeded { lower_bound: 2, upper_bound: 3 })
);
```

Three operations are exponential in a parameter of the code. Each takes a budget and checks it
before it allocates or enumerates anything:

| Operation | Cost | Past the budget |
|---|---|---|
| `weight_distribution(max_codewords)` | `q^k` codewords | `TooLarge`, before the walk starts |
| `syndrome_table(budget)` | `q^(n-k)` entries, `q^(n-k) (1 + n (q - 1))` syndrome updates | `TooLarge`, before the table is allocated |
| `minimum_distance(max_codewords)` | grows with the distance and the number of information sets | `BudgetExceeded { lower_bound, upper_bound }` |

`minimum_distance` is Brouwer–Zimmermann's search. The generator is reduced over several disjoint
information sets, and the messages of weight 1, 2, ... are encoded with each one. Once every
message of weight at most `w` has been seen for a generator whose set has `k - c` columns, a
codeword not yet seen has at least `w + 1 - c` nonzero symbols on that set, and the sets are
disjoint, so those bounds add. The search ends when the sum reaches the weight of the lightest
codeword found. The cost of a weight is known before it is enumerated, so a weight the budget does
not cover is not started, and `BudgetExceeded` carries what the completed weights proved: every
nonzero codeword has weight at least `lower_bound`, and a codeword of weight `upper_bound` exists.

`SyndromeTable::decode` returns the nearest codeword when there is exactly one, which covers every
error of weight up to `(d - 1) / 2` and any heavier error that is the only lightest word of its
coset. Where two codewords are equally near it returns `Uncorrectable`, as `ReedSolomon::decode`
does past its radius; `decode_to_nearest` returns the table's choice. `covering_radius` and
`coset_weight_distribution` are read off the table.

The family constructors build the Hamming code `LinearCode::hamming(r)` of length
`(q^r - 1) / (q - 1)` over any field that enumerates its elements, its dual
`LinearCode::simplex(r)`, the repetition code `LinearCode::repetition(n)`, and the cyclic code
`LinearCode::cyclic(n, &g)` of a divisor `g` of `x^n - 1`. They refuse a length past
`codes::MAX_FAMILY_LENGTH` (1024), because a code is held as dense matrices; a longer code can be
built from a matrix the caller allocates.

```rust
use zeebra::{codes::LinearCode, fields::Zp2, FiniteField, UnivariatePolynomial};

let hamming = LinearCode::<Zp2>::hamming(3).unwrap();
assert_eq!((hamming.length(), hamming.dimension()), (7, 4));
assert_eq!(hamming.minimum_distance(1_000), Ok(3));
assert_eq!(LinearCode::<Zp2>::simplex(3).unwrap().minimum_distance(1_000), Ok(4));

// The binary Golay code: x^11 + x^10 + x^6 + x^5 + x^4 + x^2 + 1 divides x^23 - 1.
let g = [1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1].map(Zp2::new);
let golay = LinearCode::cyclic(23, &UnivariatePolynomial::new(&g)).unwrap();
assert_eq!((golay.length(), golay.dimension()), (23, 12));
assert_eq!(golay.minimum_distance(10_000), Ok(7));
// It is perfect: the 2^11 cosets are led by the words of weight at most three.
let table = golay.syndrome_table(1_000_000).unwrap();
assert_eq!(table.coset_weight_distribution(), vec![1, 23, 253, 1771]);
```

## BCH codes

A BCH code of length `n` over `GF(p)` with designed distance `δ` and offset `b` is the cyclic code
of the polynomials that vanish at `β^b, ..., β^(b+δ-2)`, for `β` a primitive `n`-th root of unity
in an extension `GF(p^m)`. Its generator polynomial is the product of the distinct
[minimal polynomials](finite-fields.md) of those roots, and its minimum distance is at least `δ`.

The crate has no field extension chosen at run time, so the two fields are two type parameters
and the caller names both: `codes::BchCode<F, E>` has its symbols in the prime field `F` and its
roots in `E`, any field of the same characteristic that holds a primitive `n`-th root of unity.
The caller supplies that root too, because it fixes the code: another root of the same order gives
an equivalent code that is in general a different set of words.

| Code | Types | Lengths |
|---|---|---|
| Binary | `BchCode<Zp2, Gf16>`, `<Zp2, Gf32>`, `<Zp2, Gf256>`, `<Zp2, BinaryTower16>` | the divisors of 15, 31, 255, 65535, up to 1024 |
| Over `GF(p)`, roots in an extension | `BchCode<Zp13, Gf13Pow4>`, or an `ExtensionFieldElement` or `BinomialExtension` the caller defines | the divisors of `p^m - 1`, up to 1024 |
| Roots in the symbol field (Reed–Solomon) | `BchCode<F, F>` for a prime field `F` | the divisors of `p - 1`, up to 1024 |

Everything else is a typed `BchError`: a symbol field that is not a prime field (so no BCH code
over `GF(4)` or `GF(16)`), two fields of different characteristics, a root whose order is not the
length, and a length past `MAX_FAMILY_LENGTH`. A length whose extension degree has no field type,
such as 63 or 127 over `GF(2)`, cannot be named until a field can be chosen at run time (#2358).

```rust
use zeebra::{
    codes::{BchCode, LinearCodeError},
    fields::{Gf16, Zp2},
    FiniteField, UnivariatePolynomial,
};

// GF(16) is GF(2)[x] / (x^4 + x + 1), and the class of x generates its multiplicative group.
let root = Gf16::new(2);
let code = BchCode::<Zp2, Gf16>::narrow_sense(15, root, 5).unwrap();
assert_eq!((code.length(), code.dimension(), code.max_errors()), (15, 7, 2));

// The generator polynomial x^8 + x^7 + x^6 + x^4 + 1, the product of the minimal polynomials
// of the root and of its cube.
let g = [1, 0, 0, 0, 1, 0, 1, 1, 1].map(Zp2::new);
assert_eq!(code.generator_polynomial(), &UnivariatePolynomial::new(&g));
// The BCH bound is met here; the distance search runs on the code as a linear code.
assert_eq!(code.linear_code().minimum_distance(10_000), Ok(5));

let message = [1, 0, 1, 1, 0, 0, 1].map(Zp2::new);
let codeword = code.encode(&message).unwrap();
let mut received = codeword.clone();
received[3] += Zp2::new(1);
received[11] += Zp2::new(1);
let decoded = code.decode(&received).unwrap();
assert_eq!(decoded.message, message);
assert_eq!(decoded.error_positions, vec![3, 11]);

// A third error is past the designed radius. This word is three symbols from the codeword sent
// and no nearer to any other, so there is nothing to decode it to. (A third error at position 0
// would land two symbols from another codeword, and no decoder could tell that from two errors.)
received[8] += Zp2::new(1);
assert_eq!(code.decode(&received), Err(LinearCodeError::Uncorrectable));

// A general code: offset 0 prescribes the roots 1, root, root^2, the even-weight words of the
// Hamming code.
let even = BchCode::<Zp2, Gf16>::new(15, root, 0, 4).unwrap();
assert_eq!((even.dimension(), even.linear_code().minimum_distance(10_000)), (10, Ok(4)));
```

`encode` multiplies the message polynomial by the generator polynomial, coefficients low order
first, so the code is not systematic; `linear_code().encode_systematic` is. `decode` corrects up
to `t = (δ - 1) / 2` errors. The syndromes `S_j = r(β^(b+j))` of a word with errors `e_i` at
positions `i` are `sum_i e_i X_i^b X_i^j` with `X_i = β^i`, a linear recurrence of order the
number of errors, and `berlekamp_massey` returns its minimal polynomial, whose roots are the
`X_i`. The positions come from evaluating it at every `β^i`, the error values from the
Vandermonde system the first syndromes give, and the corrected word is divided by the generator
polynomial before it is returned: a word within `t` of a codeword decodes to it, and no other
word decodes at all. A code whose true distance is above the designed one is still decoded only
to the designed radius.
