# Linear algebra

Dense and sparse matrices over a finite field, and the echelon backends F4 selects between.

`linalg::Matrix<T>` is a dense matrix over any `T: Ring`, stored row-major, with the `matrix!`
macro for small literals and `zero`, `identity`, `from_diag` and `new` for the rest. Rows are
reachable by `row`, `row_mut`, `rows` and `rows_mut`; columns by `column` and `columns`, which walk
the buffer at a stride of `num_columns` rather than materializing a `transpose()`. Over a
`FiniteField` there are also `rank`, `inverse` and `determinant`.

```rust
use zeebra::{fields::Zp541, linalg::Matrix, matrix, FiniteField};

type F = Zp541;

let a = matrix![
    F::new(1), F::new(2);
    F::new(3), F::new(4)
];
assert_eq!(
    a.column(1).copied().collect::<Vec<F>>(),
    vec![F::new(2), F::new(4)]
);
assert_eq!(a.columns().count(), 2);

// [A | I], the augmented matrix an inversion reduces.
let augmented = a.hconcat(&Matrix::identity(2)).unwrap();
assert_eq!(augmented.shape(), (2, 4));

// The other dimension has to agree, and the error reports both shapes when it does not.
assert!(a.vconcat(&Matrix::identity(3)).is_err());

// The transfer matrix of the Fibonacci recurrence: its nth power holds F(n+1) and F(n).
let fibonacci = matrix![
    F::new(1), F::new(1);
    F::new(1), F::new(0)
];
assert_eq!(fibonacci.pow(10).unwrap()[[0, 1]], F::new(55));
```

`pow` is repeated squaring, so a large exponent costs log-many multiplications; it returns
`Err(NotSquare)` for a non-square matrix, including at exponent zero, where there is no size the
identity could take. `hconcat` and `vconcat` return `Err(IncompatibleShapes)` carrying both shapes.

The product is a **2-by-8 register tile over `i` and `j`**, not the textbook `ijk` and not the `ikj`
with `k` unrolled four deep that preceded it. Row-major storage makes `ijk`'s innermost loop stride
the right operand by `num_columns`, a cache line per multiplication; `ikj`'s is an axpy over
contiguous spans, but it reads and writes a whole row of the product per group of `k`, and that
traffic is what the tile removes — a tile's entries stay put until `k` is exhausted, and two rows of
the left operand share every span of the right operand that gets loaded.
`benches/linear_algebra.rs` measures this two ways: square sizes, and a family of `m x k` times
`k x n` shapes holding the multiplication count at 2^26 so the only thing that varies is the right
operand's footprint.

Over a 31-bit prime, pinned to one core, three interleaved reps under `tools/benchlock.sh`, the tile
is faster than `ikj` at **every** arm — 1.07-1.11x at square n=32 through n=256, 1.06-1.11x while
the right operand is in cache, 1.01-1.03x once it is past L3 — and it closes the one regression
`ikj` carried, where `ijk` had been 8% faster at square n=128. **The shape is tuned, not derived,
and the tuning is most of the result:** 2x16 and 2x32 give back 26% and 16% on the 128 MiB arm, and
a `j` tile with no `i` tile wins nowhere, widths 4 and 8 being slower at every square size and 16
reaching parity in cache only to lose 7-11% out of it. Eight elements is exactly one 64-byte cache
line at 8 bytes apiece, which is the obvious reading of why the wider tiles fall off and not one
these measurements establish.

**The `i` dimension is exhausted at 2.** Hand-written 4x8 and 4x4 tiles were measured against the
shipped kernel and both lose: 4x8 by 0.977-1.012x in cache and **0.497x on the 128 MiB arm**, where
32 live accumulators against 16 general-purpose registers spill and the halved right-operand traffic
does not pay for it, and 4x4 by 0.969-1.015x — parity at best, 2.4% behind at square n=128. 4x4
holds the row count and the operand walk fixed while halving the accumulators, so it is the control
that pins the collapse on register pressure rather than on the extra rows.
[`docs/research/matmul-register-tiling.md`](../research/matmul-register-tiling.md) collects every
tile shape ever swept for this operator in one table, with the load each figure was taken under; it
also records why a figure taken from a generically-indexed template measures the template and not
the shape.

The kernel is **ALU-bound at every footprint** — the §8.2 signature in
[`docs/MILESTONE-SIMD-PARALLELISM.md`](../MILESTONE-SIMD-PARALLELISM.md), reached from the other
side — though less perfectly than `ikj` was: 117-127 ms across a working set spanning three orders
of magnitude, a 6-8% spread where `ikj` held 1-2% and `ijk` spread 42-56% (150 ms → 178 ms →
229 ms). Nothing is traded for that; the tile's in-cache gain is simply larger than its
out-of-cache one. `Matrix::pow` remains the only caller in the crate, which is why this is a
low-priority operator however it is written.

Two gaps are deliberate. There is no mutable column iterator — handing out disjoint `&mut` down a
strided column of a row-major buffer is where the borrow checker stops being free, and nothing in
the crate needs it yet. And `Matrix<T>` does not implement `Ring`, so a matrix cannot yet be a
polynomial coefficient: `Ring` has no fallible operations, and only *square* matrices form one, so
that wants a `SquareMatrix<T>` type carrying the invariant rather than a runtime check inside
`mul`. [#132](https://github.com/mfaulk/zeebra/issues/132) has the discussion.

## Kernels, images and linear systems

Over a `FiniteField`, `Matrix` returns subspaces and solves rectangular systems
(`src/linalg/matrix/solve.rs`). A subspace comes back as a `Matrix` whose rows are a basis in
reduced row echelon form. That form is unique for a subspace, so two bases of the same subspace
compare equal with `==`, and they equal what Sage's `right_kernel_matrix`, `left_kernel_matrix`,
`row_space` and `column_space` return.

| Method | Returns | Shape |
|---|---|---|
| `rank_profile()` | the pivot columns, ascending (Sage's `pivots()`) | `rank` entries |
| `row_space()` | a basis of the span of the rows | `rank x num_columns` |
| `column_space()` | a basis of the span of the columns, as rows | `rank x num_rows` |
| `right_kernel()` | a basis of the `x` with `A x = 0` | `(num_columns - rank) x num_columns` |
| `left_kernel()` | a basis of the `y` with `y A = 0` | `(num_rows - rank) x num_rows` |
| `solve(&b)` | `Result<LinearSolution<F, B>, Error>` | see below |

`solve` takes `b` as a `Vector` or as a `Matrix` with one right-hand side per column, and answers
in the same type. The result is `Unique(x)` when the columns of `A` are independent,
`Affine { particular, kernel }` when there are free variables, and `Inconsistent` exactly when
`rank([A|b]) > rank(A)`. In the affine case `particular` is zero at the non-pivot columns and
`kernel` is `right_kernel()`: every solution is `particular` plus a combination of the kernel's
rows. A matrix of right-hand sides is inconsistent as soon as one column is. A `b` with the wrong
number of rows is `Err(IncompatibleShapes)`; a vector's orientation is ignored.

```rust
use zeebra::{
    fields::Zp541,
    linalg::{LinearSolution, Matrix, Vector},
    matrix, FiniteField,
};

type F = Zp541;
let f = F::new;

// Row 3 is the sum of rows 1 and 2, and column 2 is twice column 1.
let a: Matrix<F> = matrix![
    f(1), f(2), f(0), f(3);
    f(0), f(0), f(1), f(4);
    f(1), f(2), f(1), f(7)
];
assert_eq!(a.rank_profile(), vec![0, 2]);
assert_eq!(a.row_space(), matrix![f(1), f(2), f(0), f(3); f(0), f(0), f(1), f(4)]);
assert_eq!(a.left_kernel(), matrix![f(1), f(1), f(540)]);

let kernel = a.right_kernel();
assert_eq!(kernel.shape(), (2, 4)); // rank + nullity == columns
assert_eq!(&a * &kernel.transpose(), Matrix::zero(3, 2));

let b = Vector::new(&[f(3), f(4), f(7)]);
match a.solve(&b).unwrap() {
    LinearSolution::Affine { particular, kernel: directions } => {
        assert_eq!(particular, Vector::new(&[f(3), f(0), f(4), f(0)]));
        assert_eq!(&a * &particular, b);
        assert_eq!(directions, kernel);
    }
    other => panic!("expected an affine family, got {other:?}"),
}

// 3 + 4 != 8, so this right-hand side is outside the column space.
let outside = Vector::new(&[f(3), f(4), f(8)]);
assert_eq!(a.solve(&outside), Ok(LinearSolution::Inconsistent));
```

Each call runs `gauss_jordan_elimination` on a dense copy, cubic in the dimension, and nothing is
cached between calls: a caller that wants the kernel and a solution takes both from one `solve`.
These are the textbook operations on a dense `Matrix`. They are not the sparse elimination kernels
the Gröbner engines run on, and they are not tuned.

## Characteristic and minimal polynomial, eigenvalues

A square `Matrix` over a `FiniteField` has its similarity invariants
(`src/linalg/matrix/invariants.rs`). Each call returns `Err(NotSquare)` for a matrix that is not
square, and every answer is exact.

| Method | Returns |
|---|---|
| `characteristic_polynomial()` | `det(x I - A)`, monic of degree `n` (Sage's `charpoly()`) |
| `minimal_polynomial()` | the monic `mu` of least degree with `mu(A) = 0` (Sage's `minpoly()`) |
| `eigenvalues(&mut rng)` | the distinct eigenvalues that lie in the field, in no fixed order |
| `is_diagonalizable_over_base(&mut rng)` | whether `P^-1 A P` is diagonal for some `P` over the field |

The characteristic polynomial reduces the matrix to upper Hessenberg form by a similarity and
reads the polynomial off that form. It is cubic in `n`, and its only divisions are one inversion
per pivot, so it holds in every characteristic.

The minimal polynomial draws no random vector. For a start vector `v` it finds the monic `mu_v`
of least degree with `mu_v(A) v = 0`: Berlekamp–Massey on one coordinate of `v, A v, A^2 v, ...`
gives a divisor `g` of `mu_v`, and while `g(A) v` is not zero the step repeats on that vector and
multiplies its result into `g`. The answer is the least common multiple of `mu_v` over standard
basis vectors, taken until their Krylov spaces span the whole space. That span is what makes the
multiple annihilate every vector, so the result is the minimal polynomial itself and not a
divisor of it, over GF(2) as over a large field. A start vector costs `O(n^3)` operations. One is
enough when the first basis vector is cyclic; at most `n` are used.

The last two calls need a field of known order (`KnownOrder`) and go through `roots`, which takes
the random number generator. Root finding is Las Vegas: the generator affects the running time and
the order of the eigenvalues, never the set. An eigenvalue that lies only in an extension field is
not reported, and a matrix is diagonalizable over the base field exactly when its minimal
polynomial has as many roots there as its degree.

```rust
use rand::{rngs::StdRng, SeedableRng};
use zeebra::{fields::Zp541, linalg::Matrix, matrix, FiniteField, UnivariatePolynomial};

type F = Zp541;
let f = F::new;
let polynomial = |coefficients: &[u64]| {
    UnivariatePolynomial::new(&coefficients.iter().map(|c| f(*c)).collect::<Vec<F>>())
};
let mut rng = StdRng::seed_from_u64(0);

// Two Jordan blocks on the eigenvalue 3, of sizes 2 and 1.
let a: Matrix<F> = matrix![
    f(3), f(1), f(0);
    f(0), f(3), f(0);
    f(0), f(0), f(3)
];
// (x - 3)^3 = x^3 - 9x^2 + 27x - 27, and (x - 3)^2 = x^2 - 6x + 9.
assert_eq!(a.characteristic_polynomial(), Ok(polynomial(&[514, 27, 532, 1])));
assert_eq!(a.minimal_polynomial(), Ok(polynomial(&[9, 535, 1])));
assert_eq!(a.eigenvalues(&mut rng), Ok(vec![f(3)]));
assert_eq!(a.is_diagonalizable_over_base(&mut rng), Ok(false));

// x^2 - 5x - 2 has discriminant 33, not a square modulo 541: no eigenvalue in the field.
let b: Matrix<F> = matrix![f(1), f(2); f(3), f(4)];
assert_eq!(b.minimal_polynomial(), Ok(polynomial(&[539, 536, 1])));
assert_eq!(b.eigenvalues(&mut rng), Ok(vec![]));
assert_eq!(b.is_diagonalizable_over_base(&mut rng), Ok(false));

// A diagonal matrix with a repeated entry: the minimal polynomial drops the repeat.
let c = Matrix::from_diag(&[f(2), f(2), f(5)]);
assert_eq!(c.minimal_polynomial(), Ok(polynomial(&[10, 534, 1]))); // (x - 2)(x - 5)
assert_eq!(c.is_diagonalizable_over_base(&mut rng), Ok(true));
```

The multiplication operators of a quotient algebra have their own budgeted calls,
`QuotientAlgebra::variable_minimal_polynomial` and `variable_characteristic_polynomial`
([Gröbner bases](grobner-bases.md)), which agree with these on the operator written out as a
dense matrix.

## Frobenius (rational canonical) form, invariant factors, similarity

The same matrices have their Frobenius form (`src/linalg/matrix/frobenius.rs`), with
`Err(NotSquare)` for a matrix that is not square.

| Method | Returns |
|---|---|
| `frobenius_form()` | a `FrobeniusForm`: `form()`, `transform()` and `invariant_factors()` (Sage's `rational_form()`) |
| `invariant_factors()` | the monic `f_1 \| f_2 \| ... \| f_k`, each of degree at least one and dividing the next |
| `is_similar(&other)` | whether `other = P^-1 A P` for some invertible `P` over the field |

The form is the direct sum of the companion matrices of the invariant factors, smallest first.
The companion matrix of `x^d + c_{d-1} x^{d-1} + ... + c_0` has ones on its subdiagonal and
`-c_0, ..., -c_{d-1}` down its last column. That is the ordering and the block shape of Sage's
`A.rational_form()` (its `format='right'`), so the two matrices are equal entry for entry. The
last invariant factor is the minimal polynomial and the product of all of them is the
characteristic polynomial. The transform `P` satisfies `P^-1 A P = form`; the form is unique and
`P` is not, and the call returns the same `P` every time.

Two matrices are similar exactly when their invariant factors agree, which needs no eigenvalue
and so gives the same answer over the field as over any extension of it.

The construction is the one in the proof of the cyclic decomposition theorem, and it is exact and
deterministic. With `W` the sum of the cyclic subspaces found so far, a round takes the conductor
of each standard basis vector into `W` (the monic `f` of least degree with `f(A) v` in `W`),
merges the vectors into one whose conductor is the least common multiple of theirs, and stops
taking vectors once their Krylov spaces and `W` fill the space. It then subtracts from that
vector the element of `W` that makes `f(A)` annihilate it outright, so that its cyclic subspace
is a complement and not only a supplement. No random vector is drawn and nothing is factored. A
matrix whose first basis vector is cyclic, the generic case over a large field, costs `O(n^3)`
operations; the cost grows with the number of invariant factors and the start vectors each one
needs, to `O(n^5)` at worst. It is a textbook dense routine and is not tuned.

```rust
use zeebra::{fields::Zp541, linalg::Matrix, matrix, FiniteField, UnivariatePolynomial};

type F = Zp541;
let f = F::new;
let polynomial = |coefficients: &[u64]| {
    UnivariatePolynomial::new(&coefficients.iter().map(|c| f(*c)).collect::<Vec<F>>())
};

// diag(2, 2, 3): the invariant factors are x - 2 and (x - 2)(x - 3) = x^2 - 5x + 6.
let a = Matrix::from_diag(&[f(2), f(2), f(3)]);
let frobenius = a.frobenius_form().unwrap();
assert_eq!(frobenius.invariant_factors(), [polynomial(&[539, 1]), polynomial(&[6, 536, 1])]);
let form: Matrix<F> = matrix![
    f(2), f(0), f(0);
    f(0), f(0), f(535);
    f(0), f(1), f(5)
];
assert_eq!(frobenius.form(), &form);
let p = frobenius.transform();
assert_eq!(&(&p.inverse().unwrap() * &a) * p, form);

// Same characteristic polynomial x^2, different invariant factors: not similar.
let zero = Matrix::<F>::zero(2, 2);
let nilpotent: Matrix<F> = matrix![f(0), f(1); f(0), f(0)];
assert_eq!(zero.invariant_factors(), Ok(vec![polynomial(&[0, 1]); 2]));
assert_eq!(nilpotent.invariant_factors(), Ok(vec![polynomial(&[0, 0, 1])]));
assert_eq!(zero.is_similar(&nilpotent), Ok(false));
// A matrix is similar to its transpose.
assert_eq!(nilpotent.is_similar(&nilpotent.transpose()), Ok(true));
```

## Bit-packed GF(2)

`linalg::gf2::BitMatrix` stores a `GF(2)` matrix at one bit per coefficient, rows packed into `u64`
words, and converts to and from `SparseMatrix<Zp2>`. `reduced_row_echelon_packed` is plain
Gauss-Jordan by row `xor`; `reduced_row_echelon_four_russians(matrix, k)` clears `k` pivots per
`xor` from Gray-code tables (`1 <= k <= MAX_TABLE_BITS`). Both return the RREF with the nonzero rows
first in pivot order, equal to the generic kernel's.
`reduced_row_echelon_four_russians_selected(matrix, k, selected)` back-substitutes only the pivot
rows whose leading column `selected` names, and `reduce_against_pivots(target, pivots, k)` clears a
unit upper triangular block of sparse pivot rows out of a packed matrix without writing the pivots;
`BitMatrix::pack_binary` packs rows over any characteristic-two field whose coefficients are all one.
Those three are what F4 uses for `Gf2Elimination` (#777, see the F4 guide);
[`docs/research/characteristic-two-linear-algebra.md`](../research/characteristic-two-linear-algebra.md)
has the measurements.

```rust
use zeebra::{
    fields::Zp2,
    linalg::{gf2::{reduced_row_echelon_four_russians, BitMatrix}, sparse::{SparseMatrix, SparseRow}},
    One,
};

let rows = vec![
    SparseRow::new(&[(0, Zp2::one()), (1, Zp2::one())]),
    SparseRow::new(&[(1, Zp2::one()), (2, Zp2::one())]),
    SparseRow::new(&[(0, Zp2::one()), (2, Zp2::one())]), // the sum of the first two
];
let mut packed = BitMatrix::from_sparse(&SparseMatrix::new(3, rows));
let statistics = reduced_row_echelon_four_russians(&mut packed, 8);
assert_eq!(statistics.rank, 2);
assert!(packed.get(0, 0) && packed.get(0, 2) && !packed.get(0, 1));
```
