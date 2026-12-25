//! Subspaces of a matrix and the solutions of a linear system: rank profile, kernels, row and
//! column space, and `A x = b`.
//!
//! Everything here reads one reduced row echelon form from [`gauss_jordan_elimination`]. A basis
//! is returned as the rows of a [`Matrix`] in reduced row echelon form, which is unique for a
//! given subspace, so two bases of the same subspace compare equal.

use crate::{
    linalg::{
        gauss_jordan_elimination,
        matrix::{Error, Matrix},
        Vector,
    },
    FiniteField, Ring,
};

mod sealed {
    pub trait Sealed {}
}

/// A right-hand side [`Matrix::solve`] accepts: a [`Vector`], or a [`Matrix`] whose columns are
/// solved for together.
///
/// The trait is sealed. Its methods carry a right-hand side to and from the matrix of its columns
/// and are not meant to be called directly.
pub trait RightHandSide<F: FiniteField>: sealed::Sealed + Sized {
    /// The right-hand sides as the columns of a matrix.
    #[doc(hidden)]
    fn to_columns(&self) -> Matrix<F>;

    /// The solutions, one per column, in the shape of the right-hand side they answer.
    #[doc(hidden)]
    fn from_columns(columns: Matrix<F>) -> Self;
}

impl<T: Ring> sealed::Sealed for Vector<T> {}
impl<T: Ring> sealed::Sealed for Matrix<T> {}

impl<F: FiniteField> RightHandSide<F> for Vector<F> {
    fn to_columns(&self) -> Matrix<F> {
        Matrix::new(self.len(), 1, self.elements())
    }

    fn from_columns(columns: Matrix<F>) -> Self {
        Vector::new(columns.elements())
    }
}

impl<F: FiniteField> RightHandSide<F> for Matrix<F> {
    fn to_columns(&self) -> Matrix<F> {
        self.clone()
    }

    fn from_columns(columns: Matrix<F>) -> Self {
        columns
    }
}

/// The solutions of `A x = b`, as [`Matrix::solve`] returns them.
///
/// `X` is the type of the right-hand side: a [`Vector`] for one system, a [`Matrix`] for one
/// system per column.
#[derive(Debug, Clone, Eq, PartialEq)]
pub enum LinearSolution<F: FiniteField, X> {
    /// Exactly one solution: the columns of `A` are independent.
    Unique(X),

    /// More than one solution. Every solution is `particular` plus a combination of the rows of
    /// `kernel`, and every such sum is a solution.
    Affine {
        /// The solution whose entries at the non-pivot columns of `A` are zero.
        particular: X,
        /// [`Matrix::right_kernel`] of `A`: a basis, as rows in reduced row echelon form.
        kernel: Matrix<F>,
    },

    /// No solution. For a matrix of right-hand sides, at least one column has none.
    Inconsistent,
}

impl<F: FiniteField, X> LinearSolution<F, X> {
    /// One solution, if there is any: the unique one, or the particular one of an affine family.
    pub fn particular(&self) -> Option<&X> {
        match self {
            LinearSolution::Unique(x) => Some(x),
            LinearSolution::Affine { particular, .. } => Some(particular),
            LinearSolution::Inconsistent => None,
        }
    }
}

/// The reduced row echelon form of `matrix` and its pivot columns, ascending. Row `i` of the form
/// holds the pivot in column `pivots[i]`; the rows past `pivots.len()` are zero.
fn echelon<F: FiniteField>(matrix: &Matrix<F>) -> (Matrix<F>, Vec<usize>) {
    let reduced = gauss_jordan_elimination(matrix);
    let pivots = (0..reduced.num_rows())
        .map_while(|i| reduced.row(i).position(|x| !x.is_zero()))
        .collect();
    (reduced, pivots)
}

/// The nonzero rows of a reduced row echelon form with `rank` pivots.
fn pivot_rows<F: FiniteField>(reduced: &Matrix<F>, rank: usize) -> Matrix<F> {
    let rows: Vec<usize> = (0..rank).collect();
    let columns: Vec<usize> = (0..reduced.num_columns()).collect();
    reduced.submatrix(&rows, &columns)
}

/// The reduced echelon basis of the right kernel of the first `num_columns` columns of `reduced`,
/// a reduced row echelon form whose pivots all lie in those columns.
fn kernel_of_echelon<F: FiniteField>(
    reduced: &Matrix<F>,
    pivots: &[usize],
    num_columns: usize,
) -> Matrix<F> {
    let mut is_pivot = vec![false; num_columns];
    for &p in pivots {
        is_pivot[p] = true;
    }

    // One kernel vector per free column f: one at f, and at each pivot column the value that
    // cancels column f in that pivot's row. Each has its last nonzero entry at f, so they are
    // independent but echelonized from the wrong end, and one more reduction puts them in the
    // canonical form.
    let free = (0..num_columns).filter(|&j| !is_pivot[j]);
    let mut basis = Matrix::zero(num_columns - pivots.len(), num_columns);
    for (k, f) in free.enumerate() {
        basis[[k, f]] = F::ONE;
        for (i, &p) in pivots.iter().enumerate() {
            basis[[k, p]] = F::ZERO - reduced[[i, f]];
        }
    }
    gauss_jordan_elimination(&basis)
}

impl<F: FiniteField> Matrix<F> {
    /// The column rank profile: the pivot columns of the reduced row echelon form, ascending.
    ///
    /// Column `j` is in the profile exactly when it is not a combination of the columns to its
    /// left, so the profile is the lexicographically smallest set of independent columns that
    /// spans the column space, and its length is the rank.
    pub fn rank_profile(&self) -> Vec<usize> {
        echelon(self).1
    }

    /// A basis of the row space, as the rows of a matrix in reduced row echelon form.
    ///
    /// The result has `rank` rows and as many columns as this matrix.
    pub fn row_space(&self) -> Matrix<F> {
        let (reduced, pivots) = echelon(self);
        pivot_rows(&reduced, pivots.len())
    }

    /// A basis of the column space, as the rows of a matrix in reduced row echelon form.
    ///
    /// The result has `rank` rows and as many columns as this matrix has rows. It is the row
    /// space of the transpose.
    pub fn column_space(&self) -> Matrix<F> {
        self.transpose().row_space()
    }

    /// A basis of the right kernel, the vectors `x` with `A x = 0`, as the rows of a matrix in
    /// reduced row echelon form.
    ///
    /// The result has `num_columns - rank` rows and as many columns as this matrix.
    pub fn right_kernel(&self) -> Matrix<F> {
        let (reduced, pivots) = echelon(self);
        kernel_of_echelon(&reduced, &pivots, self.num_columns())
    }

    /// A basis of the left kernel, the vectors `y` with `y A = 0`, as the rows of a matrix in
    /// reduced row echelon form.
    ///
    /// The result has `num_rows - rank` rows and as many columns as this matrix has rows. It is
    /// the right kernel of the transpose.
    pub fn left_kernel(&self) -> Matrix<F> {
        self.transpose().right_kernel()
    }

    /// Solve `A x = b`, where `b` is a [`Vector`] or a [`Matrix`] of right-hand sides, one per
    /// column.
    ///
    /// A vector's orientation is ignored, and its solution is a column vector. For a matrix `b`
    /// with `c` columns the solution is the `num_columns x c` matrix `X` with `A X = b`, and the
    /// system is inconsistent as soon as one column is.
    ///
    /// # Errors
    /// * `IncompatibleShapes` if `b` does not have as many rows as this matrix.
    pub fn solve<B: RightHandSide<F>>(&self, b: &B) -> Result<LinearSolution<F, B>, Error> {
        let rhs = b.to_columns();
        if rhs.num_rows() != self.num_rows() {
            return Err(Error::IncompatibleShapes {
                left: self.shape(),
                right: rhs.shape(),
            });
        }
        let n = self.num_columns();
        let augmented = self.hconcat(&rhs)?;
        let (reduced, pivots) = echelon(&augmented);

        // A pivot in a right-hand side column is a row reading 0 = 1: that column is outside the
        // column space of A, which is rank([A|b]) > rank(A).
        if pivots.last().is_some_and(|&p| p >= n) {
            return Ok(LinearSolution::Inconsistent);
        }

        // With every pivot inside A, the left block is the reduced form of A, and row i reads
        // x[pivots[i]] + (free terms) = reduced[i, n..]. Setting the free variables to zero
        // leaves the right block as the solution at the pivot positions.
        let mut particular = Matrix::zero(n, rhs.num_columns());
        for (i, &p) in pivots.iter().enumerate() {
            for j in 0..rhs.num_columns() {
                particular[[p, j]] = reduced[[i, n + j]];
            }
        }
        let particular = B::from_columns(particular);

        if pivots.len() == n {
            Ok(LinearSolution::Unique(particular))
        } else {
            Ok(LinearSolution::Affine {
                particular,
                kernel: kernel_of_echelon(&reduced, &pivots, n),
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::LinearSolution;
    use crate::{
        fields::{Bn254Fr, Gf256, Zp18446744069414584321, Zp2, Zp541, Zp7},
        linalg::{is_reduced_row_echelon, Error, Matrix, MatrixParams, Vector},
        FiniteField,
    };
    use proptest::prelude::*;

    const MAX_DIMENSION: usize = 5;

    fn matrix_of<F: FiniteField + Arbitrary + 'static>(
        num_rows: usize,
        num_columns: usize,
    ) -> BoxedStrategy<Matrix<F>> {
        any_with::<Matrix<F>>(MatrixParams::from((num_rows, num_columns))).boxed()
    }

    /// A matrix of rank at most `r`, as the product of an `m x r` and an `r x n` factor, so that
    /// rank-deficient inputs are drawn over a large field too. Dimensions start at zero.
    fn low_rank<F: FiniteField + Arbitrary + 'static>() -> BoxedStrategy<Matrix<F>> {
        (0..=MAX_DIMENSION, 0..=MAX_DIMENSION, 0..=MAX_DIMENSION)
            .prop_flat_map(|(m, n, r)| (matrix_of::<F>(m, r), matrix_of::<F>(r, n)))
            .prop_map(|(left, right)| &left * &right)
            .boxed()
    }

    /// A matrix `A`, a matrix `X` with as many rows as `A` has columns, and a matrix of arbitrary
    /// right-hand sides with as many rows as `A`.
    fn system<F: FiniteField + Arbitrary + 'static>(
    ) -> BoxedStrategy<(Matrix<F>, Matrix<F>, Matrix<F>)> {
        (low_rank::<F>(), 0..=3usize)
            .prop_flat_map(|(a, c)| {
                let (m, n) = a.shape();
                (Just(a), matrix_of::<F>(n, c), matrix_of::<F>(m, c))
            })
            .boxed()
    }

    fn column<F: FiniteField>(m: &Matrix<F>, j: usize) -> Vector<F> {
        Vector::new(&m.column(j).copied().collect::<Vec<F>>())
    }

    /// `basis` is a reduced echelon basis: in reduced row echelon form with no zero row.
    fn assert_echelon_basis<F: FiniteField>(basis: &Matrix<F>, dimension: usize, ambient: usize) {
        assert_eq!(basis.shape(), (dimension, ambient));
        assert!(is_reduced_row_echelon(basis));
        assert_eq!(basis.rank(), dimension);
    }

    fn check_subspaces<F: FiniteField>(a: &Matrix<F>) {
        let (m, n) = a.shape();
        let rank = a.rank();

        // Column j is a pivot exactly when it raises the rank of the columns before it.
        let rows: Vec<usize> = (0..m).collect();
        let expected_profile: Vec<usize> = (0..n)
            .filter(|&j| {
                let before: Vec<usize> = (0..j).collect();
                let through: Vec<usize> = (0..=j).collect();
                a.submatrix(&rows, &through).rank() > a.submatrix(&rows, &before).rank()
            })
            .collect();
        assert_eq!(a.rank_profile(), expected_profile);
        assert_eq!(a.rank_profile().len(), rank);

        // rank + nullity == columns, and A k == 0 for every kernel vector.
        let right = a.right_kernel();
        assert_echelon_basis(&right, n - rank, n);
        assert_eq!(a * &right.transpose(), Matrix::zero(m, n - rank));

        let left = a.left_kernel();
        assert_echelon_basis(&left, m - rank, m);
        assert_eq!(&left * a, Matrix::zero(m - rank, n));

        // A basis of the same span: stacking it under the matrix adds nothing to the rank.
        let row_space = a.row_space();
        assert_echelon_basis(&row_space, rank, n);
        assert_eq!(a.vconcat(&row_space).unwrap().rank(), rank);

        let column_space = a.column_space();
        assert_echelon_basis(&column_space, rank, m);
        assert_eq!(a.transpose().vconcat(&column_space).unwrap().rank(), rank);
    }

    /// The solve result reproduces `b`, and is `Inconsistent` exactly when `rank([A|b]) > rank(A)`.
    fn check_solution<F: FiniteField>(a: &Matrix<F>, b: &Matrix<F>) {
        let n = a.num_columns();
        let rank = a.rank();
        let consistent = a.hconcat(b).unwrap().rank() == rank;
        let solution = a.solve(b).unwrap();
        assert_eq!(solution != LinearSolution::Inconsistent, consistent);
        match &solution {
            LinearSolution::Unique(x) => {
                assert_eq!(rank, n);
                assert_eq!(&(a * x), b);
            }
            LinearSolution::Affine { particular, kernel } => {
                assert!(rank < n);
                assert_eq!(&(a * particular), b);
                assert_eq!(kernel, &a.right_kernel());
                let profile = a.rank_profile();
                for free in (0..n).filter(|j| !profile.contains(j)) {
                    assert!(particular.row(free).all(|x| x.is_zero()));
                }
            }
            LinearSolution::Inconsistent => {}
        }
        assert_eq!(solution.particular().is_some(), consistent);

        // Each column as a vector agrees with the matrix solve of that column alone.
        for j in 0..b.num_columns() {
            let rows: Vec<usize> = (0..b.num_rows()).collect();
            let alone = a.solve(&b.submatrix(&rows, &[j])).unwrap();
            let as_vector = a.solve(&column(b, j)).unwrap();
            match (&alone, &as_vector) {
                (LinearSolution::Unique(x), LinearSolution::Unique(v)) => {
                    assert_eq!(x.elements(), v.elements().as_slice());
                    assert_eq!(a * v, column(b, j));
                }
                (
                    LinearSolution::Affine {
                        particular: x,
                        kernel: k,
                    },
                    LinearSolution::Affine {
                        particular: v,
                        kernel: l,
                    },
                ) => {
                    assert_eq!(x.elements(), v.elements().as_slice());
                    assert_eq!(k, l);
                    assert_eq!(a * v, column(b, j));
                }
                (LinearSolution::Inconsistent, LinearSolution::Inconsistent) => {
                    assert!(!consistent);
                }
                _ => panic!("vector and matrix solves disagree: {alone:?} and {as_vector:?}"),
            }
        }
    }

    macro_rules! field_properties {
        ($name:ident, $field:ty) => {
            mod $name {
                use super::*;

                proptest! {
                    #[test]
                    fn test_subspaces(a in low_rank::<$field>()) {
                        check_subspaces(&a);
                    }

                    #[test]
                    fn test_solve((a, x, arbitrary) in system::<$field>()) {
                        // A right-hand side with a solution by construction, and one without a
                        // promise either way.
                        check_solution(&a, &(&a * &x));
                        check_solution(&a, &arbitrary);
                    }
                }
            }
        };
    }

    field_properties!(gf2, Zp2);
    field_properties!(zp7, Zp7);
    field_properties!(goldilocks, Zp18446744069414584321);
    field_properties!(bn254_fr, Bn254Fr);
    field_properties!(gf256, Gf256);

    /// A rank-2 matrix with a free column in the middle, worked by hand.
    #[test]
    fn test_subspaces_by_hand() {
        type F = Zp541;
        let f = F::new;
        // Row 3 = row 1 + row 2, and column 2 = 2 * column 1.
        let a: Matrix<F> = matrix![
            f(1), f(2), f(0), f(3);
            f(0), f(0), f(1), f(4);
            f(1), f(2), f(1), f(7)
        ];
        assert_eq!(a.rank_profile(), vec![0, 2]);
        assert_eq!(
            a.row_space(),
            matrix![
                f(1), f(2), f(0), f(3);
                f(0), f(0), f(1), f(4)
            ]
        );
        assert_eq!(
            a.column_space(),
            matrix![
                f(1), f(0), f(1);
                f(0), f(1), f(1)
            ]
        );
        // x1 = -2 x2 - 3 x4 and x3 = -4 x4, with x2 and x4 free; then echelonized.
        assert_eq!(
            a.right_kernel(),
            matrix![
                f(1), f(0), f(362), f(180);
                f(0), f(1), f(183), f(360)
            ]
        );
        assert_eq!(a.left_kernel(), matrix![f(1), f(1), f(540)]);
    }

    /// The only nonzero row is the last one, so elimination has to bring it to the top.
    #[test]
    fn test_zero_rows_above_the_only_nonzero_row() {
        type F = Zp541;
        let f = F::new;
        let a: Matrix<F> = matrix![
            f(0), f(0), f(0), f(0), f(0);
            f(0), f(0), f(0), f(0), f(0);
            f(0), f(2), f(4), f(6), f(8)
        ];
        check_subspaces(&a);
        assert_eq!(a.rank_profile(), vec![1]);
        assert_eq!(a.row_space(), matrix![f(0), f(1), f(2), f(3), f(4)]);
        assert_eq!(a.column_space(), matrix![f(0), f(0), f(1)]);
        assert_eq!(
            a.left_kernel(),
            matrix![
                f(1), f(0), f(0);
                f(0), f(1), f(0)
            ]
        );
        check_solution(&a, &matrix![f(0); f(0); f(2)]);
        check_solution(&a, &matrix![f(1); f(0); f(2)]);
    }

    #[test]
    fn test_solve_by_hand() {
        type F = Zp541;
        let f = F::new;

        let invertible: Matrix<F> = matrix![
            f(2), f(1);
            f(1), f(1)
        ];
        assert_eq!(
            invertible.solve(&Vector::new(&[f(5), f(3)])),
            Ok(LinearSolution::Unique(Vector::new(&[f(2), f(1)])))
        );

        let deficient: Matrix<F> = matrix![
            f(1), f(2);
            f(2), f(4)
        ];
        assert_eq!(
            deficient.solve(&Vector::new(&[f(3), f(6)])),
            Ok(LinearSolution::Affine {
                particular: Vector::new(&[f(3), f(0)]),
                kernel: matrix![f(1), f(270)],
            })
        );
        assert_eq!(
            deficient.solve(&Vector::new(&[f(3), f(7)])),
            Ok(LinearSolution::Inconsistent)
        );

        // One inconsistent column makes a matrix of right-hand sides inconsistent.
        let mixed: Matrix<F> = matrix![
            f(3), f(3);
            f(6), f(7)
        ];
        assert_eq!(deficient.solve(&mixed), Ok(LinearSolution::Inconsistent));

        // A row vector is read as the same right-hand side.
        assert_eq!(
            invertible.solve(&Vector::new(&[f(5), f(3)]).transpose()),
            Ok(LinearSolution::Unique(Vector::new(&[f(2), f(1)])))
        );
    }

    #[test]
    fn test_solve_rejects_a_right_hand_side_of_the_wrong_height() {
        type F = Zp541;
        let a = Matrix::<F>::identity(3);
        assert_eq!(
            a.solve(&Vector::<F>::zero(2)),
            Err(Error::IncompatibleShapes {
                left: (3, 3),
                right: (2, 1),
            })
        );
        assert_eq!(
            a.solve(&Matrix::<F>::zero(4, 2)),
            Err(Error::IncompatibleShapes {
                left: (3, 3),
                right: (4, 2),
            })
        );
    }

    /// Matrices with no rows or no columns have the subspaces their shapes dictate.
    #[test]
    fn test_empty_shapes() {
        type F = Zp541;
        let no_rows = Matrix::<F>::zero(0, 3);
        assert_eq!(no_rows.rank_profile(), Vec::<usize>::new());
        assert_eq!(no_rows.right_kernel(), Matrix::identity(3));
        assert_eq!(no_rows.left_kernel(), Matrix::zero(0, 0));
        assert_eq!(no_rows.row_space(), Matrix::zero(0, 3));
        assert_eq!(no_rows.column_space(), Matrix::zero(0, 0));
        assert_eq!(
            no_rows.solve(&Vector::<F>::zero(0)),
            Ok(LinearSolution::Affine {
                particular: Vector::zero(3),
                kernel: Matrix::identity(3),
            })
        );

        let no_columns = Matrix::<F>::zero(3, 0);
        assert_eq!(no_columns.right_kernel(), Matrix::zero(0, 0));
        assert_eq!(no_columns.left_kernel(), Matrix::identity(3));
        assert_eq!(
            no_columns.solve(&Vector::<F>::zero(3)),
            Ok(LinearSolution::Unique(Vector::zero(0)))
        );
        assert_eq!(
            no_columns.solve(&Vector::new(&[F::new(0), F::new(1), F::new(0)])),
            Ok(LinearSolution::Inconsistent)
        );

        let nothing = Matrix::<F>::zero(0, 0);
        check_subspaces(&nothing);
        check_solution(&nothing, &nothing);
        check_solution(&no_rows, &Matrix::zero(0, 1));

        // No right-hand sides at all: vacuously consistent.
        assert_eq!(
            Matrix::<F>::identity(2).solve(&Matrix::<F>::zero(2, 0)),
            Ok(LinearSolution::Unique(Matrix::zero(2, 0)))
        );
    }
}
