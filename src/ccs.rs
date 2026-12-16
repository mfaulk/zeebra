//! Customizable constraint systems (CCS): Setty, Thaler and Wahby, "Customizable constraint
//! systems for succinct arguments", ePrint 2023/552. R1CS, Plonkish and AIR all lower to CCS, so
//! it is the internal form the constraint importers share (#1368).
//!
//! A CCS over `F` is `t` sparse `m × n` matrices `M_0..M_{t-1}`, and `q` terms, each a constant `c_i`
//! and a multiset `S_i` of matrix indices. An assignment `z ∈ F^n` satisfies it when
//!
//! ```text
//! Σ_i c_i · ∘_{j ∈ S_i} (M_j · z) = 0,
//! ```
//!
//! with `∘` the entrywise product. Columns follow [`crate::r1cs`]: column 0 is the constant one and
//! column `i > 0` is variable `i − 1`, so [`Ccs::from_r1cs`] needs no relabelling. That orders the
//! columns differently from the paper's `z = (w, 1, x)`; it is the same set of systems.

use std::fmt;

use crate::{
    r1cs::{Expansion, ExpansionStats, ImportLimits, R1cs},
    KnownOrder, Monomial, MultivariatePolynomial,
};

/// A rejected shape, entry, assignment or resource boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CcsError {
    /// A matrix's dimensions differ from the system's.
    Shape {
        /// The matrix index.
        matrix: usize,
        /// Its rows and columns.
        found: (usize, usize),
        /// The system's rows and columns.
        expected: (usize, usize),
    },
    /// A row's entries are unordered, repeated, past the last column, or zero.
    InvalidEntry {
        /// The matrix index, or the order it was given in.
        matrix: usize,
        /// The row.
        row: usize,
    },
    /// A term names a matrix the system does not have.
    InvalidTerm {
        /// The term index.
        term: usize,
        /// The matrix index it names.
        matrix: usize,
    },
    /// No column for the constant one.
    NoConstantColumn,
    /// An assignment is not one value per column.
    AssignmentLength {
        /// The column count.
        expected: usize,
        /// The assignment's length.
        actual: usize,
    },
    /// Column 0 of an assignment is not one.
    ConstantWire,
    /// The polynomial capacity `N` is below the variable count.
    Arity {
        /// Variables needed: columns minus the constant one.
        needed: usize,
        /// The `N` asked for.
        capacity: usize,
    },
    /// An [`ImportLimits`] bound would be crossed.
    Limit {
        /// What was counted.
        resource: &'static str,
        /// The bound.
        limit: usize,
    },
    /// The cooperative deadline in [`ImportLimits::timeout`] expired.
    Deadline,
}

impl fmt::Display for CcsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "CCS: {self:?}")
    }
}

impl std::error::Error for CcsError {}

/// A sparse matrix, row by row, each row's entries in strictly increasing column order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SparseMatrix<F: KnownOrder> {
    columns: usize,
    rows: Vec<Vec<(u32, F)>>,
}

impl<F: KnownOrder> SparseMatrix<F> {
    /// A matrix of `columns` columns with these rows.
    ///
    /// # Errors
    /// [`CcsError::InvalidEntry`] (with `matrix` 0) for an entry out of column order, repeated,
    /// past the last column, or zero.
    pub fn new(columns: usize, rows: Vec<Vec<(u32, F)>>) -> Result<Self, CcsError> {
        for (row, entries) in rows.iter().enumerate() {
            let ordered = entries.windows(2).all(|pair| pair[0].0 < pair[1].0);
            let in_range = entries
                .iter()
                .all(|(column, _)| (*column as usize) < columns);
            let nonzero = entries.iter().all(|(_, value)| !value.is_zero());
            if !(ordered && in_range && nonzero) {
                return Err(CcsError::InvalidEntry { matrix: 0, row });
            }
        }
        Ok(Self { columns, rows })
    }

    /// The number of rows.
    pub fn rows(&self) -> usize {
        self.rows.len()
    }

    /// The number of columns.
    pub fn columns(&self) -> usize {
        self.columns
    }

    /// Row `row`'s entries, as `(column, value)` in increasing column order.
    pub fn row(&self, row: usize) -> &[(u32, F)] {
        &self.rows[row]
    }

    fn dot(&self, row: usize, z: &[F]) -> F {
        self.rows[row]
            .iter()
            .fold(F::zero(), |sum, (column, value)| {
                sum + *value * z[*column as usize]
            })
    }
}

/// One term `c · ∘_{j ∈ S} M_j z` of the sum.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Term<F: KnownOrder> {
    /// `c`.
    pub coefficient: F,
    /// `S`, a multiset of matrix indices: a repeated index is a repeated factor, and an empty one
    /// makes the term the constant `c` in every row.
    pub matrices: Vec<usize>,
}

/// A customizable constraint system. See the module documentation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Ccs<F: KnownOrder> {
    rows: usize,
    columns: usize,
    matrices: Vec<SparseMatrix<F>>,
    terms: Vec<Term<F>>,
}

impl<F: KnownOrder> Ccs<F> {
    /// A system of `rows` constraints over `columns` columns, column 0 the constant one.
    ///
    /// # Errors
    /// [`CcsError::NoConstantColumn`] for zero columns, [`CcsError::Shape`] for a matrix of other
    /// dimensions, and [`CcsError::InvalidTerm`] for a term naming a matrix past the last.
    pub fn new(
        rows: usize,
        columns: usize,
        matrices: Vec<SparseMatrix<F>>,
        terms: Vec<Term<F>>,
    ) -> Result<Self, CcsError> {
        if columns == 0 {
            return Err(CcsError::NoConstantColumn);
        }
        for (index, matrix) in matrices.iter().enumerate() {
            if (matrix.rows(), matrix.columns()) != (rows, columns) {
                return Err(CcsError::Shape {
                    matrix: index,
                    found: (matrix.rows(), matrix.columns()),
                    expected: (rows, columns),
                });
            }
        }
        for (index, term) in terms.iter().enumerate() {
            if let Some(&matrix) = term.matrices.iter().find(|&&j| j >= matrices.len()) {
                return Err(CcsError::InvalidTerm {
                    term: index,
                    matrix,
                });
            }
        }
        Ok(Self {
            rows,
            columns,
            matrices,
            terms,
        })
    }

    /// R1CS as the CCS with `M = (A, B, C)` and the terms `+1·(A∘B)` and `−1·C`.
    ///
    /// Row `i` is the R1CS file's row `i`, and the columns are its wires.
    pub fn from_r1cs(r1cs: &R1cs<F>) -> Self {
        let columns = r1cs.header().wire_count;
        let matrix =
            |pick: fn(&crate::r1cs::Constraint<F>) -> &crate::r1cs::LinearCombination<F>| {
                SparseMatrix {
                    columns,
                    rows: r1cs
                        .constraints()
                        .iter()
                        .map(|row| pick(row).terms().to_vec())
                        .collect(),
                }
            };
        Self {
            rows: r1cs.constraints().len(),
            columns,
            matrices: vec![matrix(|r| &r.a), matrix(|r| &r.b), matrix(|r| &r.c)],
            terms: vec![
                Term {
                    coefficient: F::one(),
                    matrices: vec![0, 1],
                },
                Term {
                    coefficient: -F::one(),
                    matrices: vec![2],
                },
            ],
        }
    }

    /// The number of constraints, `m`.
    pub fn rows(&self) -> usize {
        self.rows
    }

    /// The number of columns, `n`, including the constant one.
    pub fn columns(&self) -> usize {
        self.columns
    }

    /// The matrices `M_0..M_{t-1}`.
    pub fn matrices(&self) -> &[SparseMatrix<F>] {
        &self.matrices
    }

    /// The terms `(c_i, S_i)`.
    pub fn terms(&self) -> &[Term<F>] {
        &self.terms
    }

    /// The degree `d`: the largest multiset, so the largest degree a row's polynomial can have.
    pub fn degree(&self) -> usize {
        self.terms
            .iter()
            .map(|t| t.matrices.len())
            .max()
            .unwrap_or(0)
    }

    /// Each row's residual `Σ_i c_i · ∏_{j ∈ S_i} (M_j z)_row`, straight from the matrices; zero in
    /// every row exactly when `z` satisfies the system.
    ///
    /// # Errors
    /// [`CcsError::AssignmentLength`] unless `z` has one value per column, and
    /// [`CcsError::ConstantWire`] unless `z[0]` is one.
    pub fn evaluate_assignment(&self, z: &[F]) -> Result<Vec<F>, CcsError> {
        if z.len() != self.columns {
            return Err(CcsError::AssignmentLength {
                expected: self.columns,
                actual: z.len(),
            });
        }
        if z[0] != F::one() {
            return Err(CcsError::ConstantWire);
        }
        Ok((0..self.rows)
            .map(|row| {
                self.terms.iter().fold(F::zero(), |sum, term| {
                    let product = term.matrices.iter().fold(F::one(), |product, &j| {
                        product * self.matrices[j].dot(row, z)
                    });
                    sum + term.coefficient * product
                })
            })
            .collect())
    }

    /// One polynomial per row in `N` variables, column `i > 0` as variable `i − 1`, under the
    /// default [`ImportLimits`]. The same [`Expansion`] [`R1cs::expand`] returns, so the analyses
    /// that take one take either.
    ///
    /// # Errors
    /// As [`Self::expand_within`].
    pub fn expand<const N: usize>(&self) -> Result<Expansion<N, F>, CcsError> {
        self.expand_within(&ImportLimits::default())
    }

    /// [`Self::expand`] under `limits`: `max_products` bounds the scalar products before
    /// cancellation, `max_expanded_terms` the terms kept, `max_wires − 1` the capacity `N`, and
    /// `timeout` the whole call.
    ///
    /// # Errors
    /// [`CcsError::Arity`] if `N` is below the variable count, [`CcsError::Limit`] or
    /// [`CcsError::Deadline`] on a crossed bound.
    pub fn expand_within<const N: usize>(
        &self,
        limits: &ImportLimits,
    ) -> Result<Expansion<N, F>, CcsError> {
        let started = std::time::Instant::now();
        let deadline = || {
            if started.elapsed() > limits.timeout {
                Err(CcsError::Deadline)
            } else {
                Ok(())
            }
        };
        let needed = self.columns - 1;
        if needed > N {
            return Err(CcsError::Arity {
                needed,
                capacity: N,
            });
        }
        bound(N, limits.max_wires.saturating_sub(1), "polynomial capacity")?;
        let mut stats = ExpansionStats {
            source_terms: self
                .matrices
                .iter()
                .map(|m| m.rows.iter().map(Vec::len).sum::<usize>())
                .sum(),
            ..ExpansionStats::default()
        };
        let mut polynomials = Vec::with_capacity(self.rows);
        for row in 0..self.rows {
            let mut polynomial = MultivariatePolynomial::<N, F>::zero();
            for term in &self.terms {
                deadline()?;
                // AIR lowering leaves many groups empty on short rows. An empty
                // factor annihilates the product even if an earlier prefix overflows.
                let mut widths = term
                    .matrices
                    .iter()
                    .map(|&j| self.matrices[j].rows[row].len());
                if widths.clone().any(|width| width == 0) {
                    continue;
                }
                let products = widths
                    .try_fold(1usize, usize::checked_mul)
                    .and_then(|count| stats.products.checked_add(count))
                    .ok_or(CcsError::Limit {
                        resource: "products",
                        limit: limits.max_products,
                    })?;
                bound(products, limits.max_products, "products")?;
                stats.products = products;
                let mut product = constant::<N, F>(term.coefficient);
                for &j in &term.matrices {
                    product = &product * &self.linear_form::<N>(j, row);
                }
                polynomial += &product;
            }
            let count = polynomial.terms().len();
            let expanded = stats.expanded_terms.saturating_add(count);
            bound(expanded, limits.max_expanded_terms, "expanded terms")?;
            stats.expanded_terms = expanded;
            stats.max_row_terms = stats.max_row_terms.max(count);
            polynomials.push(polynomial);
        }
        deadline()?;
        Ok(Expansion {
            polynomials,
            row_ids: (0..self.rows).collect(),
            variable_to_wire: (1..self.columns as u32).collect(),
            stats,
        })
    }

    /// `(M_j z)_row` as a polynomial: column 0 the constant, column `i` the variable `i − 1`.
    fn linear_form<const N: usize>(&self, j: usize, row: usize) -> MultivariatePolynomial<N, F> {
        let terms: Vec<(Monomial<N>, F)> = self.matrices[j].rows[row]
            .iter()
            .map(|(column, value)| {
                let mut powers = [0u32; N];
                if *column != 0 {
                    powers[*column as usize - 1] = 1;
                }
                (Monomial::new(&powers), *value)
            })
            .collect();
        MultivariatePolynomial::new(&terms)
    }
}

fn constant<const N: usize, F: KnownOrder>(value: F) -> MultivariatePolynomial<N, F> {
    MultivariatePolynomial::new(&[(Monomial::new(&[0u32; N]), value)])
}

fn bound(value: usize, limit: usize, resource: &'static str) -> Result<(), CcsError> {
    if value > limit {
        Err(CcsError::Limit { resource, limit })
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::{Bn254Fr, Zp32003},
        FiniteField, One, Zero,
    };

    type F = Zp32003;

    fn f(value: i64) -> F {
        if value < 0 {
            -F::new(value.unsigned_abs())
        } else {
            F::new(value as u64)
        }
    }

    fn matrix(columns: usize, rows: &[&[(u32, i64)]]) -> SparseMatrix<F> {
        SparseMatrix::new(
            columns,
            rows.iter()
                .map(|row| row.iter().map(|(c, v)| (*c, f(*v))).collect())
                .collect(),
        )
        .unwrap()
    }

    fn term(coefficient: i64, matrices: &[usize]) -> Term<F> {
        Term {
            coefficient: f(coefficient),
            matrices: matrices.to_vec(),
        }
    }

    fn parse(text: &str) -> MultivariatePolynomial<2, F> {
        MultivariatePolynomial::parse(text, ["x", "y"]).unwrap()
    }

    // R1CS lowers to CCS with the same residuals and the same polynomials, on the public fixture.
    #[test]
    fn test_r1cs_lowers_to_the_same_rows_and_polynomials() {
        let bytes = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/r1cs/multiplier.r1cs"
        ));
        let r1cs = R1cs::<Bn254Fr>::parse(bytes, &ImportLimits::default()).unwrap();
        let ccs = Ccs::from_r1cs(&r1cs);
        assert_eq!((ccs.degree(), ccs.matrices().len()), (2, 3));
        for wires in [[1u64, 15, 3, 5], [1, 16, 3, 5], [1, 0, 0, 7]] {
            let wires = wires.map(Bn254Fr::new);
            assert_eq!(
                ccs.evaluate_assignment(&wires).unwrap(),
                r1cs.evaluate_assignment(&wires).unwrap()
            );
        }
        let (ours, theirs) = (ccs.expand::<3>().unwrap(), r1cs.expand::<3>().unwrap());
        assert_eq!(ours.polynomials, theirs.polynomials);
        assert_eq!(ours.variable_to_wire, theirs.variable_to_wire);
        assert_eq!(ours.row_ids, theirs.row_ids);
    }

    // A degree-3 term from a repeated matrix: x^3 - y = 0 over z = (1, x, y).
    #[test]
    fn test_a_repeated_matrix_is_a_repeated_factor() {
        let x = matrix(3, &[&[(1, 1)]]);
        let y = matrix(3, &[&[(2, 1)]]);
        let ccs = Ccs::new(1, 3, vec![x, y], vec![term(1, &[0, 0, 0]), term(-1, &[1])]).unwrap();
        assert_eq!(ccs.degree(), 3);
        let residual =
            |x: u64, y: u64| ccs.evaluate_assignment(&[F::one(), f(x as i64), f(y as i64)]);
        assert_eq!(residual(2, 8).unwrap(), vec![F::zero()]);
        assert_eq!(residual(2, 7).unwrap(), vec![F::one()]);
        assert_eq!(ccs.expand::<2>().unwrap().polynomials, vec![parse("x^3-y")]);
    }

    // A Plonkish gate q_L*a + q_R*b + q_O*c + q_M*a*b + q_C = 0, its per-row selectors folded into
    // the matrices: one linear matrix and q_M*a times b.
    #[test]
    fn test_plonkish_gates_lower_with_selectors_in_the_matrices() {
        // z = (1, x, y, w). Row 0: x*y - w = 0. Row 1: x + y - w + 2 = 0.
        let linear = matrix(4, &[&[(3, -1)], &[(0, 2), (1, 1), (2, 1), (3, -1)]]);
        let scaled_a = matrix(4, &[&[(1, 1)], &[]]);
        let b = matrix(4, &[&[(2, 1)], &[(2, 1)]]);
        let ccs = Ccs::new(
            2,
            4,
            vec![linear, scaled_a, b],
            vec![term(1, &[0]), term(1, &[1, 2])],
        )
        .unwrap();
        let z = |x: i64, y: i64, w: i64| [F::one(), f(x), f(y), f(w)];
        // x = 3, y = 4 gives w = 12 from row 0, and row 1 needs 3 + 4 + 2 = w: not both.
        assert_eq!(
            ccs.evaluate_assignment(&z(3, 4, 12)).unwrap(),
            vec![F::zero(), f(-3)]
        );
        // x*y = x + y + 2 at x = 2, y = 4: w = 8.
        assert!(ccs
            .evaluate_assignment(&z(2, 4, 8))
            .unwrap()
            .iter()
            .all(Zero::is_zero));
        let expansion = ccs.expand::<3>().unwrap();
        let parse3 = |text| MultivariatePolynomial::<3, F>::parse(text, ["x", "y", "w"]).unwrap();
        assert_eq!(
            expansion.polynomials,
            vec![parse3("x*y-w"), parse3("x+y-w+2")]
        );
        // The expansion evaluates as the matrices do.
        let point = [f(2), f(5), f(1)];
        let direct = ccs
            .evaluate_assignment(&[F::one(), point[0], point[1], point[2]])
            .unwrap();
        let expanded: Vec<F> = expansion
            .polynomials
            .iter()
            .map(|p| p.eval(&point))
            .collect();
        assert_eq!(direct, expanded);
    }

    #[test]
    fn test_malformed_systems_and_assignments_are_refused() {
        let bad_row = SparseMatrix::new(3, vec![vec![(2, f(1)), (1, f(1))]]);
        assert_eq!(bad_row, Err(CcsError::InvalidEntry { matrix: 0, row: 0 }));
        assert!(SparseMatrix::new(3, vec![vec![(3, f(1))]]).is_err());
        assert!(SparseMatrix::new(3, vec![vec![(1, F::zero())]]).is_err());
        let x = matrix(3, &[&[(1, 1)]]);
        assert_eq!(
            Ccs::new(2, 3, vec![x.clone()], vec![]),
            Err(CcsError::Shape {
                matrix: 0,
                found: (1, 3),
                expected: (2, 3)
            })
        );
        assert_eq!(
            Ccs::new(1, 3, vec![x.clone()], vec![term(1, &[0, 1])]),
            Err(CcsError::InvalidTerm { term: 0, matrix: 1 })
        );
        assert_eq!(
            Ccs::<F>::new(0, 0, vec![], vec![]),
            Err(CcsError::NoConstantColumn)
        );
        let ccs = Ccs::new(1, 3, vec![x], vec![term(1, &[0, 0])]).unwrap();
        assert_eq!(
            ccs.evaluate_assignment(&[F::one()]),
            Err(CcsError::AssignmentLength {
                expected: 3,
                actual: 1
            })
        );
        assert_eq!(
            ccs.evaluate_assignment(&[F::zero(), F::one(), F::one()]),
            Err(CcsError::ConstantWire)
        );
        assert_eq!(
            ccs.expand::<1>().map(|_| ()),
            Err(CcsError::Arity {
                needed: 2,
                capacity: 1
            })
        );
        let tight = ImportLimits {
            max_products: 0,
            ..ImportLimits::default()
        };
        assert_eq!(
            ccs.expand_within::<2>(&tight).map(|_| ()),
            Err(CcsError::Limit {
                resource: "products",
                limit: 0
            })
        );
    }

    #[test]
    fn test_empty_factor_annuls_even_an_overflowing_product() {
        let sum = matrix(2, &[&[(0, 1), (1, 1)]]);
        let zero = matrix(2, &[&[]]);
        let limits = ImportLimits {
            max_products: 0,
            ..ImportLimits::default()
        };
        let mut indices = vec![0; usize::BITS as usize];
        indices.push(1);
        for _ in 0..2 {
            let ccs = Ccs::new(
                1,
                2,
                vec![sum.clone(), zero.clone()],
                vec![term(1, &indices)],
            )
            .unwrap();
            let expanded = ccs.expand_within::<1>(&limits).unwrap();
            assert_eq!(expanded.stats.products, 0);
            assert!(expanded.polynomials[0].is_zero());
            assert_eq!(
                ccs.evaluate_assignment(&[F::one(), f(2)]).unwrap(),
                vec![F::zero()]
            );
            indices.reverse();
        }
    }

    #[test]
    fn test_product_count_overflow_is_a_limit_even_at_usize_max() {
        let limits = ImportLimits {
            max_products: usize::MAX,
            ..ImportLimits::default()
        };
        let bits = usize::BITS as usize;
        // Overflow inside one term, then while adding two representable counts.
        for terms in [
            vec![term(1, &vec![0; bits])],
            vec![term(1, &vec![0; bits - 1]); 2],
        ] {
            let sum = matrix(2, &[&[(0, 1), (1, 1)]]);
            let ccs = Ccs::new(1, 2, vec![sum], terms).unwrap();
            assert_eq!(
                ccs.expand_within::<1>(&limits).unwrap_err(),
                CcsError::Limit {
                    resource: "products",
                    limit: usize::MAX
                }
            );
        }
    }

    // An empty multiset is the constant c in every row.
    #[test]
    fn test_an_empty_multiset_is_a_constant() {
        let x = matrix(2, &[&[(1, 1)], &[(1, 1)]]);
        let ccs = Ccs::new(2, 2, vec![x], vec![term(1, &[0, 0]), term(-4, &[])]).unwrap();
        let expansion = ccs.expand::<1>().unwrap();
        let x2 = MultivariatePolynomial::<1, F>::parse("x^2-4", ["x"]).unwrap();
        assert_eq!(expansion.polynomials, vec![x2.clone(), x2]);
        assert_eq!(
            ccs.evaluate_assignment(&[F::one(), f(2)]).unwrap(),
            vec![F::zero(); 2]
        );
    }
}
