use crate::{
    fields::Zp2,
    linalg::{
        gf2::{
            reduced_row_echelon_four_russians, reduced_row_echelon_packed, BitMatrix,
            MAX_TABLE_BITS,
        },
        sparse::{reduced_row_echelon, SparseMatrix, SparseRow},
    },
    FiniteField,
};

pub(crate) fn canonical<F: FiniteField>(mut matrix: SparseMatrix<F>) -> Vec<SparseRow<F>> {
    reduced_row_echelon(&mut matrix);
    let mut rows: Vec<_> = matrix
        .rows()
        .iter()
        .filter(|row| !row.is_zero())
        .cloned()
        .collect();
    rows.sort_by_key(SparseRow::leading_column);
    rows
}

/// The generic kernel's RREF as its nonzero rows in pivot order.
pub(crate) fn generic_rref(matrix: &SparseMatrix<Zp2>) -> (Vec<SparseRow<Zp2>>, usize) {
    let mut working = matrix.clone();
    let statistics = reduced_row_echelon(&mut working);
    working.sort_rows_by_leading_column();
    let rows = working
        .rows()
        .iter()
        .filter(|row| !row.is_zero())
        .cloned()
        .collect();
    (rows, statistics.rank)
}

pub(crate) fn packed_rref(
    matrix: &SparseMatrix<Zp2>,
    k: Option<usize>,
) -> (Vec<SparseRow<Zp2>>, usize) {
    let mut packed = BitMatrix::from_sparse(matrix);
    let statistics = match k {
        None => reduced_row_echelon_packed(&mut packed),
        Some(k) => reduced_row_echelon_four_russians(&mut packed, k),
    };
    let sparse = packed.to_sparse();
    let rows: Vec<_> = sparse.rows().to_vec();
    assert!(
        rows[statistics.rank.min(rows.len())..]
            .iter()
            .all(SparseRow::is_zero),
        "zero rows must follow the {} pivot rows",
        statistics.rank
    );
    (rows[..statistics.rank].to_vec(), statistics.rank)
}

pub(crate) fn assert_all_kernels_agree(matrix: &SparseMatrix<Zp2>) {
    let expected = generic_rref(matrix);
    assert_eq!(
        packed_rref(matrix, None),
        expected,
        "plain Gauss-Jordan disagreed"
    );
    for k in [1, 2, 3, 4, 6, 8, MAX_TABLE_BITS] {
        assert_eq!(
            packed_rref(matrix, Some(k)),
            expected,
            "Four Russians k={k} disagreed"
        );
    }
}
