//! Multiplication by a variable, as a linear operator on the quotient algebra.
//!
//! The columns are stored three ways because the object has three shapes, and which one a column
//! has is a property of the ideal rather than of the operator.
//!
//! The standard monomials are closed downwards, so only the outer surface of the staircase leaves
//! it under multiplication: for most basis monomials `b_j` the product `x_i b_j` is itself standard
//! and the column is a unit vector costing no storage and no reduction. A dense `D x D` matrix per
//! variable would hold `N * D^2` field elements of which the great majority are structurally zero.
//!
//! A column that *does* leave the staircase, though, is not necessarily sparse. Measured over the
//! benchmark corpus, a reduced column holds **79% of `D` on katsura-7 and 0.14% on planted-10** —
//! and at `size_of::<(usize, F)>()` against `size_of::<F>()`, a sparse column costs twice a dense
//! cell per entry, so it only saves below half fill. Katsura is above it and the rest is far below.
//! Hence [`OperatorStorage`](super::OperatorStorage), which decides per column rather than per
//! operator or per crate.
//!
//! See §7 of `docs/MILESTONE-FGLM-SCALABILITY.md`.

use std::{mem::size_of, ops::Range};

use crate::{fields::ConcurrentJob, grobner::fglm::options::OperatorStorage, FiniteField};

/// Column `j` of an operator: where multiplication sends the `j`-th standard monomial.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Column<F: FiniteField> {
    /// The product is the standard monomial at this index, so the column is a unit vector.
    Standard(usize),

    /// The product left the staircase and reduced to this combination of standard monomials,
    /// ascending by index. Empty when the product reduced to zero, which allocates nothing and is
    /// the compact representation of a zero column.
    Sparse(Box<[(usize, F)]>),

    /// The same column as `D` coefficients, zeros included.
    ///
    /// Cheaper than [`Self::Sparse`] above half fill, since an entry carries an index and a cell
    /// does not. Never chosen for a column that is not, which is the whole point of deciding per
    /// column.
    Dense(Box<[F]>),
}

// `Box<[T]>` and not `Vec<T>`, for two reasons that both matter at `N * D` columns. A boxed slice
// is two words where a `Vec` is three, and with two of the three variants holding one the
// difference decides whether the enum is 24 bytes or 32 — on planted-10's 10,240 columns, 80 kB.
// And a boxed slice has no capacity to diverge from its length, so the bytes reported are the bytes
// allocated with nothing to reason about. The columns are never mutated after construction, so
// nothing is given up.

impl<F: FiniteField> Column<F> {
    /// The representation `storage` asks for, for a column of `entries` in dimension `dimension`.
    ///
    /// # Panics
    /// If an entry's index is not below `dimension`, which would make the dense form impossible
    /// and the sparse form a lie.
    fn build(entries: Vec<(usize, F)>, dimension: usize, storage: OperatorStorage) -> Self {
        debug_assert!(
            entries.iter().all(|(index, _)| *index < dimension),
            "a column entry is outside dimension {}",
            dimension
        );

        let dense = match storage {
            OperatorStorage::Sparse => false,
            OperatorStorage::Dense => true,
            // Bytes, not a fill fraction: the comparison is between what the two representations
            // would really allocate, so it stays right if either element size changes. The column
            // spine costs the same either way and so cancels.
            OperatorStorage::Adaptive => {
                dense_bytes::<F>(dimension) < sparse_bytes::<F>(entries.len())
            }
        };

        if !dense {
            return Column::Sparse(entries.into_boxed_slice());
        }
        let mut values = vec![F::zero(); dimension];
        for (index, value) in entries {
            values[index] = value;
        }
        Column::Dense(values.into_boxed_slice())
    }

    /// Nonzero coefficients, which is what the entry budget counts.
    ///
    /// `O(D)` for a dense column, since the zeros have to be skipped over to be excluded. Called
    /// once per conversion, not per application.
    fn entries(&self) -> usize {
        match self {
            Column::Standard(_) => 0,
            Column::Sparse(entries) => entries.len(),
            Column::Dense(values) => values.iter().filter(|value| !value.is_zero()).count(),
        }
    }

    /// Field-element cells the representation allocates, zero or not.
    fn cells(&self) -> usize {
        match self {
            Column::Standard(_) => 0,
            Column::Sparse(entries) => entries.len(),
            Column::Dense(values) => values.len(),
        }
    }

    /// Heap bytes. Exact: a boxed slice has no capacity beyond its length.
    fn bytes(&self) -> usize {
        match self {
            Column::Standard(_) => 0,
            Column::Sparse(entries) => sparse_bytes::<F>(entries.len()),
            Column::Dense(values) => dense_bytes::<F>(values.len()),
        }
    }
}

/// What a sparse column of `entries` costs on the heap.
pub(super) fn sparse_bytes<F: FiniteField>(entries: usize) -> usize {
    entries * size_of::<(usize, F)>()
}

/// What a dense column in `dimension` dimensions costs on the heap.
pub(super) fn dense_bytes<F: FiniteField>(dimension: usize) -> usize {
    dimension * size_of::<F>()
}

/// `T_i : A -> A`, multiplication by one variable on `A = R/I`, in the standard monomial basis.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MultiplicationOperator<F: FiniteField> {
    columns: Vec<Column<F>>,
}

impl<F: FiniteField> MultiplicationOperator<F> {
    /// `D`, the dimension of the space the operator acts on.
    pub fn dimension(&self) -> usize {
        self.columns.len()
    }

    /// The operator applied to a coordinate vector.
    ///
    /// # Panics
    /// If `v` is not of length [`Self::dimension`]. A coordinate vector of the wrong length is a
    /// caller error that would otherwise give a silently truncated answer.
    pub fn apply(&self, v: &[F]) -> Vec<F> {
        assert_eq!(
            v.len(),
            self.columns.len(),
            "a coordinate vector of {} entries in a quotient algebra of dimension {}",
            v.len(),
            self.columns.len()
        );

        let mut result = vec![F::zero(); self.columns.len()];
        self.scatter_range(v, 0..self.columns.len(), &mut result);
        result
    }

    /// Columns `range`, each weighted by `v`'s entry at it, added into `result`: those columns'
    /// share of the forward product. The shares of disjoint ranges are independent and sum to the
    /// product, which is what lets [`Self::apply_on`] give each range its own buffer.
    pub(super) fn scatter_range(&self, v: &[F], range: Range<usize>, result: &mut [F]) {
        for (j, coefficient) in range.clone().zip(&v[range]) {
            // Skipped rather than multiplied: a quotient vector is often sparse, and for a
            // `Standard` column the whole contribution is one addition.
            if coefficient.is_zero() {
                continue;
            }
            match &self.columns[j] {
                // `+=` rather than `=`, though no earlier column can have written to `k`. If
                // column `j` is a unit vector at `k` then `b_k = x_i b_j`, and for any earlier
                // column `j'` the terms of `normal_form(x_i b_j')` are all strictly below
                // `x_i b_j'`, which is below `x_i b_j = b_k` because multiplying by a variable
                // preserves the order. So the slot is provably zero here — but the argument
                // depends on the basis being sorted ascending, and accumulating does not.
                Column::Standard(k) => result[*k] += *coefficient,
                Column::Sparse(entries) => {
                    for (k, value) in entries {
                        result[*k] += *coefficient * *value;
                    }
                }
                // Two sequential slices and no indices to follow, against `D` multiplications
                // where the sparse form does one per entry. Worth it exactly when the column is
                // dense enough that those are nearly the same number — which is the condition
                // `Adaptive` already selects on, for storage. Whether it is also the right
                // condition for *time* is what `benches/fglm.rs` measures.
                Column::Dense(values) => {
                    for (slot, value) in result.iter_mut().zip(values) {
                        *slot += *coefficient * *value;
                    }
                }
            }
        }
    }

    /// [`Self::apply`] on a team of up to `workers`, the calling thread included. The columns are
    /// cut into [`Self::transpose_blocks`]; each member scatters its block into its own buffer of
    /// `D` and the calling thread sums the buffers in block order (#1828). Field addition is exact,
    /// so the result is the serial product at every team size. The summing is `blocks · D`
    /// additions against the operator's cells. It replaces #1779's split of the result into row
    /// blocks, in which every member walked every column: at 8 members that was 1.2–1.3x slower on
    /// Katsura-shaped operators and 2x on Poseidon2's (`docs/research/1828-certificate-team.md`).
    /// One block, or a field that cannot prove `Send + Sync`, runs on the calling thread.
    ///
    /// # Panics
    /// If `v` is not of length [`Self::dimension`].
    pub(super) fn apply_on(&self, v: &[F], workers: usize) -> Vec<F> {
        assert_eq!(
            v.len(),
            self.dimension(),
            "coordinate vector has wrong dimension"
        );
        // Before the blocks are cut: cutting them walks every column, which on a sparse operator
        // costs about what the product does (#1864).
        if workers <= 1 {
            return self.apply(v);
        }
        let blocks = self.transpose_blocks(workers);
        if blocks.len() <= 1 {
            return self.apply(v);
        }
        let job = ApplyJob {
            operator: self,
            v,
            blocks: &blocks,
        };
        F::run_concurrent(job).unwrap_or_else(|_| self.apply(v))
    }

    /// Apply the transpose without materializing a dense matrix.
    pub(super) fn apply_transpose(&self, v: &[F]) -> Vec<F> {
        assert_eq!(
            v.len(),
            self.dimension(),
            "coordinate vector has wrong dimension"
        );
        self.transpose_range(v, 0..self.dimension())
    }

    /// Entries `range` of the transpose applied to `v`. Each is one column's dot product with `v`,
    /// independent of the others, which is what lets [`Self::apply_transpose_on`] split them.
    pub(super) fn transpose_range(&self, v: &[F], range: Range<usize>) -> Vec<F> {
        self.columns[range]
            .iter()
            .map(|column| match column {
                Column::Standard(k) => v[*k],
                Column::Sparse(entries) => entries
                    .iter()
                    .map(|(k, value)| v[*k] * *value)
                    .fold(F::zero(), |a, b| a + b),
                Column::Dense(values) => v
                    .iter()
                    .zip(values)
                    .map(|(a, b)| *a * *b)
                    .fold(F::zero(), |a, b| a + b),
            })
            .collect()
    }

    /// At most `workers` contiguous, non-empty column ranges covering the operator, of about equal
    /// transpose-product work: a column costs its stored cells, and at least one.
    ///
    /// Computed once per sequence, not per product (#1779). A column costs the forward product the
    /// same cells, so [`Self::apply_on`] takes the same blocks (#1828).
    pub(super) fn transpose_blocks(&self, workers: usize) -> Vec<Range<usize>> {
        let cost = |column: &Column<F>| column.cells().max(1);
        let total: usize = self.columns.iter().map(cost).sum();
        let blocks = workers.clamp(1, self.dimension().max(1));
        let mut ranges = Vec::with_capacity(blocks);
        let (mut start, mut done) = (0, 0);
        for (j, column) in self.columns.iter().enumerate() {
            done += cost(column);
            // Close block `b` once the work up to here reaches its share `(b + 1) / blocks`.
            if done * blocks >= (ranges.len() + 1) * total {
                ranges.push(start..j + 1);
                start = j + 1;
            }
        }
        debug_assert_eq!(start, self.dimension());
        ranges
    }

    /// [`Self::apply_transpose`] with each of `blocks` on its own member of one team, the calling
    /// thread included. Every entry is the same dot product the serial path takes, so the result
    /// is bit-identical at every block count. One block, or a field that cannot prove
    /// `Send + Sync`, runs on the calling thread.
    ///
    /// # Panics
    /// If `v` is not of length [`Self::dimension`], or `blocks` do not cover the columns in order.
    pub(super) fn apply_transpose_on(&self, v: &[F], blocks: &[Range<usize>]) -> Vec<F> {
        assert_eq!(
            v.len(),
            self.dimension(),
            "coordinate vector has wrong dimension"
        );
        if blocks.len() <= 1 {
            return self.apply_transpose(v);
        }
        let job = TransposeJob {
            operator: self,
            v,
            blocks,
        };
        F::run_concurrent(job).unwrap_or_else(|_| self.apply_transpose(v))
    }

    /// Column `j` as a dense coordinate vector: the matrix view.
    ///
    /// # Panics
    /// If `j` is not below [`Self::dimension`].
    pub fn column(&self, j: usize) -> Vec<F> {
        match &self.columns[j] {
            Column::Standard(k) => {
                let mut dense = vec![F::zero(); self.columns.len()];
                dense[*k] = F::one();
                dense
            }
            Column::Sparse(entries) => {
                let mut dense = vec![F::zero(); self.columns.len()];
                for (k, value) in entries {
                    dense[*k] = *value;
                }
                dense
            }
            // Already the answer, so no scatter: the representation a caller of this method wants
            // is the one the column is in.
            Column::Dense(values) => values.to_vec(),
        }
    }

    /// Column `j`'s nonzeros as `(row, coefficient)`, ascending by row: the sparse view.
    ///
    /// `O(entries)` for a unit or sparse column where [`Self::column`] is `O(D)`, which is what lets
    /// a caller re-pack the operator into another format without `D^2` work.
    ///
    /// # Panics
    /// If `j` is not below [`Self::dimension`].
    pub fn column_entries(&self, j: usize) -> Vec<(usize, F)> {
        match &self.columns[j] {
            Column::Standard(k) => vec![(*k, F::one())],
            Column::Sparse(entries) => entries
                .iter()
                .filter(|(_, value)| !value.is_zero())
                .copied()
                .collect(),
            Column::Dense(values) => values
                .iter()
                .enumerate()
                .filter(|(_, value)| !value.is_zero())
                .map(|(k, value)| (k, *value))
                .collect(),
        }
    }

    /// Nonzero coefficients across every column, which is what `max_operator_entries` counts.
    ///
    /// **Mathematical nonzeros, not allocated cells.** A dense column of a mostly-zero operator
    /// contributes its few nonzeros here and its whole length to [`Self::stored_cells`], which is
    /// why both exist. A unit-vector column contributes none to either.
    pub fn stored_entries(&self) -> usize {
        self.columns.iter().map(Column::entries).sum()
    }

    /// Field-element cells the columns allocate, zero or not.
    ///
    /// Equals [`Self::stored_entries`] when every reduced column is sparse, and exceeds it
    /// wherever one is dense.
    pub fn stored_cells(&self) -> usize {
        self.columns.iter().map(Column::cells).sum()
    }

    /// Bytes this operator's representation occupies, column spine included.
    ///
    /// Not the same as `stored_entries() * size_of::<(usize, F)>()`, in two directions: the spine
    /// costs one `Column` per column whether it stores anything or not, and a dense column costs
    /// cells rather than entries. The column heaps themselves are exact, since a boxed slice has
    /// no capacity to diverge from its length.
    ///
    /// Still an estimate of the representation and not a measurement of the process — it has no
    /// way to see the allocator's own per-allocation overhead. See
    /// [`FglmMemory`](super::FglmMemory) for the three quantities this is one of.
    pub fn stored_bytes(&self) -> usize {
        let spine = self.columns.capacity() * size_of::<Column<F>>();
        let heap: usize = self.columns.iter().map(Column::bytes).sum();
        spine + heap
    }

    /// How many columns are unit vectors, i.e. products that stayed inside the staircase.
    ///
    /// Reported because it is the property the representation is chosen for, so a caller can see
    /// whether it holds on their input rather than taking this module's word for it.
    pub fn standard_columns(&self) -> usize {
        self.columns
            .iter()
            .filter(|column| matches!(column, Column::Standard(_)))
            .count()
    }

    /// How many reduced columns are held densely.
    ///
    /// Zero under [`OperatorStorage::Sparse`], and under [`OperatorStorage::Adaptive`] the count of
    /// columns dense enough that a dense column was the smaller of the two.
    pub fn dense_columns(&self) -> usize {
        self.columns
            .iter()
            .filter(|column| matches!(column, Column::Dense(_)))
            .count()
    }
}

/// One transpose product's column blocks, shared out by [`MultiplicationOperator::apply_transpose_on`].
struct TransposeJob<'a, F: FiniteField> {
    operator: &'a MultiplicationOperator<F>,
    v: &'a [F],
    blocks: &'a [Range<usize>],
}

impl<F: FiniteField> ConcurrentJob<F> for TransposeJob<'_, F> {
    type Output = Vec<F>;

    fn run(self) -> Vec<F>
    where
        F: Send + Sync,
    {
        let parts = crate::util::team::run(self.blocks.len(), |index| {
            self.operator
                .transpose_range(self.v, self.blocks[index].clone())
        });
        let mut product = Vec::with_capacity(self.operator.dimension());
        for part in parts {
            product.extend(part.unwrap_or_else(|payload| std::panic::resume_unwind(payload)));
        }
        assert_eq!(
            product.len(),
            self.operator.dimension(),
            "blocks cover the columns"
        );
        product
    }
}

/// One forward product's column blocks, shared out by [`MultiplicationOperator::apply_on`].
struct ApplyJob<'a, F: FiniteField> {
    operator: &'a MultiplicationOperator<F>,
    v: &'a [F],
    blocks: &'a [Range<usize>],
}

impl<F: FiniteField> ConcurrentJob<F> for ApplyJob<'_, F> {
    type Output = Vec<F>;

    fn run(self) -> Vec<F>
    where
        F: Send + Sync,
    {
        let dimension = self.operator.dimension();
        let parts = crate::util::team::run(self.blocks.len(), |index| {
            let mut part = vec![F::zero(); dimension];
            self.operator
                .scatter_range(self.v, self.blocks[index].clone(), &mut part);
            part
        });
        let mut parts = parts
            .into_iter()
            .map(|part| part.unwrap_or_else(|payload| std::panic::resume_unwind(payload)));
        let mut product = parts.next().expect("two or more blocks");
        for part in parts {
            for (slot, value) in product.iter_mut().zip(part) {
                *slot += value;
            }
        }
        product
    }
}

/// Builds one operator's columns in the representation it was asked for.
pub(super) struct OperatorBuilder<F: FiniteField> {
    columns: Vec<Column<F>>,
    dimension: usize,
    storage: OperatorStorage,
}

impl<F: FiniteField> OperatorBuilder<F> {
    pub(super) fn new(dimension: usize, storage: OperatorStorage) -> Self {
        Self {
            columns: Vec::with_capacity(dimension),
            dimension,
            storage,
        }
    }

    /// The product was itself a standard monomial, at `index`.
    pub(super) fn push_standard(&mut self, index: usize) {
        self.columns.push(Column::Standard(index));
    }

    /// The product reduced to `entries`, which must be ascending by index.
    ///
    /// Returns the bytes the stored column occupies, so a caller enforcing a byte budget does not
    /// have to re-derive which representation was chosen.
    pub(super) fn push_reduced(&mut self, entries: Vec<(usize, F)>) -> usize {
        let column = Column::build(entries, self.dimension, self.storage);
        let bytes = column.bytes();
        self.columns.push(column);
        bytes
    }

    pub(super) fn finish(self) -> MultiplicationOperator<F> {
        MultiplicationOperator {
            columns: self.columns,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{dense_bytes, sparse_bytes, Column, MultiplicationOperator, OperatorBuilder};
    use crate::{
        fields::Zp2147483647, grobner::fglm::options::OperatorStorage, FiniteField, One, Zero,
    };
    use std::mem::size_of;

    type F = Zp2147483647;

    const STORAGES: [OperatorStorage; 3] = [
        OperatorStorage::Sparse,
        OperatorStorage::Adaptive,
        OperatorStorage::Dense,
    ];

    /// An operator of the given columns, in the given representation.
    fn operator(
        dimension: usize,
        columns: &[Option<Vec<(usize, F)>>],
        storage: OperatorStorage,
    ) -> MultiplicationOperator<F> {
        let mut builder = OperatorBuilder::new(dimension, storage);
        for column in columns {
            match column {
                None => builder.push_standard(0),
                Some(entries) => {
                    builder.push_reduced(entries.clone());
                }
            }
        }
        builder.finish()
    }

    /// A column with a mixture of shapes: a unit vector, a zero, a sparse one, and a full one.
    fn mixed_columns() -> Vec<Option<Vec<(usize, F)>>> {
        vec![
            None,
            Some(Vec::new()),
            Some(vec![(1, F::new(3))]),
            Some((0..4).map(|k| (k, F::new(k as u64 + 7))).collect()),
        ]
    }

    /// Every representation gives the same columns and the same application.
    ///
    /// The whole correctness requirement for M18-3: the representation is a storage choice, so no
    /// observable answer may depend on it.
    #[test]
    fn test_every_representation_agrees() {
        let columns = mixed_columns();
        let reference = operator(4, &columns, OperatorStorage::Sparse);

        for storage in STORAGES {
            let operator = operator(4, &columns, storage);

            for j in 0..4 {
                assert_eq!(
                    operator.column(j),
                    reference.column(j),
                    "{:?}: column {} differs",
                    storage,
                    j
                );
            }

            // Dense, sparse and unit input vectors, since the application branches on the input's
            // zeros as well as on the column's representation.
            let probes: [Vec<F>; 4] = [
                vec![F::one(), F::zero(), F::zero(), F::zero()],
                vec![F::zero(), F::zero(), F::new(5), F::zero()],
                (0..4).map(|k| F::new(k as u64 + 1)).collect(),
                vec![F::zero(); 4],
            ];
            for probe in &probes {
                assert_eq!(
                    operator.apply(probe),
                    reference.apply(probe),
                    "{:?}: apply differs on {:?}",
                    storage,
                    probe
                );
            }

            // Nonzeros are a property of the column, not of how it is held.
            assert_eq!(
                operator.stored_entries(),
                reference.stored_entries(),
                "{:?}: the nonzero count depends on the representation",
                storage
            );
        }
    }

    /// `column_entries` lists exactly the nonzeros of `column`, ascending, under every storage.
    #[test]
    fn test_column_entries_are_the_nonzeros_of_column() {
        let columns = mixed_columns();
        for storage in STORAGES {
            let operator = operator(4, &columns, storage);
            for j in 0..4 {
                let expected: Vec<(usize, F)> = operator
                    .column(j)
                    .into_iter()
                    .enumerate()
                    .filter(|(_, value)| !value.is_zero())
                    .collect();
                assert_eq!(
                    operator.column_entries(j),
                    expected,
                    "{:?}: column {}",
                    storage,
                    j
                );
            }
        }
    }

    /// `Sparse` holds no column densely and `Dense` holds every reduced column densely.
    #[test]
    fn test_the_storage_strategies_do_what_they_say() {
        let columns = mixed_columns();

        assert_eq!(
            operator(4, &columns, OperatorStorage::Sparse).dense_columns(),
            0
        );
        // Three reduced columns of the four; the first is a unit vector.
        assert_eq!(
            operator(4, &columns, OperatorStorage::Dense).dense_columns(),
            3
        );
    }

    /// `Adaptive` holds a column densely exactly when a dense column is the smaller of the two.
    #[test]
    fn test_adaptive_chooses_the_smaller_representation() {
        // At D = 4 a dense column is 32 bytes and a sparse entry is 16, so a column is held
        // densely from two entries up.
        assert_eq!(dense_bytes::<F>(4), 4 * size_of::<F>());
        assert_eq!(sparse_bytes::<F>(2), 2 * size_of::<(usize, F)>());

        let dense_of = |entries: usize| -> usize {
            let column: Vec<(usize, F)> = (0..entries).map(|k| (k, F::new(k as u64 + 1))).collect();
            operator(4, &[Some(column)], OperatorStorage::Adaptive).dense_columns()
        };

        assert_eq!(dense_of(0), 0, "an empty column should stay sparse");
        assert_eq!(dense_of(1), 0, "a one-entry column should stay sparse");
        assert_eq!(dense_of(2), 0, "a half-full column is a tie, so sparse");
        assert_eq!(
            dense_of(3),
            1,
            "a three-quarters-full column should be dense"
        );
        assert_eq!(dense_of(4), 1, "a full column should be dense");
    }

    /// A dense column costs cells where a sparse one costs entries, and both are reported.
    #[test]
    fn test_cells_and_entries_differ_only_for_a_dense_column() {
        let column: Vec<(usize, F)> = vec![(0, F::one()), (1, F::one()), (2, F::one())];

        let sparse = operator(4, &[Some(column.clone())], OperatorStorage::Sparse);
        assert_eq!(sparse.stored_entries(), 3);
        assert_eq!(sparse.stored_cells(), 3);

        let dense = operator(4, &[Some(column)], OperatorStorage::Dense);
        assert_eq!(
            dense.stored_entries(),
            3,
            "nonzeros are a property of the column"
        );
        assert_eq!(dense.stored_cells(), 4, "a dense column allocates D cells");
    }

    /// Bytes are the spine plus the heap, and the heap is what each representation really takes.
    ///
    /// The spine is the *capacity* of the column vector, which the builder sets to the dimension —
    /// so an operator built with one column of four still carries four columns' worth of spine.
    /// That is what the allocator was asked for and so what is reported.
    #[test]
    fn test_bytes_account_for_the_spine_and_the_heap() {
        let spine = 4 * size_of::<Column<F>>();
        let column: Vec<(usize, F)> = vec![(0, F::one()), (1, F::one()), (2, F::one())];

        let sparse = operator(4, &[Some(column.clone())], OperatorStorage::Sparse);
        assert_eq!(sparse.stored_bytes(), spine + 3 * size_of::<(usize, F)>());

        let dense = operator(4, &[Some(column)], OperatorStorage::Dense);
        assert_eq!(dense.stored_bytes(), spine + 4 * size_of::<F>());

        // A unit-vector column has no heap at all, so only the spine is left.
        let unit = operator(4, &[None], OperatorStorage::Adaptive);
        assert_eq!(unit.stored_bytes(), spine);
    }

    /// A column costs two words of spine, not three.
    ///
    /// The reason the variants hold boxed slices. At `N * D` columns the difference between a
    /// 24-byte and a 32-byte `Column` is 80 kB on planted-10, which is more than the entries of
    /// that instance's operators come to.
    #[test]
    fn test_a_column_is_three_words() {
        assert_eq!(size_of::<Column<F>>(), 3 * size_of::<usize>());
    }

    /// A zero column allocates nothing, whichever strategy is in force.
    ///
    /// §7.2 of the milestone proposal asks for a compact representation of a zero column. The
    /// sparse form already is one — an empty `Vec` allocates no heap — and `Adaptive` reaches it,
    /// since zero entries are always the cheaper side of the comparison.
    #[test]
    fn test_a_zero_column_allocates_nothing() {
        // Full width, so the operator can be applied: every one of the eight columns is zero.
        let columns: Vec<Option<Vec<(usize, F)>>> = (0..8).map(|_| Some(Vec::new())).collect();
        for storage in [OperatorStorage::Sparse, OperatorStorage::Adaptive] {
            let zero = operator(8, &columns, storage);
            assert_eq!(
                zero.stored_bytes(),
                8 * size_of::<Column<F>>(),
                "{:?}: a zero column allocated heap beyond the spine",
                storage
            );
            assert_eq!(zero.stored_entries(), 0);
            assert_eq!(zero.stored_cells(), 0);
            assert!(
                zero.apply(&[F::one(); 8]).iter().all(|v| v.is_zero()),
                "{:?}: the zero operator did not annihilate",
                storage
            );
        }
    }

    /// The zero-dimensional operator of the unit ideal has no columns and no storage.
    #[test]
    fn test_the_empty_operator_is_empty() {
        for storage in STORAGES {
            let empty = operator(0, &[], storage);
            assert_eq!(empty.dimension(), 0);
            assert_eq!(empty.stored_entries(), 0);
            assert_eq!(empty.stored_cells(), 0);
            assert!(empty.apply(&[]).is_empty());
        }
    }

    /// `push_reduced` reports the bytes the column it stored occupies.
    ///
    /// The byte budget is enforced from this, so a wrong figure would make the budget wrong rather
    /// than merely the report.
    #[test]
    fn test_push_reduced_reports_the_bytes_it_stored() {
        let entries: Vec<(usize, F)> = vec![(0, F::one()), (1, F::one()), (2, F::one())];

        let mut sparse = OperatorBuilder::<F>::new(4, OperatorStorage::Sparse);
        assert_eq!(
            sparse.push_reduced(entries.clone()),
            3 * size_of::<(usize, F)>()
        );

        let mut dense = OperatorBuilder::<F>::new(4, OperatorStorage::Dense);
        assert_eq!(dense.push_reduced(entries), 4 * size_of::<F>());

        let mut unit = OperatorBuilder::<F>::new(4, OperatorStorage::Adaptive);
        unit.push_standard(2);
        assert_eq!(unit.finish().stored_bytes(), 4 * size_of::<Column<F>>());
    }
    // Transposition preserves the dot-product duality for standard, zero, sparse and dense columns.
    #[test]
    fn test_transpose_duality_in_every_storage() {
        let u = [F::new(2), F::new(3), F::new(5), F::new(7)];
        let v = [F::new(11), F::new(13), F::new(17), F::new(19)];
        for storage in STORAGES {
            let op = operator(4, &mixed_columns(), storage);
            let left: F = u
                .iter()
                .zip(op.apply(&v))
                .map(|(a, b)| *a * b)
                .fold(F::zero(), |a, b| a + b);
            let right: F = op
                .apply_transpose(&u)
                .iter()
                .zip(v)
                .map(|(a, b)| *a * b)
                .fold(F::zero(), |a, b| a + b);
            assert_eq!(left, right);
            for j in 0..4 {
                let expected: F = op
                    .column(j)
                    .iter()
                    .zip(u)
                    .map(|(a, b)| *a * b)
                    .fold(F::zero(), |a, b| a + b);
                assert_eq!(op.apply_transpose(&u)[j], expected);
            }
        }
    }

    #[test]
    fn parked_products_reuse_members_across_direction_changes_and_join_on_error() {
        use crate::grobner::fglm::product_team::Products;
        use crate::util::team::census::Census;
        for storage in STORAGES {
            let op = operator(4, &mixed_columns(), storage);
            let census = Census::arm(std::time::Duration::ZERO);
            let result = Products::new(&op, 3).run(true, |products| {
                let mut v = (1..=4).map(F::new).collect::<Vec<_>>();
                for _ in 0..5 {
                    let u = products.transpose(&v);
                    assert_eq!(u, op.apply_transpose(&v));
                    v = products.forward(&u);
                    assert_eq!(v, op.apply(&u));
                }
                Err::<(), _>("stop")
            });
            assert_eq!(result, Err("stop"));
            assert_eq!(census.spawned(), op.transpose_blocks(3).len() - 1);
            assert_eq!(census.live(), 0);
        }
    }

    // #1779: the transpose product split into column blocks on a team is the serial product,
    // bit for bit, at every block count, and a team of `b` blocks spawns `b - 1` threads.
    #[test]
    fn test_transpose_on_a_team_is_the_serial_product() {
        use crate::util::team::census::Census;
        let dimension = 37;
        // Every column shape, with uneven costs so the blocks are not equal column counts.
        let columns: Vec<Option<Vec<(usize, F)>>> = (0..dimension)
            .map(|j| match j % 4 {
                0 => None,
                1 => Some(Vec::new()),
                2 => Some(vec![((j * 5) % dimension, F::new(j as u64 + 1))]),
                _ => Some(
                    (0..dimension)
                        .map(|k| (k, F::new((j * k) as u64 + 3)))
                        .collect(),
                ),
            })
            .collect();
        let u: Vec<F> = (0..dimension).map(|k| F::new(k as u64 * 11 + 2)).collect();
        for storage in STORAGES {
            let op = operator(dimension, &columns, storage);
            let serial = op.apply_transpose(&u);
            for workers in [1, 2, 3, 7, dimension, 2 * dimension] {
                let blocks = op.transpose_blocks(workers);
                assert!(blocks.len() <= workers.min(dimension));
                assert_eq!(blocks.first().map(|b| b.start), Some(0));
                assert_eq!(blocks.last().map(|b| b.end), Some(dimension));
                assert!(blocks.windows(2).all(|w| w[0].end == w[1].start));
                assert!(blocks.iter().all(|b| !b.is_empty()));
                let census = Census::arm(std::time::Duration::ZERO);
                assert_eq!(
                    op.apply_transpose_on(&u, &blocks),
                    serial,
                    "{storage:?}, {workers} workers"
                );
                assert_eq!(census.spawned(), blocks.len() - 1);
            }
        }
        let empty = operator(0, &[], OperatorStorage::Adaptive);
        assert!(empty.transpose_blocks(4).is_empty());
        assert!(empty
            .apply_transpose_on(&[], &empty.transpose_blocks(4))
            .is_empty());
    }

    // #1779, #1828: the forward product on a team is the serial product at every team size, and a
    // team of `b` column blocks spawns `b - 1` threads.
    #[test]
    fn test_apply_on_a_team_is_the_serial_product() {
        use crate::util::team::census::Census;
        let dimension = 37;
        let columns: Vec<Option<Vec<(usize, F)>>> = (0..dimension)
            .map(|j| match j % 4 {
                0 => None,
                1 => Some(Vec::new()),
                2 => Some(vec![((j * 5) % dimension, F::new(j as u64 + 1))]),
                _ => Some(
                    (0..dimension)
                        .filter(|k| (j + k) % 3 != 0)
                        .map(|k| (k, F::new((j * k) as u64 + 3)))
                        .collect(),
                ),
            })
            .collect();
        // Zeros among the coefficients, which the product skips.
        let v: Vec<F> = (0..dimension)
            .map(|k| F::new(if k % 5 == 0 { 0 } else { k as u64 * 11 + 2 }))
            .collect();
        for storage in STORAGES {
            let op = operator(dimension, &columns, storage);
            let serial = op.apply(&v);
            for workers in [0, 1, 2, 3, 7, dimension, 2 * dimension] {
                let census = Census::arm(std::time::Duration::ZERO);
                assert_eq!(
                    op.apply_on(&v, workers),
                    serial,
                    "{storage:?}, {workers} workers"
                );
                assert_eq!(census.spawned(), op.transpose_blocks(workers).len() - 1);
            }
        }
        let empty = operator(0, &[], OperatorStorage::Adaptive);
        assert!(empty.apply_on(&[], 4).is_empty());
    }

    // #1828: the summed forward product is the serial one in every field, wide and extension
    // fields included, so no field's representation depends on the order of the additions.
    crate::for_each_field!(
        fn forward_on_a_team_in_every_field<K>() {
            use rand::{rngs::StdRng, Rng, SeedableRng};
            let mut rng = StdRng::seed_from_u64(1828);
            let dimension = 29;
            let mut builder = OperatorBuilder::<K>::new(dimension, OperatorStorage::Adaptive);
            for j in 0..dimension {
                if j % 3 == 0 {
                    builder.push_standard(rng.gen_range(0..dimension));
                } else {
                    let rows = (0..dimension).filter(|k| (k + j) % (j % 4 + 1) == 0);
                    builder.push_reduced(rows.map(|k| (k, K::random(&mut rng))).collect());
                }
            }
            let op = builder.finish();
            let v: Vec<K> = (0..dimension).map(|_| K::random(&mut rng)).collect();
            for workers in [2, 5, dimension] {
                assert_eq!(op.apply_on(&v, workers), op.apply(&v));
            }
        }
    );

    // #1779's gate measurement: the transpose product's time per call at each team size, on
    // random Goldilocks operators shaped like the Poseidon2 R_F = 2 rows (R_P = 2: D = 2,401,
    // 0.57 million entries; R_P = 3: D = 16,807, 24.4 million). Release only; prints a table.
    //
    // cargo test --release --lib -- --ignored --nocapture transpose_team_timing
    #[test]
    #[ignore = "measurement; run in release"]
    fn transpose_team_timing() {
        use rand::{rngs::StdRng, Rng, SeedableRng};
        type G = crate::fields::Zp18446744069414584321;
        let mut rng = StdRng::seed_from_u64(1779);
        // (D, entries per reduced column); a quarter of the columns are unit vectors.
        let shapes = [
            (2_401, 60),
            (2_401, 316),
            (4_096, 488),
            (8_192, 488),
            (8_192, 977),
            (16_807, 1_936),
        ];
        let teams = [1, 2, 4, 8, 10, 14];
        println!("dimension,cells,workers,ns_per_product,speedup");
        for (dimension, per_column) in shapes {
            let mut builder = OperatorBuilder::<G>::new(dimension, OperatorStorage::Adaptive);
            for j in 0..dimension {
                if j % 4 == 0 {
                    builder.push_standard(rng.gen_range(0..dimension));
                } else {
                    let mut rows: Vec<usize> = (0..per_column)
                        .map(|_| rng.gen_range(0..dimension))
                        .collect();
                    rows.sort_unstable();
                    rows.dedup();
                    builder
                        .push_reduced(rows.into_iter().map(|k| (k, G::random(&mut rng))).collect());
                }
            }
            let op = builder.finish();
            let cells = op.stored_cells() + op.standard_columns();
            let mut u: Vec<G> = (0..dimension).map(|_| G::random(&mut rng)).collect();
            let mut serial = 0.0;
            for workers in teams {
                let blocks = op.transpose_blocks(workers);
                assert_eq!(op.apply_transpose_on(&u, &blocks), op.apply_transpose(&u));
                let reps = (400_000_000 / cells).clamp(20, 2_000);
                let mut samples = Vec::with_capacity(5);
                for _ in 0..5 {
                    let clock = std::time::Instant::now();
                    for _ in 0..reps {
                        u = op.apply_transpose_on(&u, &blocks);
                    }
                    samples.push(clock.elapsed().as_nanos() as f64 / reps as f64);
                }
                samples.sort_by(f64::total_cmp);
                let median = samples[2];
                if workers == 1 {
                    serial = median;
                }
                println!(
                    "{dimension},{cells},{},{median:.0},{:.2}",
                    blocks.len(),
                    serial / median
                );
            }
        }
    }

    // #1828's count: the certificate's forward product against the sequence's transpose product
    // on the same operator, and two ways to split the forward product over a team, per call at
    // each team size. `summed` is `apply_on`, each member scattering its column block into its
    // own buffer; `row-major` is a copy of the operator held by rows, whose transpose product is
    // the forward product, split as the sequence's is. The third split, #1779's row blocks with
    // every member walking every column, was read at 1af47d9d, the last commit that carried it. Operators shaped like Katsura-13 and -14's
    // at 2^64 - 353 (29% of the columns dense, the rest unit vectors) and Poseidon2 R_P = 2's at
    // Goldilocks. Release only; prints a table.
    //
    // cargo test --release --lib -- --ignored --nocapture forward_team_timing
    #[test]
    #[ignore = "measurement; run in release"]
    fn forward_team_timing() {
        use crate::fields::{Zp18446744069414584321, Zp18446744073709551263};
        use rand::{rngs::StdRng, Rng, SeedableRng};

        fn time(reps: usize, mut f: impl FnMut()) -> f64 {
            let mut samples: Vec<f64> = (0..5)
                .map(|_| {
                    let clock = std::time::Instant::now();
                    for _ in 0..reps {
                        f();
                    }
                    clock.elapsed().as_nanos() as f64 / reps as f64
                })
                .collect();
            samples.sort_by(f64::total_cmp);
            samples[2]
        }

        fn read<G: FiniteField>(name: &str, op: &MultiplicationOperator<G>, rng: &mut StdRng) {
            let dimension = op.dimension();
            let mut rows: Vec<Vec<(usize, G)>> = vec![Vec::new(); dimension];
            for j in 0..dimension {
                for (k, value) in op.column_entries(j) {
                    rows[k].push((j, value));
                }
            }
            let mut builder = OperatorBuilder::<G>::new(dimension, OperatorStorage::Adaptive);
            for row in rows {
                builder.push_reduced(row);
            }
            let by_rows = builder.finish();
            let cells = op.stored_cells() + op.standard_columns();
            let v: Vec<G> = (0..dimension).map(|_| G::random(&mut *rng)).collect();
            assert_eq!(by_rows.apply_transpose(&v), op.apply(&v));
            let reps = (300_000_000 / cells).clamp(10, 2_000);
            let transpose = time(reps, || drop(std::hint::black_box(op.apply_transpose(&v))));
            let forward = time(reps, || drop(std::hint::black_box(op.apply(&v))));
            println!(
                "{name},{dimension},{cells},{},{},1,{:.3},{:.3},,",
                op.stored_bytes(),
                by_rows.stored_bytes(),
                transpose / cells as f64,
                forward / cells as f64,
            );
            for workers in [2, 4, 8, 10, 14] {
                let row_blocks = by_rows.transpose_blocks(workers);
                assert_eq!(op.apply_on(&v, workers), op.apply(&v));
                let summed = time(reps, || {
                    drop(std::hint::black_box(op.apply_on(&v, workers)))
                });
                let row_major = time(reps, || {
                    drop(std::hint::black_box(
                        by_rows.apply_transpose_on(&v, &row_blocks),
                    ))
                });
                println!(
                    "{name},{dimension},{cells},,,{workers},,,{:.2},{:.2}",
                    forward / summed,
                    forward / row_major,
                );
            }
        }

        fn dense_like<G: FiniteField>(
            dimension: usize,
            rng: &mut StdRng,
        ) -> MultiplicationOperator<G> {
            let mut builder = OperatorBuilder::<G>::new(dimension, OperatorStorage::Adaptive);
            for j in 0..dimension {
                if rng.gen_range(0..100) < 29 {
                    builder
                        .push_reduced((0..dimension).map(|k| (k, G::random(&mut *rng))).collect());
                } else {
                    builder.push_standard(rng.gen_range(0..dimension));
                }
                let _ = j;
            }
            builder.finish()
        }

        let mut rng = StdRng::seed_from_u64(1828);
        println!("row,dimension,cells,bytes,row_major_bytes,workers,transpose_ns_per_cell,forward_ns_per_cell,summed_speedup,row_major_speedup");
        let k13 = dense_like::<Zp18446744073709551263>(4_096, &mut rng);
        read("katsura-13-like", &k13, &mut rng);
        let k14 = dense_like::<Zp18446744073709551263>(8_192, &mut rng);
        read("katsura-14-like", &k14, &mut rng);
        let mut builder =
            OperatorBuilder::<Zp18446744069414584321>::new(2_401, OperatorStorage::Adaptive);
        for j in 0..2_401 {
            if j % 4 == 0 {
                builder.push_standard(rng.gen_range(0..2_401));
            } else {
                let mut rows: Vec<usize> = (0..316).map(|_| rng.gen_range(0..2_401)).collect();
                rows.sort_unstable();
                rows.dedup();
                builder.push_reduced(
                    rows.into_iter()
                        .map(|k| (k, Zp18446744069414584321::random(&mut rng)))
                        .collect(),
                );
            }
        }
        read("poseidon2-rp2-like", &builder.finish(), &mut rng);
    }

    // #2154's calibration of the conversion forecast at D = 117,649: per-product time of the
    // sequence's transpose product, the certificate's forward product and an eight-vector block
    // transpose product, on Goldilocks operators shaped like the Poseidon2 R_F = 2 rows' last
    // operator (`dense` fully dense columns, every other column a unit vector). R_P = 3's real
    // operator has 1,610 dense columns at D = 16,807; the forecast's central R_P = 4 shape is
    // 10,047 at D = 117,649 (about 9.5 GB). Release only; prints CSV.
    //
    // ZB_2154_SHAPES=16807:1610,117649:10047 ZB_2154_TEAMS=1,8,16,32 \
    //   cargo test --release --lib -- --ignored --nocapture point_operator_scaling_timing
    #[test]
    #[ignore = "measurement; run in release"]
    fn point_operator_scaling_timing() {
        use rand::{rngs::StdRng, Rng, SeedableRng};
        type G = crate::fields::Zp18446744069414584321;
        const BLOCK: usize = 8;

        fn list(name: &str, default: &str) -> Vec<String> {
            std::env::var(name)
                .unwrap_or_else(|_| default.to_string())
                .split(',')
                .map(str::to_string)
                .collect()
        }
        fn median(reps: usize, mut f: impl FnMut()) -> f64 {
            f();
            let mut samples: Vec<f64> = (0..reps)
                .map(|_| {
                    let clock = std::time::Instant::now();
                    f();
                    clock.elapsed().as_nanos() as f64
                })
                .collect();
            samples.sort_by(f64::total_cmp);
            samples[reps / 2]
        }
        // Eight dot products per column against a row-major `D x 8` block: the operator is read
        // once for eight vectors, which is what a block Wiedemann sequence would do.
        fn block_range(
            op: &MultiplicationOperator<G>,
            v: &[[G; BLOCK]],
            range: std::ops::Range<usize>,
        ) {
            for column in &op.columns[range] {
                let mut acc = [G::zero(); BLOCK];
                match column {
                    Column::Standard(k) => acc = v[*k],
                    Column::Sparse(entries) => {
                        for (k, value) in entries.iter() {
                            for s in 0..BLOCK {
                                acc[s] = acc[s] + v[*k][s] * *value;
                            }
                        }
                    }
                    Column::Dense(values) => {
                        for (row, value) in v.iter().zip(values.iter()) {
                            for s in 0..BLOCK {
                                acc[s] = acc[s] + row[s] * *value;
                            }
                        }
                    }
                }
                std::hint::black_box(acc);
            }
        }

        let teams: Vec<usize> = list("ZB_2154_TEAMS", "1,8,16,32")
            .iter()
            .map(|t| t.parse().unwrap())
            .collect();
        let reps: usize = std::env::var("ZB_2154_REPS").map_or(5, |r| r.parse().unwrap());
        println!("dimension,dense_columns,cells,bytes,workers,transpose_ns,forward_ns,block8_ns");
        for shape in list("ZB_2154_SHAPES", "16807:1610") {
            let (dimension, dense) = shape.split_once(':').unwrap();
            let (dimension, dense): (usize, usize) =
                (dimension.parse().unwrap(), dense.parse().unwrap());
            let mut rng = StdRng::seed_from_u64(2154);
            let mut builder = OperatorBuilder::<G>::new(dimension, OperatorStorage::Adaptive);
            for j in 0..dimension {
                // Dense columns spread evenly, so every team block holds its share of them.
                if j * dense / dimension != (j + 1) * dense / dimension {
                    builder
                        .push_reduced((0..dimension).map(|k| (k, G::random(&mut rng))).collect());
                } else {
                    builder.push_standard(rng.gen_range(0..dimension));
                }
            }
            let op = builder.finish();
            assert_eq!(op.dense_columns(), dense);
            let cells = op.stored_cells() + op.standard_columns();
            let v: Vec<G> = (0..dimension).map(|_| G::random(&mut rng)).collect();
            let block: Vec<[G; BLOCK]> = (0..dimension)
                .map(|_| std::array::from_fn(|_| G::random(&mut rng)))
                .collect();
            for &workers in &teams {
                let blocks = op.transpose_blocks(workers);
                let transpose = median(reps, || {
                    drop(std::hint::black_box(op.apply_transpose_on(&v, &blocks)))
                });
                let forward = median(reps, || {
                    drop(std::hint::black_box(op.apply_on(&v, workers)))
                });
                let block8 = median(reps, || {
                    std::thread::scope(|scope| {
                        for range in blocks.iter().skip(1) {
                            let (op, block) = (&op, &block);
                            scope.spawn(move || block_range(op, block, range.clone()));
                        }
                        block_range(&op, &block, blocks[0].clone());
                    })
                });
                println!(
                    "{dimension},{dense},{cells},{},{},{transpose:.0},{forward:.0},{block8:.0}",
                    op.stored_bytes(),
                    blocks.len(),
                );
            }
        }
    }

    // Transposed application rejects a coordinate vector from a different space.
    #[test]
    #[should_panic(expected = "coordinate vector")]
    fn test_transpose_rejects_wrong_dimension() {
        operator(4, &mixed_columns(), OperatorStorage::Adaptive).apply_transpose(&[]);
    }
}
