// One conventional F4 matrix as built, read through the engine's `BatchObserver` before
// elimination: the batch's lcm degree, the pairs that reached it, rows, columns, nonzeros, and the
// split of its columns against the lcm degree. A batch selected at degree `d` can be a
// degree-`(d - 1)` reduction under a few degree-`d` pivot columns (#2431 §3.5), which only the split
// can tell apart; on a homogeneous input every column of a round has the round's degree, and the
// split says so. Shared by `solving_degree_bounds` (#2431) and `homogeneous_mq_counts` (#2425).

use zeebra::{
    grobner::{
        f4::{macaulay::MacaulayMatrix, BatchObserver, MonicBasis},
        CriticalPair,
    },
    util::Json,
    FiniteField,
};

pub struct Batch {
    pub degree: u64,
    pub pairs: usize,
    pub rows: usize,
    pub columns: usize,
    pub columns_at_degree: usize,
    pub columns_above_degree: usize,
    pub nonzeros: usize,
}

#[derive(Default)]
pub struct Matrices {
    pub batches: Vec<Batch>,
}

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Matrices {
    fn batch(&mut self, _basis: &MonicBasis<N, F>, pairs: &[CriticalPair<N>]) {
        self.batches.push(Batch {
            degree: pairs.iter().map(|p| p.degree).max().unwrap_or(0),
            pairs: pairs.len(),
            rows: 0,
            columns: 0,
            columns_at_degree: 0,
            columns_above_degree: 0,
            nonzeros: 0,
        });
    }

    fn matrix(&mut self, matrix: &MacaulayMatrix<N, F>) {
        if let Some(batch) = self.batches.last_mut() {
            batch.rows = matrix.num_rows();
            batch.columns = matrix.num_columns();
            batch.nonzeros = matrix.nonzeros();
            for column in matrix.columns() {
                let degree = column.degree();
                if degree == batch.degree {
                    batch.columns_at_degree += 1;
                } else if degree > batch.degree {
                    batch.columns_above_degree += 1;
                }
            }
        }
    }
}

/// The batches as JSON, one object a matrix.
pub fn batches_json(matrices: &Matrices) -> Json {
    Json::Array(
        matrices
            .batches
            .iter()
            .map(|b| {
                Json::object([
                    ("degree", Json::int(b.degree)),
                    ("pairs", Json::size(b.pairs)),
                    ("rows", Json::size(b.rows)),
                    ("columns", Json::size(b.columns)),
                    ("columns_at_degree", Json::size(b.columns_at_degree)),
                    ("columns_above_degree", Json::size(b.columns_above_degree)),
                    ("nonzeros", Json::size(b.nonzeros)),
                ])
            })
            .collect(),
    )
}
