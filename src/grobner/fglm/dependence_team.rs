//! The classical walk's dependence stage on one team for the whole conversion (#1779, #1845).
//!
//! # The two-phase reduction
//! [`IncrementalSpan::reduce_in_place`]'s forward pass interleaves two things. Row `j`'s multiple
//! is the residue's entry at row `j`'s pivot once rows `0..j` have been subtracted, so the
//! multiples are a forward substitution over the pivot columns: `r (r - 1) / 2` cells at rank
//! `r`, each depending on the one before. Everything else is `residue -= sum_j m_j row_j` and
//! `combination += sum_j m_j combination_j`, two matrix-vector products whose output cells do
//! not depend on one another. So the team form computes the multiples first and then splits the
//! cells of the two products into contiguous blocks of about equal work. Each cell accumulates
//! the same terms in the same row order as the forward pass, so the registers, the verdict and
//! the row operations are the same at every team size.
//!
//! The multiples are extra work the forward pass does not do, about a third of it again. So the
//! substitution is cut into panels of consecutive rows: a panel's own triangle is solved on the
//! calling thread, and its rows are then subtracted from every later multiple at once, which is
//! again a product with independent output cells and goes to the team.
//!
//! # One team
//! A candidate is therefore up to nine jobs: the operator application, up to seven panels and
//! the update. Spawning a team for each was 5,744 teams and 38,161 threads on Katsura-12 at
//! eight workers (`docs/research/m43-v-dependence-crew.md`), so the stage runs on a [`Crew`]
//! spawned once. The span, the accepted vectors and the candidate live in the crew's state, where
//! the calling thread writes them between jobs.
//!
//! A job whose cells are fewer than 100,000 stays on the calling thread, and a reduction against
//! rows that hold fewer keeps the forward pass.

use std::ops::Range;

use super::{
    crew::{with_crew, Board, Crew},
    incremental_span::IncrementalSpan,
    multiplication::MultiplicationOperator,
    wiedemann::product_workers,
};
use crate::{fields::ConcurrentJob, FiniteField};

/// What the crew's members are to compute, each for its own index.
enum Job {
    Idle,
    /// Operator `variable` applied to the accepted vector at `accepted`.
    Product {
        variable: usize,
        accepted: usize,
    },
    /// The rows of `panel` subtracted from the later multiples, in `blocks` blocks.
    Trailing {
        panel: Range<usize>,
        blocks: usize,
    },
    /// The residue and the combination from the final multiples.
    Update,
}

/// One member's share of a [`Job`].
pub(super) enum Part<F> {
    Product(Vec<F>),
    Trailing(Vec<F>),
    Update(Vec<F>, Vec<F>),
}

/// Everything the stage's jobs read.
pub(super) struct TeamState<F: FiniteField> {
    span: IncrementalSpan<F>,
    /// The quotient vectors of the accepted monomials, in the order they were accepted.
    accepted: Vec<Vec<F>>,
    /// The candidate under reduction.
    vector: Vec<F>,
    job: Job,
    /// Each operator's column blocks, one a member; empty where the product stays on the caller.
    /// Cut once: cutting them walks every column (#1864).
    product_blocks: Vec<Vec<Range<usize>>>,
    update_blocks: Vec<(Range<usize>, Range<usize>)>,
}

impl<F: FiniteField> TeamState<F> {
    fn new(operators: &[&MultiplicationOperator<F>], dimension: usize, size: usize) -> Self {
        let product_blocks = operators
            .iter()
            .map(|operator| {
                let members = product_workers(size, operator_cells(operator));
                if members > 1 {
                    operator.transpose_blocks(members)
                } else {
                    Vec::new()
                }
            })
            .collect();
        Self {
            span: IncrementalSpan::new(dimension),
            accepted: Vec::new(),
            vector: Vec::new(),
            job: Job::Idle,
            product_blocks,
            update_blocks: Vec::new(),
        }
    }

    fn part(&self, operators: &[&MultiplicationOperator<F>], index: usize) -> Part<F> {
        match &self.job {
            Job::Idle => unreachable!("a crew is run only on a posted job"),
            Job::Product { variable, accepted } => {
                let operator = operators[*variable];
                let mut part = vec![F::zero(); operator.dimension()];
                operator.scatter_range(
                    &self.accepted[*accepted],
                    self.product_blocks[*variable][index].clone(),
                    &mut part,
                );
                Part::Product(part)
            }
            Job::Trailing { panel, blocks } => {
                Part::Trailing(self.span.trailing_block(panel.clone(), index, *blocks))
            }
            Job::Update => {
                let (residue, combination) = self
                    .span
                    .update_block(&self.vector, &self.update_blocks[index]);
                Part::Update(residue, combination)
            }
        }
    }
}

/// The cells one application of `operator` touches, as the scalar sequence counts them.
fn operator_cells<F: FiniteField>(operator: &MultiplicationOperator<F>) -> usize {
    operator.stored_cells() + operator.standard_columns()
}

/// The dependence stage of one conversion, on a crew.
pub(super) struct TeamStage<'a, F: FiniteField> {
    crew: &'a Crew<'a, TeamState<F>, Part<F>>,
    operators: &'a [&'a MultiplicationOperator<F>],
}

impl<F: FiniteField> TeamStage<'_, F> {
    /// Takes `vector` as the candidate.
    pub(super) fn load(&mut self, vector: Vec<F>) {
        self.crew.write().state.vector = vector;
    }

    /// Takes operator `variable` applied to the accepted vector at `accepted` as the candidate.
    /// The product is the serial one at every team size: a member scatters its own block of
    /// columns into a buffer and the buffers are summed in block order.
    pub(super) fn multiply(&mut self, variable: usize, accepted: usize) {
        let mut post = self.crew.write();
        let blocks = post.state.product_blocks[variable].len();
        if blocks <= 1 {
            post.state.vector = self.operators[variable].apply(&post.state.accepted[accepted]);
            return;
        }
        post.state.job = Job::Product { variable, accepted };
        let mut parts = self.crew.run(post, blocks).into_iter().map(|part| {
            let Part::Product(part) = part else {
                unreachable!("a product job returns products")
            };
            part
        });
        let mut product = parts.next().expect("two or more blocks");
        for part in parts {
            for (slot, value) in product.iter_mut().zip(part) {
                *slot += value;
            }
        }
        self.crew.write().state.vector = product;
    }

    /// Reduces the candidate against the accepted vectors: `true` if it lies in their span.
    /// Leaves the span's registers as [`IncrementalSpan::reduce_in_place`] leaves them.
    pub(super) fn reduce(&mut self) -> bool {
        let crew = self.crew;
        let mut post = crew.write();
        let members = product_workers(crew.size(), post.state.span.cells());
        if members <= 1 {
            let state = &mut post.state;
            return state.span.reduce_in_place(&state.vector);
        }

        let state = &mut post.state;
        state.span.begin_multiples(&state.vector);
        let rank = state.span.accepted();
        let panels = state.span.panels();
        for panel in 0..panels {
            let rows = post.state.span.panel(panel, panels);
            post.state.span.solve_panel(rows.clone());
            if rows.end == rank {
                break;
            }
            // The panel's multiples are final, so the later ones can take all of its rows now.
            let trailing = rank - rows.end;
            let blocks = product_workers(members, rows.len() * trailing).clamp(1, trailing);
            if blocks == 1 {
                let part = post.state.span.trailing_block(rows.clone(), 0, 1);
                post.state.span.store_trailing(rows.end, [part]);
                continue;
            }
            post.state.job = Job::Trailing {
                panel: rows.clone(),
                blocks,
            };
            let parts = crew.run(post, blocks).into_iter().map(|part| {
                let Part::Trailing(part) = part else {
                    unreachable!("a trailing job returns multiples")
                };
                part
            });
            post = crew.write();
            post.state.span.store_trailing(rows.end, parts);
        }

        post.state.update_blocks = post.state.span.update_blocks(members);
        let blocks = post.state.update_blocks.len();
        post.state.job = Job::Update;
        let parts = crew.run(post, blocks).into_iter().map(|part| {
            let Part::Update(residue, combination) = part else {
                unreachable!("an update job returns the registers")
            };
            (residue, combination)
        });
        crew.write().state.span.store_update(parts)
    }

    /// Accepts the candidate the last [`Self::reduce`] found independent.
    pub(super) fn accept(&mut self) {
        let mut post = self.crew.write();
        let state = &mut post.state;
        state.span.insert_scratch();
        let vector = std::mem::take(&mut state.vector);
        state.accepted.push(vector);
    }

    /// Reads the span between jobs: the last reduction's coefficients, the row operations.
    pub(super) fn with_span<T>(&self, read: impl FnOnce(&IncrementalSpan<F>) -> T) -> T {
        read(&self.crew.write().state.span)
    }
}

/// Runs `walk` with the dependence stage of a `dimension`-dimensional quotient on a team of up
/// to `workers`, or with `None` where the stage keeps the serial walk: at one worker, on a
/// quotient too small for any of its products to pass the gate, and over a field that cannot
/// prove `Send + Sync`.
pub(super) fn on_team<F: FiniteField, T>(
    operators: &[&MultiplicationOperator<F>],
    dimension: usize,
    workers: usize,
    walk: impl FnOnce(Option<&mut TeamStage<'_, F>>) -> T,
) -> T {
    // The largest job the stage can post: a reduction at full rank, or the densest operator.
    let cells = operators
        .iter()
        .map(|operator| operator_cells(operator))
        .max()
        .unwrap_or(0)
        .max(IncrementalSpan::<F>::cells_at_full_rank(dimension).unwrap_or(usize::MAX));
    let size = if workers > 1 {
        product_workers(workers, cells)
    } else {
        1
    };
    if size <= 1 {
        return walk(None);
    }
    let board = Board::new(TeamState::new(operators, dimension, size));
    let job = CrewJob {
        board: &board,
        operators,
        size,
        walk,
    };
    match F::run_concurrent(job) {
        Ok(outcome) => outcome,
        Err(job) => (job.walk)(None),
    }
}

/// The whole walk as one job, so that the crew is spawned where `F` is known to cross threads.
struct CrewJob<'a, F: FiniteField, W> {
    board: &'a Board<TeamState<F>>,
    operators: &'a [&'a MultiplicationOperator<F>],
    size: usize,
    walk: W,
}

impl<F, T, W> ConcurrentJob<F> for CrewJob<'_, F, W>
where
    F: FiniteField,
    W: FnOnce(Option<&mut TeamStage<'_, F>>) -> T,
{
    type Output = T;

    fn run(self) -> T
    where
        F: Send + Sync,
    {
        let operators = self.operators;
        with_crew(
            self.board,
            self.size,
            |state: &TeamState<F>, index| state.part(operators, index),
            |crew| (self.walk)(Some(&mut TeamStage { crew, operators })),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::on_team;
    use crate::{
        fields::Zp2147483647,
        grobner::{
            f4::options::available_parallelism,
            fglm::{incremental_span::IncrementalSpan, wiedemann::CellsPerWorker},
        },
        util::team::census::Census,
        FiniteField, Zero,
    };
    use rand::{rngs::StdRng, Rng, SeedableRng};

    type F = Zp2147483647;

    // #1779, #1845: reductions on a crew leave what the serial span leaves, vector by vector and
    // counter by counter, with pivots out of order, zero multiples and dependences, on threads
    // spawned once for all of them.
    #[test]
    fn test_reductions_on_one_crew_are_the_serial_reductions() {
        const D: usize = 41;
        let mut rng = StdRng::seed_from_u64(1779);
        let mut vectors: Vec<Vec<F>> = Vec::new();
        for i in 0..70 {
            let mut v: Vec<F> = (0..D).map(|_| F::random(&mut rng)).collect();
            match i % 4 {
                // A late pivot before earlier ones.
                0 => v[..(i * 7) % 23].fill(F::zero()),
                // Sparse, so some multiples are zero.
                1 => (0..D)
                    .filter(|k| k % 3 != i % 3)
                    .for_each(|k| v[k] = F::zero()),
                // A combination of what came before: dependent once the rank allows.
                2 if i > 8 => {
                    let (a, b) = (rng.gen_range(0..i), rng.gen_range(0..i));
                    v = (0..D)
                        .map(|k| F::new(3) * vectors[a][k] + F::new(5) * vectors[b][k])
                        .collect();
                }
                _ => {}
            }
            vectors.push(v);
        }

        let _gate = CellsPerWorker::set(1);
        for workers in [2, 3, 8, 16] {
            let census = Census::arm(std::time::Duration::ZERO);
            let mut serial = IncrementalSpan::new(D);
            let on_a_team = on_team(&[], D, workers, |team| {
                let Some(team) = team else { return false };
                let mut dependences = 0;
                for v in &vectors {
                    let expected = serial.reduce_in_place(v);
                    team.load(v.clone());
                    assert_eq!(team.reduce(), expected, "{workers} workers");
                    team.with_span(|span| {
                        assert_eq!(span.scratch_combination(), serial.scratch_combination());
                    });
                    if expected {
                        dependences += 1;
                    } else {
                        serial.insert_scratch();
                        team.accept();
                    }
                    team.with_span(|span| {
                        assert_eq!(span.row_operations(), serial.row_operations());
                        assert_eq!(span.stored_cells(), serial.stored_cells());
                    });
                }
                assert_eq!(serial.accepted(), D);
                assert!(dependences > 0);
                true
            });
            assert_eq!(on_a_team, available_parallelism() > 1);
            let members = workers.min(available_parallelism());
            assert_eq!(census.spawned(), members - 1, "{workers} workers");
        }
    }

    // #1779: at the shipped gate a quotient this small gets no team, and neither does one worker.
    #[test]
    fn test_a_small_quotient_and_one_worker_get_no_team() {
        let census = Census::arm(std::time::Duration::ZERO);
        assert!(on_team::<F, _>(&[], 3, 16, |team| team.is_none()));
        let _gate = CellsPerWorker::set(1);
        assert!(on_team::<F, _>(&[], 41, 1, |team| team.is_none()));
        assert_eq!(census.spawned(), 0);
    }
}
