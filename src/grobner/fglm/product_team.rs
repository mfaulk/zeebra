//! One set of column ranges for every Wiedemann projection and forward check (#1969).
use std::{
    ops::Range,
    sync::{mpsc, Arc},
};

use super::multiplication::MultiplicationOperator;
use crate::{fields::ConcurrentJob, util::team, FiniteField};

#[derive(Clone, Copy)]
enum Direction {
    Forward,
    Transpose,
}

struct Member<F> {
    request: mpsc::Sender<(Direction, Arc<[F]>)>,
    reply: mpsc::Receiver<Vec<F>>,
}

pub(super) struct Products<'a, F: FiniteField> {
    operator: &'a MultiplicationOperator<F>,
    workers: usize,
    blocks: Vec<Range<usize>>,
    members: Vec<Member<F>>,
}

impl<'a, F: FiniteField> Products<'a, F> {
    pub(super) fn new(operator: &'a MultiplicationOperator<F>, workers: usize) -> Self {
        Self {
            operator,
            workers,
            blocks: if workers <= 1 {
                Vec::new()
            } else {
                operator.transpose_blocks(workers)
            },
            members: Vec::new(),
        }
    }

    pub(super) fn run<R>(self, park: bool, work: impl FnOnce(&Self) -> R) -> R {
        if !park || self.blocks.len() < 2 {
            return work(&self);
        }
        F::run_concurrent(Conversion {
            products: self,
            work,
        })
        .unwrap_or_else(|job| (job.work)(&job.products))
    }

    pub(super) fn forward(&self, v: &[F]) -> Vec<F> {
        if self.members.is_empty() {
            self.operator.apply_on(v, self.workers)
        } else {
            self.dispatch(Direction::Forward, v)
        }
    }

    pub(super) fn transpose(&self, v: &[F]) -> Vec<F> {
        if self.members.is_empty() {
            self.operator.apply_transpose_on(v, &self.blocks)
        } else {
            self.dispatch(Direction::Transpose, v)
        }
    }

    fn dispatch(&self, direction: Direction, v: &[F]) -> Vec<F> {
        assert_eq!(v.len(), self.operator.dimension());
        // One shared snapshot. No borrow of a projection escapes to the parked threads.
        let input: Arc<[F]> = Arc::from(v);
        for member in &self.members {
            member
                .request
                .send((direction, input.clone()))
                .expect("product worker exited");
        }
        let mut out = part(self.operator, self.blocks[0].clone(), direction, v);
        for member in &self.members {
            let values = member.reply.recv().expect("product worker exited");
            match direction {
                Direction::Transpose => out.extend(values),
                Direction::Forward => {
                    for (slot, x) in out.iter_mut().zip(values) {
                        *slot += x;
                    }
                }
            }
        }
        out
    }
}

fn part<F: FiniteField>(
    op: &MultiplicationOperator<F>,
    range: Range<usize>,
    direction: Direction,
    v: &[F],
) -> Vec<F> {
    match direction {
        Direction::Transpose => op.transpose_range(v, range),
        Direction::Forward => {
            let mut result = vec![F::zero(); op.dimension()];
            op.scatter_range(v, range, &mut result);
            result
        }
    }
}

struct Conversion<'a, F: FiniteField, W> {
    products: Products<'a, F>,
    work: W,
}

impl<'a, F: FiniteField, R, W: FnOnce(&Products<'a, F>) -> R> ConcurrentJob<F>
    for Conversion<'a, F, W>
{
    type Output = R;

    fn run(self) -> R
    where
        F: Send + Sync,
    {
        std::thread::scope(|scope| {
            let mut products = self.products;
            let operator = products.operator;
            let mut handles = Vec::new();
            for block in &products.blocks[1..] {
                let range = block.clone();
                let (request, jobs) = mpsc::channel::<(Direction, Arc<[F]>)>();
                let (results, reply) = mpsc::channel();
                handles.push(team::spawn(scope, move || {
                    for (direction, input) in jobs {
                        let result = part(operator, range.clone(), direction, &input);
                        if results.send(result).is_err() {
                            break;
                        }
                    }
                }));
                products.members.push(Member { request, reply });
            }
            let result = (self.work)(&products);
            // Closing all request channels wakes even members awaiting their first product.
            drop(products);
            team::join_all(handles);
            result
        })
    }
}
