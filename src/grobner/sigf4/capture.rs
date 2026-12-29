//! Diagnostic snapshots at the claim boundary, before promotion or fallback (#1952).
//! Only grevlex, ordinary (non-shared) small and 31-bit lane rows are supported.
//! Capture adds allocations outside the solver's live budget. Use on trusted local inputs.

use super::{
    claim::{Claim, Kind, Report},
    engine::{ReducerBlock, NONE},
    signature::Signature,
};
use crate::{
    linalg::{
        dispatch::LaneOptions,
        lane::{Lane, LaneRow},
    },
    FiniteField, Monomial, MonomialOrder,
};
use serde::{Deserialize, Serialize};
use std::time::Duration;

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// One-based elimination batches. A selected batch that never reaches a supported
/// claim kernel produces no snapshot.
pub trait CaptureSink {
    fn select(&self, batch: usize) -> bool;
    fn save(&mut self, snapshot: Snapshot);
}

/// Shifted signature and sparse row in increasing column order.
#[derive(Debug, Serialize, Deserialize)]
pub struct Row {
    pub exponents: Vec<u32>,
    pub index: u32,
    pub entries: Vec<(u32, u32)>,
}

/// One final row, including the zero and singular cases.
#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Answer {
    /// Zero, singular and element are encoded as 0, 1 and 2.
    pub kind: u8,
    pub entries: Vec<(u32, u32)>,
}

/// Version 1 uses canonical coefficients and columns in kernel order.
#[derive(Debug, Serialize, Deserialize)]
pub struct Snapshot {
    pub batch: usize,
    pub workers: usize,
    pub band: bool,
    pub modulus: u64,
    pub cell_bytes: usize,
    pub columns: Vec<Vec<u32>>,
    pub reducers: Vec<Row>,
    pub targets: Vec<Row>,
    pub answers: Vec<Answer>,
    pub products: u64,
    pub elapsed: Duration,
}

fn encode<F>(lane: &Lane<F>, row: &[(u32, F)]) -> Vec<(u32, u32)> {
    row.iter()
        .map(|(c, x)| (*c, lane.canonical(x) as u32))
        .collect()
}

fn answers<F: FiniteField>(lane: &Lane<F>, report: &Report<F>) -> Vec<Answer> {
    report
        .outcomes
        .iter()
        .map(|o| Answer {
            kind: match o.kind {
                Kind::Zero => 0,
                Kind::Singular => 1,
                Kind::Element => 2,
            },
            entries: match &o.lane {
                Some(row) => encode(lane, &row.to_field(lane)),
                None => encode(lane, &o.row),
            },
        })
        .collect()
}

/// Leading column of each nonzero result row, in target order.
pub fn pivots_of(answers: &[Answer]) -> Vec<u32> {
    answers
        .iter()
        .filter_map(|a| a.entries.first().map(|&(c, _)| c))
        .collect()
}

/// A verified replay: the clocks of the sampled passes and the rows the last pass produced.
#[derive(Debug)]
pub struct Replayed {
    /// The verification pass's clock: the one pass that meets the rows cold, as the engine does
    /// (#2171).
    pub first: Duration,
    pub samples: Vec<Duration>,
    pub answers: Vec<Answer>,
}

/// What one pass over a batch addresses, counted from the snapshot by reducing each target in
/// turn (#2171). It is a count of the rows the kernel's loops name, not measured memory traffic.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stream {
    /// Pivot rows applied: reducers, and elements found earlier in the batch.
    pub applications: u64,
    /// Nonzero coefficient products, which equals [`Snapshot::products`].
    pub products: u64,
    /// Bytes of the applied pivots as the lane stores them: columns and values for a sparse
    /// pivot, the whole span for a dense one.
    pub pivot_bytes: u64,
    /// Accumulator cells those applications address: one per stored value, so a dense pivot's
    /// zeros count.
    pub cells: u64,
}

type Target<const N: usize, F> = (Signature<N>, Vec<(u32, F)>);

#[allow(clippy::too_many_arguments)]
pub(super) fn record<const N: usize, F: FiniteField>(
    sink: &mut dyn CaptureSink,
    batch: usize,
    workers: usize,
    band: bool,
    block: &ReducerBlock<'_, N, F>,
    targets: &[Target<N, F>],
    columns: &[Monomial<N>],
    report: &Report<F>,
) {
    let Some((lane, _)) = &block.lane else { return };
    if block.order != ORDER || lane.modulus() > i32::MAX as u64 {
        return;
    }
    let row = |s: Signature<N>, entries: &[(u32, F)]| Row {
        exponents: s.mono.exponents().to_vec(),
        index: s.index,
        entries: encode(lane, entries),
    };
    sink.save(Snapshot {
        batch,
        workers,
        band,
        modulus: lane.modulus(),
        cell_bytes: lane.cell_bytes(),
        columns: columns.iter().map(|m| m.exponents().to_vec()).collect(),
        reducers: block
            .sigs
            .iter()
            .enumerate()
            .map(|(i, s)| row(*s, &block.reducer_entries(i)))
            .collect(),
        targets: targets.iter().map(|(s, r)| row(*s, r)).collect(),
        answers: answers(lane, report),
        products: report.outcomes.iter().map(|o| o.products).sum(),
        elapsed: report.phase_a + report.cascade,
    });
}

impl Snapshot {
    /// Leading columns of the captured result rows.
    pub fn pivots(&self) -> Vec<u32> {
        pivots_of(&self.answers)
    }

    /// Check pivots, then every outcome, before collecting kernel clocks. With `single_row`,
    /// disable the band sweep on the same data for a paired comparison.
    pub fn replay<const N: usize, F: FiniteField>(
        &self,
        single_row: bool,
        repeats: usize,
    ) -> Result<Replayed, &'static str> {
        let lane = LaneOptions::new(true, true, false)
            .select::<F>()
            .ok_or("unsupported field")?;
        let ncols = self.columns.len();
        if lane.modulus() != self.modulus
            || lane.cell_bytes() != self.cell_bytes
            || (self.band && !lane.bands())
            || self.workers == 0
            || self.targets.is_empty()
            || self.columns.iter().any(|c| c.len() != N)
        {
            return Err("incompatible kernel or column map");
        }
        let decode = |row: &Row| -> Result<Target<N, F>, &'static str> {
            if row.exponents.len() != N
                || row.entries.is_empty()
                || row.entries.windows(2).any(|w| w[0].0 >= w[1].0)
                || row
                    .entries
                    .iter()
                    .any(|&(c, v)| c as usize >= ncols || v == 0 || u64::from(v) >= self.modulus)
            {
                return Err("invalid signature or sparse entries");
            }
            Ok((
                Signature::new(Monomial::new(&row.exponents), row.index),
                row.entries
                    .iter()
                    .map(|&(c, v)| (c, F::new(u64::from(v))))
                    .collect(),
            ))
        };
        let targets = self
            .targets
            .iter()
            .map(decode)
            .collect::<Result<Vec<_>, _>>()?;
        let mut sigs = Vec::new();
        let mut rows = Vec::new();
        let mut at = vec![NONE; ncols];
        for r in &self.reducers {
            let (sig, row) = decode(r)?;
            let slot = &mut at[row[0].0 as usize];
            if *slot != NONE || row[0].1 != F::ONE {
                return Err("invalid pivot");
            }
            *slot = rows.len() as u32;
            sigs.push(sig);
            rows.push(LaneRow::from_monic(&lane, lane.kernel(), &row));
        }
        let block = ReducerBlock {
            order: ORDER,
            rows: &[],
            shared: &[],
            sigs: &sigs,
            at: &at,
            ncols,
            scan: false,
            lane: Some((lane, &rows)),
            field_copies: false,
            charged_cell: self.cell_bytes,
            wide: None,
        };
        let mut first = Duration::ZERO;
        let mut samples = Vec::new();
        let mut last = Vec::new();
        for i in 0..=repeats {
            let job = Claim {
                block: &block,
                targets: &targets,
                workers: self.workers,
                check: false,
                deadline: None,
                live_limit: None,
                watch: None,
                fixed_bytes: 0,
                band: self.band && !single_row,
                band_rows: crate::linalg::lane::BAND_ROWS,
                promote: None,
                promote_capacity: 0,
                record_applied: false,
                #[cfg(test)]
                adversary: None,
            };
            let report = match F::run_concurrent(job) {
                Ok(done) => done,
                Err(job) => job.serial(),
            }
            .map_err(|_| "claim stopped")?;
            let got = answers(&lane, &report);
            if pivots_of(&got) != self.pivots() {
                return Err("pivots differ");
            }
            if got != self.answers {
                return Err("reduced rows differ");
            }
            if report.outcomes.iter().map(|o| o.products).sum::<u64>() != self.products {
                return Err("product count differs");
            }
            if i == 0 {
                first = report.phase_a + report.cascade;
            } else {
                samples.push(report.phase_a + report.cascade)
            }
            last = got;
        }
        Ok(Replayed {
            first,
            samples,
            answers: last,
        })
    }

    /// Count what a pass addresses ([`Stream`]): each target is reduced in signature order by
    /// the reducers its signature admits and by the elements found before it, as the kernel's
    /// answer requires. Fails unless the rows and the product total it reaches are the captured
    /// ones, so a count is never reported for a reduction the kernel did not do.
    pub fn stream<const N: usize, F: FiniteField>(&self) -> Result<Stream, &'static str> {
        let lane = LaneOptions::new(true, true, false)
            .select::<F>()
            .ok_or("unsupported field")?;
        let ncols = self.columns.len();
        if lane.modulus() != self.modulus || lane.cell_bytes() != self.cell_bytes {
            return Err("incompatible kernel or column map");
        }
        let decode = |row: &Row| -> Result<Target<N, F>, &'static str> {
            if row.exponents.len() != N
                || row.entries.is_empty()
                || row.entries.iter().any(|&(c, _)| c as usize >= ncols)
            {
                return Err("invalid signature or sparse entries");
            }
            Ok((
                Signature::new(Monomial::new(&row.exponents), row.index),
                row.entries
                    .iter()
                    .map(|&(c, v)| (c, F::new(u64::from(v))))
                    .collect(),
            ))
        };
        let reducers = self
            .reducers
            .iter()
            .map(decode)
            .collect::<Result<Vec<_>, _>>()?;
        let sigs: Vec<_> = reducers.iter().map(|r| r.0).collect();
        let mut at = vec![NONE; ncols];
        for (i, (_, row)) in reducers.iter().enumerate() {
            at[row[0].0 as usize] = i as u32;
        }
        let block = ReducerBlock::<N, F> {
            order: ORDER,
            rows: &[],
            shared: &[],
            sigs: &sigs,
            at: &at,
            ncols,
            scan: false,
            lane: None,
            field_copies: false,
            charged_cell: self.cell_bytes,
            wide: None,
        };
        // A stored value is half a cell wide in both narrow lanes.
        let value = self.cell_bytes / 2;
        let cost = |row: &[(u32, F)]| {
            let stored = LaneRow::from_monic(&lane, lane.kernel(), row);
            let bytes = stored.bytes();
            let index = if stored.is_sparse() {
                size_of::<u32>()
            } else {
                0
            };
            (bytes as u64, (bytes / (value + index)) as u64)
        };
        let reducer_cost: Vec<_> = reducers.iter().map(|(_, row)| cost(row)).collect();
        let mut elements: Vec<Vec<(u32, F)>> = Vec::new();
        let mut element_cost: Vec<(u64, u64)> = Vec::new();
        let mut element_at = vec![NONE; ncols];
        let mut out = Stream::default();
        let mut cells = vec![F::ZERO; ncols];
        for (target, answer) in self.targets.iter().zip(&self.answers) {
            let (t, entries) = decode(target)?;
            for &(c, v) in &entries {
                cells[c as usize] = v;
            }
            let mut row = Vec::new();
            for c in entries[0].0 as usize..ncols {
                let v = cells[c];
                if v == F::ZERO {
                    continue;
                }
                let (pivot, (bytes, addressed)) = if block.admits(c, &t) {
                    let r = at[c] as usize;
                    (reducers[r].1.as_slice(), reducer_cost[r])
                } else if element_at[c] != NONE {
                    let e = element_at[c] as usize;
                    (elements[e].as_slice(), element_cost[e])
                } else {
                    row.push((c as u32, v));
                    cells[c] = F::ZERO;
                    continue;
                };
                for &(k, x) in &pivot[1..] {
                    cells[k as usize] -= v * x;
                }
                cells[c] = F::ZERO;
                out.applications += 1;
                out.products += pivot.len() as u64 - 1;
                out.pivot_bytes += bytes;
                out.cells += addressed;
            }
            let kind = block.classify(&t, &row);
            if kind == Kind::Element {
                let inverse = row[0].1.inverse();
                for (_, v) in &mut row {
                    *v *= inverse;
                }
            }
            let got = Answer {
                kind: match kind {
                    Kind::Zero => 0,
                    Kind::Singular => 1,
                    Kind::Element => 2,
                },
                entries: encode(&lane, &row),
            };
            if got != *answer {
                return Err("reduced rows differ");
            }
            if kind == Kind::Element {
                element_at[row[0].0 as usize] = elements.len() as u32;
                element_cost.push(cost(&row));
                elements.push(row);
            }
        }
        Ok(out)
    }
}
