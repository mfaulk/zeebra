//! Pivot samples for the screen: the file format, a capture from a real run, and the replay.
//!
//! A sample is `sigf4::lane_census::SparseSample`: the 31-bit lane's sparse pivots of a run and,
//! for each sampled target row, the order it applied them in. The file holds the same, after an
//! 8-byte magic and the prime, little-endian:
//!
//! ```text
//! "ZB1572S1" p:u32  pivots:u32  { n:u32  n x varint column gap  n x u32 raw value }
//!                   rows:u32    { n:u32  n x (varint pivot, varint ordinal) }
//! ```
//!
//! A column gap is the first column, then each column less the one before it.

use rand::{rngs::StdRng, Rng, SeedableRng};
use zeebra::linalg::lane::SparsePivot31;

const MAGIC: &[u8; 8] = b"ZB1572S1";

/// A sample, as the census returns it, with its prime.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Sample {
    pub p: u32,
    pub pivots: Vec<(Vec<u32>, Vec<u32>)>,
    pub rows: Vec<Vec<(u32, u32)>>,
}

impl Sample {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = MAGIC.to_vec();
        put_u32(&mut out, self.p);
        put_u32(&mut out, self.pivots.len() as u32);
        for (columns, values) in &self.pivots {
            put_u32(&mut out, columns.len() as u32);
            let mut last = 0;
            for &c in columns {
                put_varint(&mut out, c - last);
                last = c;
            }
            for &v in values {
                put_u32(&mut out, v);
            }
        }
        put_u32(&mut out, self.rows.len() as u32);
        for row in &self.rows {
            put_u32(&mut out, row.len() as u32);
            for &(pivot, ordinal) in row {
                put_varint(&mut out, pivot);
                put_varint(&mut out, ordinal);
            }
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let mut r = Reader { bytes, at: 0 };
        if r.take(8)? != MAGIC {
            return Err("not a #1572 pivot sample".into());
        }
        let p = r.u32()?;
        let mut pivots = Vec::new();
        for _ in 0..r.u32()? {
            let n = r.u32()? as usize;
            let mut columns = Vec::with_capacity(n);
            let mut last = 0u32;
            for _ in 0..n {
                last = last
                    .checked_add(r.varint()?)
                    .ok_or("a column past u32::MAX")?;
                columns.push(last);
            }
            let values = (0..n).map(|_| r.u32()).collect::<Result<Vec<_>, _>>()?;
            if values.iter().any(|&v| v >= p) {
                return Err("a raw value not below p".into());
            }
            pivots.push((columns, values));
        }
        let mut rows = Vec::new();
        for _ in 0..r.u32()? {
            let n = r.u32()? as usize;
            let row = (0..n)
                .map(|_| Ok((r.varint()?, r.varint()?)))
                .collect::<Result<Vec<_>, String>>()?;
            if row.iter().any(|&(k, _)| k as usize >= pivots.len()) {
                return Err("a pivot index past the pivots".into());
            }
            rows.push(row);
        }
        if r.at != bytes.len() {
            return Err("trailing bytes".into());
        }
        Ok(Self { p, pivots, rows })
    }

    /// Products the sampled applications cost.
    pub fn products(&self) -> u64 {
        self.rows
            .iter()
            .flatten()
            .map(|&(k, _)| self.pivots[k as usize].0.len() as u64)
            .sum()
    }
}

fn put_u32(out: &mut Vec<u8>, x: u32) {
    out.extend_from_slice(&x.to_le_bytes());
}

fn put_varint(out: &mut Vec<u8>, mut x: u32) {
    while x >= 0x80 {
        out.push((x as u8) | 0x80);
        x >>= 7;
    }
    out.push(x as u8);
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn take(&mut self, n: usize) -> Result<&[u8], String> {
        let end = self.at.checked_add(n).filter(|&e| e <= self.bytes.len());
        let end = end.ok_or("a truncated sample")?;
        let out = &self.bytes[self.at..end];
        self.at = end;
        Ok(out)
    }

    fn u32(&mut self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    fn varint(&mut self) -> Result<u32, String> {
        let mut x = 0u64;
        for shift in (0..35).step_by(7) {
            let b = self.take(1)?[0];
            x |= u64::from(b & 0x7f) << shift;
            if b & 0x80 == 0 {
                return u32::try_from(x).map_err(|_| "a varint past u32::MAX".to_string());
            }
        }
        Err("a varint longer than five bytes".into())
    }
}

/// The families a sample can be captured from, at 2^31 - 1: `eco-N` and `katsura-N` in `N`
/// variables, the corpus's names.
#[cfg_attr(not(feature = "research-lane-census"), allow(dead_code))]
pub const FAMILIES: [&str; 6] = [
    "eco-10",
    "eco-12",
    "eco-13",
    "katsura-10",
    "katsura-11",
    "katsura-12",
];

/// One serial signature run of `family` at 2^31 - 1 with the shipping options, counted, keeping
/// the first `window` of every `every` sparse-arm applications up to `max_products` products
/// (`lane_census::Sampling`), or `None` for an unknown family. Returns the sample and the run's
/// sparse-arm products.
#[cfg(feature = "research-lane-census")]
pub fn capture(family: &str, every: u64, window: u64, max_products: u64) -> Option<(Sample, u64)> {
    use zeebra::{
        fields::Zp2147483647 as F,
        grobner::{
            benchmark_systems::{eco, katsura},
            sigf4::{
                lane_census::{finish_sampled, sample, start, Detail, Sampling},
                sig_f4_reported, SigF4Options,
            },
        },
        MonomialOrder, MultivariatePolynomial,
    };
    fn run<const N: usize>(
        system: &[MultivariatePolynomial<N, F>],
        sampling: Sampling,
    ) -> (Sample, u64) {
        start(Detail::Batches);
        sample(sampling);
        let options = (SigF4Options::default()).configured(|options| {
            options.workers = 1;
            options.parallel_cascade = false;
        });
        let (result, _) =
            sig_f4_reported(system, MonomialOrder::GradedReverseLexicographic, &options);
        let (census, sample) = finish_sampled();
        result.expect("the run completes");
        let sample = Sample {
            p: super::kernels::M31,
            pivots: sample.pivots,
            rows: sample.rows,
        };
        (sample, census.sparse.products)
    }
    let sampling = Sampling {
        every,
        window,
        max_products,
    };
    Some(match family {
        "eco-10" => run(&eco::<10, F>(), sampling),
        "eco-12" => run(&eco::<12, F>(), sampling),
        "eco-13" => run(&eco::<13, F>(), sampling),
        "katsura-10" => run(&katsura::<10, F>(), sampling),
        "katsura-11" => run(&katsura::<11, F>(), sampling),
        "katsura-12" => run(&katsura::<12, F>(), sampling),
        _ => return None,
    })
}

/// One pivot application of a replay.
#[derive(Clone, Copy, Debug)]
pub struct Application {
    pub pivot: u32,
    /// The row's applications before this one, on every arm.
    pub ordinal: u32,
    /// The negated multiplier, in `[1, p - 1]`.
    pub negated: u32,
    /// Four rows' multipliers for the band variant, `negated` first.
    pub band: [u32; 4],
    /// Whether this is the first application of a target row.
    #[cfg_attr(not(test), allow(dead_code))]
    pub row_start: bool,
}

/// A sample made ready to replay: the pivots as the engine stores them, every application in
/// order with a multiplier, and a cell row wide enough for every column.
pub struct Trace {
    pub pivots: Vec<SparsePivot31>,
    pub applications: Vec<Application>,
    pub width: usize,
    pub products: u64,
}

impl Trace {
    /// The multipliers are drawn uniformly from `[1, p - 1]` with `seed`: the step's cost does
    /// not depend on them.
    pub fn new(sample: &Sample, seed: u64) -> Self {
        let mut rng = StdRng::seed_from_u64(seed);
        let pivots: Vec<SparsePivot31> = sample
            .pivots
            .iter()
            .map(|(c, v)| SparsePivot31::new(c.clone(), v.clone()))
            .collect();
        let width = pivots
            .iter()
            .filter_map(|p| p.columns().last())
            .max()
            .map_or(1, |&c| c as usize + 1);
        let mut applications = Vec::new();
        for row in &sample.rows {
            for (k, &(pivot, ordinal)) in row.iter().enumerate() {
                let negated = rng.gen_range(1..sample.p);
                let band = [
                    negated,
                    rng.gen_range(1..sample.p),
                    rng.gen_range(1..sample.p),
                    rng.gen_range(1..sample.p),
                ];
                applications.push(Application {
                    pivot,
                    ordinal,
                    negated,
                    band,
                    row_start: k == 0,
                });
            }
        }
        Self {
            products: sample.products(),
            pivots,
            applications,
            width,
        }
    }

    /// The share of products the uncorrected step may take: those in a row's first `window`
    /// applications.
    pub fn window_share(&self, window: u32) -> f64 {
        let inside: u64 = self
            .applications
            .iter()
            .filter(|a| a.ordinal < window)
            .map(|a| self.pivots[a.pivot as usize].columns().len() as u64)
            .sum();
        inside as f64 / self.products.max(1) as f64
    }
}

/// A deterministic synthetic sample, for tests and for a run with no capture: `pivots` pivots of
/// lengths drawn from the Eco-like spread of `m37-sparse-arm-runs.md` (runs of 1 to 7 columns,
/// gaps of 1 to 40), applied in rows of `per_row`.
pub fn synthetic(p: u32, pivots: usize, rows: usize, per_row: usize, seed: u64) -> Sample {
    let mut rng = StdRng::seed_from_u64(seed);
    let width = 4096u32;
    let pivots: Vec<(Vec<u32>, Vec<u32>)> = (0..pivots)
        .map(|_| {
            let mut columns = Vec::new();
            let mut c = rng.gen_range(0..64);
            let target = rng.gen_range(1..48);
            while columns.len() < target && c < width {
                for _ in 0..rng.gen_range(1..8) {
                    if c < width && columns.len() < target {
                        columns.push(c);
                        c += 1;
                    }
                }
                c += rng.gen_range(1..40);
            }
            let values = columns.iter().map(|_| rng.gen_range(0..p)).collect();
            (columns, values)
        })
        .collect();
    let n = pivots.len() as u32;
    let rows = (0..rows)
        .map(|_| {
            (0..per_row as u32)
                .map(|k| (rng.gen_range(0..n), k))
                .collect()
        })
        .collect();
    Sample { p, pivots, rows }
}
