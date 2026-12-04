//! #1572, M38 package S step 1: a standalone screen of the 31-bit lane's sparse-arm step.
//!
//! ```text
//! sparse_arm_screen [--families eco-13,katsura-12] [--samples A.sample,B.sample] [--synthetic]
//!                   [--products N] [--window W] [--dump DIR] [--rounds R] [--sample-ms MS] [--seed S]
//!                   [--band-offsets 0,16]
//! ```
//!
//! Replays the sparse arm's pivot applications, as sampled from real runs at 2^31 - 1, through
//! each variant of `kernels` and reports nanoseconds per entry and the ratio to the shipped loop
//! and to the control. `--families` captures the samples from serial signature runs (needs
//! `--features research-lane-census`; `--products` is the products to keep per family, default
//! 4,000,000, in runs of `--window` consecutive applications, default 64); `--samples` reads them from files (`research/1572-sparse-arm-screen/`), and
//! `--synthetic` uses a generated one. `--dump DIR` writes each captured sample to
//! `DIR/<family>.sample` and exits without timing.
//!
//! Timing: each round times every variant once, in an order rotated one place per round, each
//! over whole replays of the sample (at least `--sample-ms`, default 50) on a cell row restored
//! before it. A variant's ratio is the median over rounds of the round's shipped time over its
//! own, so 1.30 is 1.30x faster. The go rule of `docs/MILESTONE-SPARSE-LANE.md` §6 is printed:
//! a variant earns a build at 1.25x per entry or more against the shipped loop on every family
//! read, two at least, with the control within 1.03x of the shipped loop on each.
//!
//! `--band-offsets` (#1606) adds a `grobx-band@B` variant per offset `B` (0, 8, 16 or 24): the band
//! step on cells whose first byte sits `B` bytes past a 32-byte boundary, timed in the same
//! rotation. `grobx-band` itself runs where the allocator put its cells, and each read reports
//! that address modulo 64 as `band_address_mod64`.
//!
//! The last stdout line is one JSON object with every figure; the table goes to stderr. A Mac
//! read is a direction only: the question is an x86 instruction sequence on the bench host.
mod kernels;
mod sample;

use std::{hint::black_box, time::Instant};

use kernels::Field31;
use sample::{Sample, Trace};

/// The go rule's per-entry speedup and the control's tolerance (§6, "S's step 1").
const GO_RATIO: f64 = 1.25;
const CONTROL_TOLERANCE: f64 = 1.03;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Variant {
    Shipped,
    Control,
    Tight,
    Uncorrected,
    Fold,
    #[cfg(target_arch = "x86_64")]
    Gather(kernels::Avx2),
    Grobx,
    GrobxBand,
    /// #1606: the band on cells placed this many bytes past a 32-byte boundary.
    GrobxBandAt(u8),
}

/// A replay's working rows: one row of cells, the band variant's four interleaved rows, and
/// the same rows at each placement `--band-offsets` names.
struct Cells {
    row: Vec<u64>,
    band: Vec<[i64; 4]>,
    placed: Vec<Placed>,
}

/// Band cells whose first byte sits `offset` bytes past a 32-byte boundary.
struct Placed {
    offset: u8,
    buffer: Vec<i64>,
    start: usize,
    width: usize,
}

impl Placed {
    fn new(offset: u8, width: usize) -> Self {
        let buffer = vec![0i64; 4 * width + 4];
        let base = buffer.as_ptr() as usize;
        let start = (0..4)
            .find(|k| (base + 8 * k) % 32 == usize::from(offset))
            .expect("an 8-byte step reaches every multiple of 8 modulo 32");
        Self {
            offset,
            buffer,
            start,
            width,
        }
    }

    fn cells(&mut self) -> &mut [[i64; 4]] {
        let (cells, _) = self.buffer[self.start..self.start + 4 * self.width].as_chunks_mut::<4>();
        cells
    }
}

impl Variant {
    fn name(self) -> &'static str {
        match self {
            Variant::Shipped => "shipped",
            Variant::Control => "control",
            Variant::Tight => "tight",
            Variant::Uncorrected => "uncorrected",
            Variant::Fold => "fold",
            #[cfg(target_arch = "x86_64")]
            Variant::Gather(_) => "gather",
            Variant::Grobx => "grobx",
            Variant::GrobxBand => "grobx-band",
            Variant::GrobxBandAt(0) => "grobx-band@0",
            Variant::GrobxBandAt(8) => "grobx-band@8",
            Variant::GrobxBandAt(16) => "grobx-band@16",
            Variant::GrobxBandAt(_) => "grobx-band@24",
        }
    }

    /// Products one pivot entry costs: four for the band, which reduces four rows at once.
    fn lanes(self) -> u64 {
        if matches!(self, Variant::GrobxBand | Variant::GrobxBandAt(_)) {
            4
        } else {
            1
        }
    }

    /// Whether the go rule reads it: the band is a different traversal order, not a step
    /// `apply` could take, so it is priced per product and reported beside the rule.
    fn screened(self) -> bool {
        !matches!(
            self,
            Variant::Shipped | Variant::Control | Variant::GrobxBand | Variant::GrobxBandAt(_)
        )
    }

    /// Every variant this CPU and prime can run, the shipped loop first, then the band at each
    /// of `offsets`.
    fn all(p: u32, offsets: &[u8]) -> Vec<Variant> {
        let mut out = vec![
            Variant::Shipped,
            Variant::Control,
            Variant::Tight,
            Variant::Uncorrected,
        ];
        if p == kernels::M31 {
            out.push(Variant::Fold);
        }
        #[cfg(target_arch = "x86_64")]
        if let Some(token) = kernels::Avx2::detect() {
            out.push(Variant::Gather(token));
        }
        out.push(Variant::Grobx);
        out.push(Variant::GrobxBand);
        out.extend(offsets.iter().map(|&b| Variant::GrobxBandAt(b)));
        out
    }

    /// Every application of `trace` through this variant. Cells start at raw residues, which
    /// every variant's invariant admits (`grobx` keeps `[0, p^2)`).
    fn replay(self, cells: &mut Cells, trace: &Trace, f: &Field31) {
        if let Variant::GrobxBandAt(offset) = self {
            let placed = cells.placed.iter_mut().find(|p| p.offset == offset);
            return replay_band(placed.expect("a placement per offset").cells(), trace, f);
        }
        let band = &mut cells.band;
        let cells = cells.row.as_mut_slice();
        match self {
            Variant::Shipped => {
                replay(cells, trace, |c, p, a| kernels::shipped(c, p, a.negated, f))
            }
            Variant::Control => {
                replay(cells, trace, |c, p, a| kernels::control(c, p, a.negated, f))
            }
            Variant::Tight => replay(cells, trace, |c, p, a| kernels::tight(c, p, a.negated, f)),
            Variant::Uncorrected => replay(cells, trace, |c, p, a| {
                kernels::windowed(c, p, a.negated, a.ordinal, f)
            }),
            Variant::Fold => replay(cells, trace, |c, p, a| kernels::fold(c, p, a.negated)),
            #[cfg(target_arch = "x86_64")]
            Variant::Gather(token) => replay(cells, trace, |c, p, a| {
                kernels::gather(c, p, a.negated, f, token)
            }),
            Variant::Grobx => replay(cells, trace, |c, p, a| kernels::grobx(c, p, a.negated, f)),
            Variant::GrobxBand => replay_band(band, trace, f),
            Variant::GrobxBandAt(_) => unreachable!("replayed above"),
        }
    }
}

/// Every application of `trace` in order, through `step`. Out of line, and monomorphized per
/// variant, so each variant's loop is compiled alone with its step inlined, as `apply` is.
#[inline(never)]
fn replay(
    cells: &mut [u64],
    trace: &Trace,
    mut step: impl FnMut(&mut [u64], &zeebra::linalg::lane::SparsePivot31, &sample::Application),
) {
    for a in &trace.applications {
        step(cells, &trace.pivots[a.pivot as usize], a);
    }
}

/// [`replay`] for the band: each application reduces four rows, with its four multipliers.
#[inline(never)]
fn replay_band(band: &mut [[i64; 4]], trace: &Trace, f: &Field31) {
    for a in &trace.applications {
        kernels::grobx_band(band, &trace.pivots[a.pivot as usize], a.band, f);
    }
}

struct Args {
    families: Vec<String>,
    samples: Vec<String>,
    synthetic: bool,
    products: u64,
    window: u64,
    dump: Option<String>,
    rounds: usize,
    sample_ms: u64,
    seed: u64,
    band_offsets: Vec<u8>,
}

fn parse() -> Result<Args, String> {
    let mut a = Args {
        families: Vec::new(),
        samples: Vec::new(),
        synthetic: false,
        products: 4_000_000,
        window: 64,
        dump: None,
        rounds: 21,
        sample_ms: 50,
        seed: 1572,
        band_offsets: Vec::new(),
    };
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        let mut value = || it.next().ok_or(format!("{flag} needs a value"));
        match flag.as_str() {
            "--families" => a.families = value()?.split(',').map(String::from).collect(),
            "--samples" => a.samples = value()?.split(',').map(String::from).collect(),
            "--synthetic" => a.synthetic = true,
            "--products" => a.products = value()?.parse().map_err(|_| "--products")?,
            "--window" => a.window = value()?.parse().map_err(|_| "--window")?,
            "--dump" => a.dump = Some(value()?),
            "--rounds" => a.rounds = value()?.parse().map_err(|_| "--rounds")?,
            "--sample-ms" => a.sample_ms = value()?.parse().map_err(|_| "--sample-ms")?,
            "--seed" => a.seed = value()?.parse().map_err(|_| "--seed")?,
            "--band-offsets" => {
                for b in value()?.split(',') {
                    match b.parse() {
                        Ok(b @ (0u8 | 8 | 16 | 24)) if !a.band_offsets.contains(&b) => {
                            a.band_offsets.push(b)
                        }
                        _ => {
                            return Err(
                                "--band-offsets takes distinct values of 0, 8, 16, 24".into()
                            )
                        }
                    }
                }
            }
            other => return Err(format!("unknown flag {other}")),
        }
    }
    if a.families.is_empty() && a.samples.is_empty() && !a.synthetic {
        return Err("name --families, --samples or --synthetic".into());
    }
    Ok(a)
}

/// The named families' samples, each keeping about `products` products in runs of `window`
/// consecutive applications spread evenly over the run.
#[cfg(feature = "research-lane-census")]
fn captured(
    families: &[String],
    products: u64,
    window: u64,
) -> Result<Vec<(String, Sample)>, String> {
    families
        .iter()
        .map(|family| {
            let clock = Instant::now();
            // A first pass counts the sparse arm's products, so the windows can be spread across
            // the whole run rather than its first batches.
            let (_, total) = sample::capture(family, 1, 0, 0).ok_or(format!(
                "unknown family {family}: one of {}",
                sample::FAMILIES.join(", ")
            ))?;
            let every = (total / products.max(1)).saturating_mul(window).max(window);
            let (sample, _) = sample::capture(family, every, window, products).expect("known");
            eprintln!(
                "captured {family}: {} of {total} sparse products, {window} of every {every} \
                 applications, {} pivots, {:.1} s",
                sample.products(),
                sample.pivots.len(),
                clock.elapsed().as_secs_f64()
            );
            Ok((family.clone(), sample))
        })
        .collect()
}

#[cfg(not(feature = "research-lane-census"))]
fn captured(_: &[String], _: u64, _: u64) -> Result<Vec<(String, Sample)>, String> {
    Err("--families needs --features research-lane-census".into())
}

fn median(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(f64::total_cmp);
    let n = xs.len();
    if n % 2 == 1 {
        xs[n / 2]
    } else {
        (xs[n / 2 - 1] + xs[n / 2]) / 2.0
    }
}

/// One family's read: per variant, the median ns per entry, and the median over rounds of the
/// round's shipped and control times over the variant's.
struct Read {
    family: String,
    products: u64,
    applications: usize,
    width: usize,
    window_share: f64,
    /// Where the allocator put `grobx-band`'s cells, modulo 64.
    band_address_mod64: usize,
    rows: Vec<(Variant, f64, f64, f64)>,
}

fn screen(family: &str, sample: &Sample, args: &Args) -> Read {
    let f = Field31::new(sample.p);
    let trace = Trace::new(sample, args.seed);
    let variants = Variant::all(sample.p, &args.band_offsets);
    // Cells start as a loaded row: raw residues below p, which every variant's invariant admits.
    let start: Vec<u64> = {
        use rand::{rngs::StdRng, Rng, SeedableRng};
        let mut rng = StdRng::seed_from_u64(args.seed ^ 0x5eed);
        (0..trace.width)
            .map(|_| u64::from(rng.gen_range(0..sample.p)))
            .collect()
    };
    let band_start: Vec<[i64; 4]> = start
        .iter()
        .map(|&c| [c as i64, c as i64 ^ 1, c as i64, c as i64 ^ 1])
        .collect();
    let mut cells = Cells {
        row: start.clone(),
        band: band_start.clone(),
        placed: args
            .band_offsets
            .iter()
            .map(|&b| Placed::new(b, trace.width))
            .collect(),
    };
    let band_address_mod64 = cells.band.as_ptr() as usize % 64;

    // Replays per timed sample, from the control's warm time. Every replay starts from `start`.
    let restore = |cells: &mut Cells| {
        cells.row.copy_from_slice(&start);
        cells.band.copy_from_slice(&band_start);
        for placed in &mut cells.placed {
            placed.cells().copy_from_slice(&band_start);
        }
    };
    for v in &variants {
        restore(&mut cells);
        v.replay(&mut cells, &trace, &f);
    }
    restore(&mut cells);
    let clock = Instant::now();
    Variant::Control.replay(&mut cells, &trace, &f);
    let once = clock.elapsed().as_secs_f64().max(1e-9);
    let reps = ((args.sample_ms as f64 / 1e3) / once).ceil().max(1.0) as usize;

    let mut times = vec![Vec::with_capacity(args.rounds); variants.len()];
    for round in 0..args.rounds {
        for k in 0..variants.len() {
            let i = (k + round) % variants.len();
            restore(&mut cells);
            let clock = Instant::now();
            for _ in 0..reps {
                variants[i].replay(&mut cells, &trace, &f);
            }
            let t = clock.elapsed().as_secs_f64();
            black_box((
                &cells.row,
                &cells.band,
                &cells.placed.first().map(|p| &p.buffer),
            ));
            times[i].push(t);
        }
    }
    let entries = (trace.products * reps as u64) as f64;
    let rows = variants
        .iter()
        .enumerate()
        .map(|(i, &v)| {
            // Per product: the band's time covers four products an entry.
            let lanes = v.lanes() as f64;
            let ns = median(times[i].clone()) * 1e9 / (entries * lanes);
            let over = |j: usize| {
                median(
                    (0..args.rounds)
                        .map(|r| times[j][r] * lanes / times[i][r])
                        .collect(),
                )
            };
            (v, ns, over(0), over(1))
        })
        .collect();
    Read {
        family: family.to_string(),
        products: trace.products,
        applications: trace.applications.len(),
        width: trace.width,
        window_share: trace.window_share(f.window),
        band_address_mod64,
        rows,
    }
}

fn main() {
    let args = match parse() {
        Ok(a) => a,
        Err(e) => {
            eprintln!("sparse_arm_screen: {e}");
            std::process::exit(64);
        }
    };
    let mut samples: Vec<(String, Sample)> = Vec::new();
    if !args.families.is_empty() {
        match captured(&args.families, args.products, args.window) {
            Ok(s) => samples.extend(s),
            Err(e) => {
                eprintln!("sparse_arm_screen: {e}");
                std::process::exit(64);
            }
        }
    }
    for path in &args.samples {
        let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("{path}: {e}"));
        let sample = Sample::from_bytes(&bytes).unwrap_or_else(|e| panic!("{path}: {e}"));
        let name = std::path::Path::new(path)
            .file_stem()
            .map_or(path.clone(), |s| s.to_string_lossy().into_owned());
        samples.push((name, sample));
    }
    if args.synthetic {
        samples.push((
            "synthetic".into(),
            sample::synthetic(kernels::M31, 2000, 400, 60, args.seed),
        ));
    }
    if let Some(dir) = &args.dump {
        std::fs::create_dir_all(dir).expect("the dump directory");
        for (name, sample) in &samples {
            let path = format!("{dir}/{name}.sample");
            std::fs::write(&path, sample.to_bytes()).expect("the sample is written");
            eprintln!("wrote {path}: {} products", sample.products());
        }
        return;
    }

    let reads: Vec<Read> = samples
        .iter()
        .map(|(name, s)| screen(name, s, &args))
        .collect();
    let mut json = Vec::new();
    for read in &reads {
        eprintln!(
            "\n{}: {} products in {} applications, {} cells, {:.1}% of products in the \
             uncorrected window; grobx-band's cells at {} mod 64",
            read.family,
            read.products,
            read.applications,
            read.width,
            100.0 * read.window_share,
            read.band_address_mod64
        );
        eprintln!(
            "{:<12} {:>9} {:>11} {:>11}",
            "variant", "ns/product", "vs shipped", "vs control"
        );
        let mut rows = Vec::new();
        for &(v, ns, shipped, control) in &read.rows {
            eprintln!(
                "{:<12} {ns:>9.3} {shipped:>10.3}x {control:>10.3}x",
                v.name()
            );
            rows.push(format!(
                "\"{}\":{{\"ns_per_entry\":{ns:.4},\"vs_shipped\":{shipped:.4},\"vs_control\":{control:.4}}}",
                v.name()
            ));
        }
        json.push(format!(
            "{{\"family\":\"{}\",\"products\":{},\"applications\":{},\"cells\":{},\"window_share\":{:.4},\"band_address_mod64\":{},\"variants\":{{{}}}}}",
            read.family,
            read.products,
            read.applications,
            read.width,
            read.window_share,
            read.band_address_mod64,
            rows.join(",")
        ));
    }

    // The go rule over every family read.
    let control_ok = reads.iter().all(|r| {
        let control = r
            .rows
            .iter()
            .find(|x| x.0 == Variant::Control)
            .expect("a control");
        // The control's time over the shipped loop's is 1 / vs_shipped.
        let ratio = 1.0 / control.2;
        (1.0 / CONTROL_TOLERANCE..=CONTROL_TOLERANCE).contains(&ratio)
    });
    let mut passing = Vec::new();
    if let Some(first) = reads.first() {
        for &(v, ..) in &first.rows {
            if !v.screened() {
                continue;
            }
            let all = reads.iter().all(|r| {
                r.rows
                    .iter()
                    .find(|x| x.0 == v)
                    .is_some_and(|x| x.2 >= GO_RATIO)
            });
            if all && reads.len() >= 2 && control_ok {
                passing.push(format!("\"{}\"", v.name()));
            }
        }
    }
    eprintln!(
        "\ngrobx-band reduces four rows per pivot read, a different traversal order: it is \
         priced per product and is outside the go rule."
    );
    eprintln!(
        "go rule (>= {GO_RATIO}x per entry against the shipped loop on {} families, two at \
         least; control within {CONTROL_TOLERANCE}x): control {}, passing: [{}]",
        reads.len(),
        if control_ok { "ok" } else { "OUT OF TOLERANCE" },
        passing.join(", ")
    );
    println!(
        "{{\"schema\":\"sparse-arm-screen-v1\",\"arch\":\"{}\",\"rounds\":{},\"sample_ms\":{},\"reads\":[{}],\"control_within_tolerance\":{control_ok},\"passing\":[{}]}}",
        std::env::consts::ARCH,
        args.rounds,
        args.sample_ms,
        json.join(","),
        passing.join(",")
    );
}

#[cfg(test)]
mod tests;
