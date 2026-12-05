//! #1607, M39 package B step 1: a standalone screen of a four-lane band step on #1606's traces.
//!
//! ```text
//! band_screen [--traces A.bandtrace,B.bandtrace] [--synthetic] [--rounds R] [--sample-ms MS]
//!             [--seed S]
//! ```
//!
//! A trace is a run's sampled bands: four adjacent targets and the sparse reducer rows they
//! read, each read with the lanes that apply it. The one-row arms replay a band as the engine
//! reduces it today, a row at a time, each row taking its reads in turn on one row of cells.
//! The band arms take each read once, on all four lanes of 32-byte cells. Every arm makes the
//! same products, and a figure is nanoseconds per product.
//!
//! Timing: each round times every variant once, in an order rotated one place per round, each
//! over whole replays of the trace (at least `--sample-ms`, default 100) on cells restored
//! before it. A variant's ratio is the median over rounds of the round's shipped time over its
//! own, so 1.50 is 1.50x faster. The rule of `docs/MILESTONE-BAND-ELIMINATION.md` §6 ("B's step
//! 1") is printed: a band variant passes at 1.5x per product or more against the shipped loop on
//! two families, with the control within 1.03x of the shipped loop on every family read.
//!
//! The last stdout line is one JSON object (`band-screen-v1`); the table goes to stderr.
mod kernels;
mod trace;

use std::{hint::black_box, time::Instant};

use kernels::{Cell, Field31};
use trace::{Program, Read};
use zeebra::linalg::lane::SparsePivot31;

/// The rule's per-product speedup, the families it needs, and the control's tolerance.
const GO_RATIO: f64 = 1.5;
const GO_FAMILIES: usize = 2;
const CONTROL_TOLERANCE: f64 = 1.03;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Variant {
    Shipped,
    Control,
    /// The shipped loop a read at a time: each lane of a read in turn, on a row of its own.
    /// It shares the pivot read and not the step, which says how much of a band is its order.
    ShippedByRead,
    #[cfg(target_arch = "x86_64")]
    Band(kernels::Avx2),
    #[cfg(target_arch = "x86_64")]
    BandSign(kernels::Avx2),
    #[cfg(target_arch = "x86_64")]
    BandHybrid(kernels::Avx2),
    #[cfg(target_arch = "x86_64")]
    BandChecked(kernels::Avx2),
    BandPortable,
}

/// A replay's working rows.
struct Cells {
    row: Vec<u64>,
    rows: [Vec<u64>; 4],
    band: Vec<Cell>,
}

impl Variant {
    fn name(self) -> &'static str {
        match self {
            Variant::Shipped => "shipped",
            Variant::Control => "control",
            Variant::ShippedByRead => "shipped-by-read",
            #[cfg(target_arch = "x86_64")]
            Variant::Band(_) => "band",
            #[cfg(target_arch = "x86_64")]
            Variant::BandSign(_) => "band-sign",
            #[cfg(target_arch = "x86_64")]
            Variant::BandHybrid(_) => "band-hybrid",
            #[cfg(target_arch = "x86_64")]
            Variant::BandChecked(_) => "band-checked",
            Variant::BandPortable => "band-portable",
        }
    }

    /// Whether the rule reads it: the AVX2 bands. `band-portable` is the same step compiled
    /// without intrinsics at this build's target CPU, and `shipped-by-read` is a diagnostic.
    fn screened(self) -> bool {
        match self {
            #[cfg(target_arch = "x86_64")]
            Variant::Band(_)
            | Variant::BandSign(_)
            | Variant::BandHybrid(_)
            | Variant::BandChecked(_) => true,
            _ => false,
        }
    }

    /// Every variant this CPU can run, the shipped loop first and the control second.
    fn all() -> Vec<Variant> {
        let mut out = vec![Variant::Shipped, Variant::Control, Variant::ShippedByRead];
        #[cfg(target_arch = "x86_64")]
        if let Some(token) = kernels::Avx2::detect() {
            out.extend([
                Variant::Band(token),
                Variant::BandSign(token),
                Variant::BandHybrid(token),
                Variant::BandChecked(token),
            ]);
        }
        out.push(Variant::BandPortable);
        out
    }

    fn replay(self, cells: &mut Cells, program: &Program, f: &Field31) {
        match self {
            Variant::Shipped => replay_rows(&mut cells.row, program, |c, p, n| {
                kernels::shipped(c, p, n, f)
            }),
            Variant::Control => replay_rows(&mut cells.row, program, |c, p, n| {
                kernels::control(c, p, n, f)
            }),
            Variant::ShippedByRead => replay_by_read(&mut cells.rows, program, f),
            #[cfg(target_arch = "x86_64")]
            Variant::Band(token) => replay_band(&mut cells.band, program, |c, p, r| {
                kernels::band(c, p, r.negated, f, token)
            }),
            #[cfg(target_arch = "x86_64")]
            Variant::BandSign(token) => replay_band(&mut cells.band, program, |c, p, r| {
                kernels::band_sign(c, p, r.negated, f, token)
            }),
            #[cfg(target_arch = "x86_64")]
            Variant::BandChecked(token) => replay_band(&mut cells.band, program, |c, p, r| {
                kernels::band_checked(c, p, r.negated, f, token)
            }),
            #[cfg(target_arch = "x86_64")]
            Variant::BandHybrid(token) => replay_band(&mut cells.band, program, |c, p, r| {
                kernels::band_hybrid(c, p, r.lanes, r.negated, f, token)
            }),
            Variant::BandPortable => replay_band(&mut cells.band, program, |c, p, r| {
                kernels::band_portable(c, p, r.negated, f)
            }),
        }
    }
}

/// Each band a row at a time, the order the engine reduces targets in: row `k` takes every read
/// that names it, then row `k + 1`, all on one row of cells. Out of line and monomorphized per
/// variant, so each loop is compiled alone with its step inlined, as `apply` is.
#[inline(never)]
fn replay_rows(
    cells: &mut [u64],
    program: &Program,
    mut step: impl FnMut(&mut [u64], &SparsePivot31, u32),
) {
    for band in &program.bands {
        for lane in 0..usize::from(band.rows) {
            for read in &band.reads {
                if read.lanes >> lane & 1 == 1 {
                    step(
                        cells,
                        &program.pivots[read.pivot as usize],
                        read.negated[lane],
                    );
                }
            }
        }
    }
}

/// Each read once, its lanes in turn through the shipped loop, a row of cells per lane.
#[inline(never)]
fn replay_by_read(rows: &mut [Vec<u64>; 4], program: &Program, f: &Field31) {
    for band in &program.bands {
        for read in &band.reads {
            let pivot = &program.pivots[read.pivot as usize];
            for (lane, row) in rows.iter_mut().enumerate() {
                if read.lanes >> lane & 1 == 1 {
                    kernels::shipped(row, pivot, read.negated[lane], f);
                }
            }
        }
    }
}

/// Each read once, on the band's cells.
#[inline(never)]
fn replay_band(
    cells: &mut [Cell],
    program: &Program,
    mut step: impl FnMut(&mut [Cell], &SparsePivot31, &Read),
) {
    for band in &program.bands {
        for read in &band.reads {
            step(cells, &program.pivots[read.pivot as usize], read);
        }
    }
}

struct Args {
    traces: Vec<String>,
    synthetic: bool,
    rounds: usize,
    sample_ms: u64,
    seed: u64,
}

fn parse() -> Result<Args, String> {
    let mut a = Args {
        traces: Vec::new(),
        synthetic: false,
        rounds: 31,
        sample_ms: 100,
        seed: 1607,
    };
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        let mut value = || it.next().ok_or(format!("{flag} needs a value"));
        match flag.as_str() {
            "--traces" => a.traces = value()?.split(',').map(String::from).collect(),
            "--synthetic" => a.synthetic = true,
            "--rounds" => a.rounds = value()?.parse().map_err(|_| "--rounds")?,
            "--sample-ms" => a.sample_ms = value()?.parse().map_err(|_| "--sample-ms")?,
            "--seed" => a.seed = value()?.parse().map_err(|_| "--seed")?,
            other => return Err(format!("unknown flag {other}")),
        }
    }
    if a.traces.is_empty() && !a.synthetic {
        return Err("name --traces or --synthetic".into());
    }
    if a.rounds == 0 {
        return Err("--rounds must be at least 1".into());
    }
    Ok(a)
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

/// One family's read: per variant, the median ns per product, and the median over rounds of the
/// round's shipped and control times over the variant's.
struct Screened {
    family: String,
    p: u32,
    products: u64,
    read_entries: u64,
    products_by_lanes: [u64; 4],
    bands: usize,
    pivots: usize,
    width: usize,
    /// Where the band's cells are, modulo 64: 0 or 32 when no cell crosses a cache line.
    band_address_mod64: usize,
    rows: Vec<(Variant, f64, f64, f64)>,
}

/// Cells as a loaded row: raw residues below `p`, which every kernel's invariant admits.
fn loaded(program: &Program, seed: u64) -> Cells {
    use rand::{rngs::StdRng, Rng, SeedableRng};
    let mut rng = StdRng::seed_from_u64(seed ^ 0x5eed);
    let mut residue = || u64::from(rng.gen_range(0..program.p));
    let rows: [Vec<u64>; 4] =
        std::array::from_fn(|_| (0..program.width).map(|_| residue()).collect());
    let band = (0..program.width)
        .map(|c| Cell([rows[0][c], rows[1][c], rows[2][c], rows[3][c]]))
        .collect();
    Cells {
        row: rows[0].clone(),
        rows,
        band,
    }
}

fn screen(family: &str, program: &Program, args: &Args) -> Screened {
    let f = Field31::new(program.p);
    let variants = Variant::all();
    let start = loaded(program, args.seed);
    let mut cells = loaded(program, args.seed);
    let band_address_mod64 = cells.band.as_ptr() as usize % 64;
    let restore = |cells: &mut Cells| {
        cells.row.copy_from_slice(&start.row);
        for (row, from) in cells.rows.iter_mut().zip(&start.rows) {
            row.copy_from_slice(from);
        }
        cells.band.copy_from_slice(&start.band);
    };
    for v in &variants {
        v.replay(&mut cells, program, &f);
    }
    // Replays per timed sample, from the control's warm time.
    restore(&mut cells);
    let clock = Instant::now();
    Variant::Control.replay(&mut cells, program, &f);
    let once = clock.elapsed().as_secs_f64().max(1e-9);
    let reps = ((args.sample_ms as f64 / 1e3) / once).ceil().max(1.0) as usize;

    let mut times = vec![Vec::with_capacity(args.rounds); variants.len()];
    for round in 0..args.rounds {
        for k in 0..variants.len() {
            let i = (k + round) % variants.len();
            restore(&mut cells);
            let clock = Instant::now();
            for _ in 0..reps {
                variants[i].replay(&mut cells, program, &f);
            }
            let t = clock.elapsed().as_secs_f64();
            black_box((&cells.row, &cells.rows, &cells.band));
            times[i].push(t);
        }
    }
    let products = (program.products * reps as u64) as f64;
    let rows = variants
        .iter()
        .enumerate()
        .map(|(i, &v)| {
            let ns = median(times[i].clone()) * 1e9 / products;
            let over = |j: usize| {
                median(
                    (0..args.rounds)
                        .map(|r| times[j][r] / times[i][r])
                        .collect(),
                )
            };
            (v, ns, over(0), over(1))
        })
        .collect();
    Screened {
        family: family.to_string(),
        p: program.p,
        products: program.products,
        read_entries: program.read_entries,
        products_by_lanes: program.products_by_lanes,
        bands: program.bands.len(),
        pivots: program.pivots.len(),
        width: program.width,
        band_address_mod64,
        rows,
    }
}

/// The variants at the rule's ratio on at least [`GO_FAMILIES`] of `reads`, and whether the
/// control is within tolerance on every one.
fn rule(reads: &[Screened]) -> (bool, Vec<&'static str>) {
    let control_ok = reads.iter().all(|r| {
        let control = r
            .rows
            .iter()
            .find(|x| x.0 == Variant::Control)
            .expect("a control");
        // The control's time over the shipped loop's is 1 / vs_shipped.
        (1.0 / CONTROL_TOLERANCE..=CONTROL_TOLERANCE).contains(&(1.0 / control.2))
    });
    let mut passing = Vec::new();
    for v in Variant::all().into_iter().filter(|v| v.screened()) {
        let families = reads
            .iter()
            .filter(|r| r.rows.iter().any(|x| x.0 == v && x.2 >= GO_RATIO))
            .count();
        if control_ok && families >= GO_FAMILIES {
            passing.push(v.name());
        }
    }
    (control_ok, passing)
}

fn main() {
    let args = match parse() {
        Ok(a) => a,
        Err(e) => {
            eprintln!("band_screen: {e}");
            std::process::exit(64);
        }
    };
    let mut programs: Vec<(String, Program)> = Vec::new();
    for path in &args.traces {
        let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("{path}: {e}"));
        let program =
            Program::from_bytes(&bytes, args.seed).unwrap_or_else(|e| panic!("{path}: {e}"));
        let name = std::path::Path::new(path)
            .file_stem()
            .map_or(path.clone(), |s| s.to_string_lossy().into_owned());
        programs.push((name, program));
    }
    if args.synthetic {
        programs.push((
            "synthetic".into(),
            Program::synthetic((1 << 31) - 1, 4000, 300, 200, 40, 60, args.seed),
        ));
    }

    let reads: Vec<Screened> = programs
        .iter()
        .map(|(name, p)| screen(name, p, &args))
        .collect();
    let mut json = Vec::new();
    for read in &reads {
        let mean_lanes = read.products as f64 / read.read_entries.max(1) as f64;
        eprintln!(
            "\n{} (p = {}): {} products in {} bands over {} pivots, {} cells, {mean_lanes:.2} \
             lanes a read; band cells at {} mod 64",
            read.family,
            read.p,
            read.products,
            read.bands,
            read.pivots,
            read.width,
            read.band_address_mod64
        );
        eprintln!(
            "{:<16} {:>10} {:>11} {:>11}",
            "variant", "ns/product", "vs shipped", "vs control"
        );
        let mut rows = Vec::new();
        for &(v, ns, shipped, control) in &read.rows {
            eprintln!(
                "{:<16} {ns:>10.3} {shipped:>10.3}x {control:>10.3}x",
                v.name()
            );
            rows.push(format!(
                "\"{}\":{{\"ns_per_product\":{ns:.4},\"vs_shipped\":{shipped:.4},\"vs_control\":{control:.4}}}",
                v.name()
            ));
        }
        let by = read.products_by_lanes;
        json.push(format!(
            "{{\"family\":\"{}\",\"p\":{},\"products\":{},\"read_entries\":{},\"products_by_lanes\":[{},{},{},{}],\"bands\":{},\"pivots\":{},\"cells\":{},\"band_address_mod64\":{},\"variants\":{{{}}}}}",
            read.family,
            read.p,
            read.products,
            read.read_entries,
            by[0],
            by[1],
            by[2],
            by[3],
            read.bands,
            read.pivots,
            read.width,
            read.band_address_mod64,
            rows.join(",")
        ));
    }
    let (control_ok, passing) = rule(&reads);
    let passing: Vec<String> = passing.iter().map(|v| format!("\"{v}\"")).collect();
    eprintln!(
        "\nrule (>= {GO_RATIO}x per product against the shipped loop on {GO_FAMILIES} of {} \
         families; control within {CONTROL_TOLERANCE}x on each): control {}, passing: [{}]",
        reads.len(),
        if control_ok { "ok" } else { "OUT OF TOLERANCE" },
        passing.join(", ")
    );
    println!(
        "{{\"schema\":\"band-screen-v1\",\"arch\":\"{}\",\"rounds\":{},\"sample_ms\":{},\"seed\":{},\"reads\":[{}],\"control_within_tolerance\":{control_ok},\"passing\":[{}]}}",
        std::env::consts::ARCH,
        args.rounds,
        args.sample_ms,
        args.seed,
        json.join(","),
        passing.join(",")
    );
}

#[cfg(test)]
mod tests;
