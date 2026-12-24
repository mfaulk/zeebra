//! Capture and verify a signature claim kernel. See docs/guide/f4-matrix-files.md.
use std::{
    fs::File,
    io::{BufReader, BufWriter, Read, Write},
};
use zeebra::{
    fields::{BabyBear, Zp2147483647, Zp31, Zp32003},
    grobner::{
        benchmark_systems::{eco, katsura},
        external::corpus::dense_mq_instance,
        sig_f4_observed,
        signature_capture::{pivots_of, Answer, CaptureSink, Snapshot},
        SigF4Options, SignatureBatch, SignatureBatchObserver,
    },
    util::sha256_hex,
    FiniteField, MonomialOrder, MultivariatePolynomial,
};
const MAGIC: &[u8; 8] = b"ZBSIG001";
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Debug)]
struct Capture {
    batch: usize,
    result: Option<Snapshot>,
}

impl CaptureSink for Capture {
    fn select(&self, batch: usize) -> bool {
        batch == self.batch
    }
    fn save(&mut self, s: Snapshot) {
        self.result = Some(s)
    }
}
impl SignatureBatchObserver for Capture {
    fn capture(&mut self) -> Option<&mut dyn CaptureSink> {
        Some(self)
    }

    fn should_stop(&mut self, _: &SignatureBatch) -> bool {
        self.result.is_some()
    }
}

/// The options a capture runs under.
fn options() -> SigF4Options {
    let mut options = SigF4Options::default();
    options.workers = 1;
    options.parallel_cascade = true;
    options.small_prime_lane = true;
    options.small_prime_lane_min_reuse = 0;
    options.prime31_lane_min_reuse = 0;
    options
}

/// An observer that never stops the run; `sink` says whether it offers a capture sink.
#[cfg(feature = "research-sigf4")]
struct Idle {
    sink: Option<Capture>,
}

#[cfg(feature = "research-sigf4")]
impl SignatureBatchObserver for Idle {
    fn capture(&mut self) -> Option<&mut dyn CaptureSink> {
        self.sink.as_mut().map(|s| s as &mut dyn CaptureSink)
    }

    fn should_stop(&mut self, _: &SignatureBatch) -> bool {
        false
    }
}

/// #2171: whole-run wall clocks of one system with no observer (`plain`), with an observer that
/// offers no sink (`observed`), and with a sink that selects no batch (`unselected`), taken in
/// turn `repeats` times. Each line is one round, in nanoseconds. The plain entry point is public
/// only under `research-sigf4`, so the command is built only there.
#[cfg(feature = "research-sigf4")]
fn overhead<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    repeats: usize,
) -> Result<()> {
    let options = options();
    let time = |arm: usize| -> Result<(u128, usize)> {
        let clock = std::time::Instant::now();
        let basis = match arm {
            0 => zeebra::grobner::sigf4::sig_f4_reported(system, ORDER, &options).0,
            _ => {
                let sink = (arm == 2).then_some(Capture {
                    batch: usize::MAX,
                    result: None,
                });
                sig_f4_observed(system, ORDER, &options, &mut Idle { sink }).0
            }
        };
        let elapsed = clock.elapsed().as_nanos();
        Ok((elapsed, basis.map_err(|e| format!("{e:?}"))?.len()))
    };
    time(0)?;
    for round in 0..repeats {
        let mut line = format!("round={round}");
        let mut sizes = Vec::new();
        for arm in 0..3 {
            // Rotate the order so no arm always runs first.
            let arm = (arm + round) % 3;
            let name = ["plain", "observed", "unselected"][arm];
            let (ns, size) = time(arm)?;
            sizes.push(size);
            line += &format!(" {name}_ns={ns}");
        }
        if sizes.iter().any(|s| *s != sizes[0]) {
            return Err("the arms' bases differ in size".into());
        }
        println!("{line} basis={}", sizes[0]);
    }
    Ok(())
}

fn capture<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    batch: usize,
) -> Result<Snapshot> {
    let mut sink = Capture {
        batch,
        result: None,
    };
    let options = options();
    let (result, _) = sig_f4_observed(system, ORDER, &options, &mut sink);
    sink.result.ok_or_else(|| {
        format!(
            "no supported batch {batch}, engine error {:?}",
            result.err()
        )
        .into()
    })
}

fn mq<const N: usize, F: FiniteField>(p: u64) -> Vec<MultivariatePolynomial<N, F>> {
    let input = dense_mq_instance(N, N as u64, p, ORDER, true);
    let names = std::array::from_fn(|i| input.variables[i].as_str());
    input
        .system
        .iter()
        .map(|g| MultivariatePolynomial::parse(g, names).expect("generated equation"))
        .collect()
}

fn minrank() -> Result<Vec<MultivariatePolynomial<7, Zp32003>>> {
    let text = std::fs::read_to_string(std::env::var("ZEEBRA_MINRANK")?)?;
    if sha256_hex(text.as_bytes())
        != "f11f9261cb03e4ff8e3e6c8c8381679478aff1ec436047b0da428263feffe646"
    {
        return Err("wrong gamba fixture".into());
    }
    let mut parts = text.splitn(3, '\n');
    let names: Vec<_> = parts
        .next()
        .unwrap()
        .trim()
        .trim_end_matches(',')
        .split(',')
        .map(str::trim)
        .collect();
    let names = std::array::from_fn(|i| names[i]);
    parts
        .nth(1)
        .unwrap()
        .trim()
        .trim_end_matches(',')
        .split(',')
        .map(|g| {
            MultivariatePolynomial::parse(g.trim(), names).map_err(|_| "MinRank generator".into())
        })
        .collect()
}

fn save(path: &str, case: &str, s: &Snapshot) -> Result<()> {
    let mut out = BufWriter::new(File::create_new(path)?);
    let result = (|| -> Result<()> {
        out.write_all(MAGIC)?;
        bincode::serialize_into(&mut out, case)?;
        bincode::serialize_into(&mut out, s)?;
        out.flush()?;
        Ok(())
    })();
    if result.is_err() {
        drop(out);
        let _ = std::fs::remove_file(path);
    }
    result
}

fn load(path: &str, case: &str) -> Result<Snapshot> {
    let mut input = BufReader::new(File::open(path)?);
    let mut magic = [0; 8];
    input.read_exact(&mut magic)?;
    if &magic != MAGIC {
        return Err("wrong signature matrix version".into());
    }
    let label: String = bincode::deserialize_from(&mut input)?;
    if label != case {
        return Err("wrong fixture".into());
    }
    let s = bincode::deserialize_from(&mut input)?;
    if input.read(&mut [0])? != 0 {
        return Err("trailing data".into());
    }
    Ok(s)
}

fn digest<T: serde::Serialize + ?Sized>(value: &T) -> String {
    sha256_hex(&bincode::serialize(value).expect("in-memory encoding"))
}

fn outcome(answers: &[Answer]) -> String {
    let pivots = pivots_of(answers);
    format!(
        "rows={} pivots={} pivot_sha256={} output_sha256={}",
        answers.len(),
        pivots.len(),
        digest(&pivots),
        digest(answers)
    )
}

// Replay only. The saved decision, reducer layout and expected output stay intact.
fn force_band(snapshot: &mut Snapshot) -> Result<()> {
    if snapshot.cell_bytes != 8 {
        return Err("band requires a 31-bit lane capture".into());
    }
    snapshot.band = true;
    Ok(())
}

fn run<const N: usize, F: FiniteField>(
    args: &[String],
    generate: impl FnOnce() -> Result<Vec<MultivariatePolynomial<N, F>>>,
) -> Result<()> {
    let path = &args[2];
    let count: usize = args[3].parse()?;
    if count == 0 {
        return Err("batch or repeat count must be positive".into());
    }
    #[cfg(feature = "research-sigf4")]
    if args[0] == "overhead" {
        return overhead(&generate()?, count);
    }
    let mut s = match args[0].as_str() {
        "dump" => capture(&generate()?, count)?,
        "replay" | "single" | "band" => load(path, &args[1])?,
        _ => return Err("unknown command".into()),
    };
    let degree: u64 = s
        .targets
        .first()
        .ok_or("no targets")?
        .exponents
        .iter()
        .map(|x| u64::from(*x))
        .sum();
    println!("batch={} degree={degree} reducers={} targets={} columns={} band={} products={} engine_ns={}",s.batch,s.reducers.len(),s.targets.len(),s.columns.len(),s.band,s.products,s.elapsed.as_nanos());
    println!("captured {}", outcome(&s.answers));
    if args[0] == "dump" {
        return save(path, &args[1], &s);
    }
    if args[0] == "band" {
        force_band(&mut s)?;
    }
    let single = args[0] == "single";
    let done = s.replay::<N, F>(single, count)?;
    println!("replay_band={}", s.band && !single);
    println!("replayed {}", outcome(&done.answers));
    let mut times = done.samples;
    times.sort_unstable();
    let ns = times[count / 2].as_nanos();
    println!(
        "verified={} median_ns={ns} first_ns={}",
        count,
        done.first.as_nanos()
    );
    if s.products != 0 {
        let entries: usize = s
            .reducers
            .iter()
            .chain(&s.targets)
            .map(|r| r.entries.len())
            .sum();
        println!(
            "ns/product={:.5} input_bytes/product={:.5}",
            ns as f64 / s.products as f64,
            entries as f64 * 8.0 / s.products as f64
        );
        // Ratios over the count's own products: see `Snapshot::stream`.
        let stream = s.stream::<N, F>()?;
        let cell = s.cell_bytes as f64;
        let products = stream.products as f64;
        println!(
            "stream_products={} applications={} pivot_bytes/product={:.5} cells/product={:.5} streamed_bytes/product={:.5}",
            stream.products,
            stream.applications,
            stream.pivot_bytes as f64 / products,
            stream.cells as f64 / products,
            (stream.pivot_bytes as f64 + 2.0 * cell * stream.cells as f64) / products
        );
    }
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.len() != 4 {
        return Err("dump|replay|single|band|overhead CASE FILE BATCH_OR_REPEATS".into());
    }
    match args[1].as_str() {
        "mq20-31" => run::<20, Zp31>(&args, || Ok(mq(31))),
        "mq20-m31" => run::<20, Zp2147483647>(&args, || Ok(mq(2147483647))),
        "mq12" => run::<12, BabyBear>(&args, || Ok(mq(2013265921))),
        "mq14" => run::<14, BabyBear>(&args, || Ok(mq(2013265921))),
        "katsura12" => run::<12, BabyBear>(&args, || Ok(katsura())),
        "eco13" => run::<13, BabyBear>(&args, || Ok(eco())),
        "minrank" => run(&args, minrank),
        _ => Err("unknown case".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// #2171: the stream count reaches the captured rows, addresses at least one cell per
    /// product, and refuses a snapshot whose answers it does not reproduce.
    #[test]
    fn stream_counts_the_reduction_that_gives_the_captured_rows() {
        let mut s = capture(&katsura::<5, Zp31>(), 2).unwrap();
        let stream = s.stream::<5, Zp31>().unwrap();
        assert!(stream.applications > 0 && stream.products >= stream.applications);
        // Observed, not proved: one pass in column order applies no more than the kernel did.
        assert!(stream.products <= s.products);
        assert!(stream.cells >= stream.products);
        // A small-lane value is two bytes, and a sparse pivot adds a four-byte column.
        assert!(stream.pivot_bytes >= 2 * stream.cells && stream.pivot_bytes <= 6 * stream.cells);
        assert!(s.replay::<5, Zp31>(false, 1).unwrap().first > std::time::Duration::ZERO);
        s.answers[0].kind = 255;
        assert_eq!(s.stream::<5, Zp31>().err(), Some("reduced rows differ"));
    }

    /// A serialized small-lane capture replays, and a wrong field, product total or row kind fails.
    #[test]
    fn small_lane_round_trip_checks_answers_and_products() {
        let s = capture(&katsura::<5, Zp31>(), 2).unwrap();
        assert!(s.products > 0);
        assert_eq!(s.cell_bytes, 4);
        let bytes = bincode::serialize(&s).unwrap();
        let mut read: Snapshot = bincode::deserialize(&bytes).unwrap();
        assert!(force_band(&mut read).is_err());
        assert_eq!(read.replay::<5, Zp31>(false, 2).unwrap().samples.len(), 2);
        assert!(read.replay::<5, BabyBear>(false, 1).is_err());
        read.products += 1;
        assert_eq!(
            read.replay::<5, Zp31>(false, 1).err(),
            Some("product count differs")
        );
        read.answers[0].kind = 255;
        assert_eq!(
            read.replay::<5, Zp31>(false, 1).err(),
            Some("reduced rows differ")
        );
    }

    /// A replay returns the replayed rows, whose pivots and digest equal the capture's.
    #[test]
    fn replay_reports_matching_pivots_and_output_on_both_lanes() {
        let small = capture(&katsura::<5, Zp31>(), 2).unwrap();
        let done = small.replay::<5, Zp31>(false, 1).unwrap();
        assert!(!small.pivots().is_empty());
        assert_eq!(pivots_of(&done.answers), small.pivots());
        assert_eq!(digest(&done.answers), digest(&small.answers));
        let wide = capture(&katsura::<5, Zp2147483647>(), 2).unwrap();
        assert_eq!(wide.cell_bytes, 8);
        let done = wide.replay::<5, Zp2147483647>(false, 1).unwrap();
        assert_eq!(pivots_of(&done.answers), wide.pivots());
    }

    /// A captured answer whose leading column moved fails as a pivot mismatch, not a row mismatch.
    #[test]
    fn moved_pivot_is_reported_as_a_pivot_mismatch() {
        let mut s = capture(&katsura::<5, Zp31>(), 2).unwrap();
        let row = s
            .answers
            .iter_mut()
            .find(|a| !a.entries.is_empty())
            .unwrap();
        row.entries[0].0 += 1;
        assert_eq!(s.replay::<5, Zp31>(false, 1).err(), Some("pivots differ"));
    }

    /// A 31-bit capture replays under both band settings and rejects an out-of-range column.
    #[test]
    fn wide_lane_checks_the_single_row_arm_and_rejects_bad_columns() {
        let mut s = capture(&katsura::<5, BabyBear>(), 2).unwrap();
        assert_eq!(s.cell_bytes, 8);
        assert!(!s.reducers.is_empty());
        // Exercise the band even if the capture's sparse-share gate declined it.
        s.band = false;
        force_band(&mut s).unwrap();
        assert!(s.band);
        for single in [true, false] {
            s.replay::<5, BabyBear>(single, 1).unwrap();
        }
        s.reducers[0].entries[0].0 = u32::MAX;
        assert!(s.replay::<5, BabyBear>(false, 1).is_err());
    }
}
