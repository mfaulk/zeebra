//! Every band kernel against the shipped loop, lane by lane: bit for bit where the cell
//! representative is the shipped one, residue for residue where it is not.
use super::kernels::{self, Cell, Field31};
use super::trace::{Program, BAND};
use rand::{rngs::StdRng, Rng, SeedableRng};
use zeebra::linalg::lane::SparsePivot31;

const M31: u32 = (1 << 31) - 1;
const BABY_BEAR: u32 = 2_013_265_921;
const KOALA_BEAR: u32 = 2_130_706_433;
/// Small primes, the small lane's ceiling, the first prime above 2^30, and the three fields.
const PRIMES: [u32; 8] = [
    2,
    3,
    46_337,
    65_537,
    1_073_741_827,
    BABY_BEAR,
    KOALA_BEAR,
    M31,
];

const SMALL_TRACES: [(&str, &[u8]); 4] = [
    (
        "eco-13",
        include_bytes!("../../research/1606-band-census/traces-small/eco-13.bandtrace"),
    ),
    (
        "katsura-12",
        include_bytes!("../../research/1606-band-census/traces-small/katsura-12.bandtrace"),
    ),
    (
        "gen-chandrasekhar-h-12",
        include_bytes!(
            "../../research/1606-band-census/traces-small/gen-chandrasekhar-h-12.bandtrace"
        ),
    ),
    (
        "mq-full-12-s0",
        include_bytes!("../../research/1606-band-census/traces-small/mq-full-12-s0.bandtrace"),
    ),
];

/// A band kernel.
#[derive(Clone, Copy, Debug)]
enum Kernel {
    Portable,
    #[cfg(target_arch = "x86_64")]
    Band(kernels::Avx2),
    #[cfg(target_arch = "x86_64")]
    Sign(kernels::Avx2),
    #[cfg(target_arch = "x86_64")]
    Hybrid(kernels::Avx2),
    #[cfg(target_arch = "x86_64")]
    Checked(kernels::Avx2),
}

impl Kernel {
    /// Every band kernel this CPU runs.
    fn all() -> Vec<Kernel> {
        #[allow(unused_mut)]
        let mut out = vec![Kernel::Portable];
        #[cfg(target_arch = "x86_64")]
        if let Some(token) = kernels::Avx2::detect() {
            out.extend([
                Kernel::Band(token),
                Kernel::Sign(token),
                Kernel::Hybrid(token),
                Kernel::Checked(token),
            ]);
        }
        out
    }

    fn name(self) -> &'static str {
        match self {
            Kernel::Portable => "band-portable",
            #[cfg(target_arch = "x86_64")]
            Kernel::Band(_) => "band",
            #[cfg(target_arch = "x86_64")]
            Kernel::Sign(_) => "band-sign",
            #[cfg(target_arch = "x86_64")]
            Kernel::Hybrid(_) => "band-hybrid",
            #[cfg(target_arch = "x86_64")]
            Kernel::Checked(_) => "band-checked",
        }
    }

    /// Whether its cells are the shipped loop's bit for bit, not only residue for residue.
    fn raw(self) -> bool {
        match self {
            #[cfg(target_arch = "x86_64")]
            Kernel::Sign(_) => false,
            _ => true,
        }
    }

    fn run(
        self,
        cells: &mut [Cell],
        pivot: &SparsePivot31,
        lanes: u8,
        negated: [u32; 4],
        f: &Field31,
    ) {
        match self {
            Kernel::Portable => kernels::band_portable(cells, pivot, negated, f),
            #[cfg(target_arch = "x86_64")]
            Kernel::Band(token) => kernels::band(cells, pivot, negated, f, token),
            #[cfg(target_arch = "x86_64")]
            Kernel::Sign(token) => kernels::band_sign(cells, pivot, negated, f, token),
            #[cfg(target_arch = "x86_64")]
            Kernel::Hybrid(token) => kernels::band_hybrid(cells, pivot, lanes, negated, f, token),
            #[cfg(target_arch = "x86_64")]
            Kernel::Checked(token) => kernels::band_checked(cells, pivot, negated, f, token),
        }
    }
}

/// Lane `k` of a band as a row of its own.
fn lane(cells: &[Cell], k: usize) -> Vec<u64> {
    cells.iter().map(|c| c.0[k]).collect()
}

/// The lanes' rows after the shipped loop has applied `pivot` to each lane `lanes` names.
fn shipped(
    cells: &[Cell],
    pivot: &SparsePivot31,
    lanes: u8,
    negated: [u32; 4],
    f: &Field31,
) -> [Vec<u64>; 4] {
    std::array::from_fn(|k| {
        let mut row = lane(cells, k);
        if lanes >> k & 1 == 1 {
            kernels::shipped(&mut row, pivot, negated[k], f);
        }
        row
    })
}

/// Asserts `cells` equal `expected` lane by lane: bit for bit when `raw`, else modulo `p`.
fn assert_lanes(name: &str, raw: bool, cells: &[Cell], expected: &[Vec<u64>; 4], p: u32) {
    for (k, row) in expected.iter().enumerate() {
        let got = lane(cells, k);
        if raw {
            assert_eq!(&got, row, "{name}, lane {k}, p = {p}");
        } else {
            let p = u64::from(p);
            for (c, (a, b)) in got.iter().zip(row).enumerate() {
                assert_eq!(a % p, b % p, "{name}, lane {k}, column {c}, p = {p}");
            }
        }
    }
}

/// The constants hold at every prime: the shipped bound's, and the sign form's multiple of `p`
/// between `(p - 1)^2` and 2^63.
#[test]
fn test_the_bounds_hold_at_every_prime() {
    for p in PRIMES {
        let f = Field31::new(p);
        let square = u128::from(p - 1).pow(2);
        assert_eq!(f.sign_multiple % u64::from(p), 0, "p = {p}");
        assert!(f.sign_multiple <= 1 << 63, "p = {p}");
        assert!(u128::from(f.sign_multiple) >= square, "p = {p}");
        // A cell below 2^63 plus one product fits a u64.
        assert!((1u128 << 63) + square <= u128::from(u64::MAX), "p = {p}");
    }
}

/// A band cell is 32 bytes on a 32-byte boundary, and so is a vector of them.
#[test]
fn test_band_cells_are_aligned() {
    assert_eq!(std::mem::size_of::<Cell>(), 32);
    assert_eq!(std::mem::align_of::<Cell>(), 32);
    let cells = vec![Cell::default(); 1000];
    assert_eq!(cells.as_ptr() as usize % 32, 0);
}

/// Edge cells against edge values and multipliers, with every set of lanes: each kernel agrees
/// with the shipped loop on each lane, and a lane a read does not name is left as it was.
#[test]
fn test_edge_cells_values_and_multipliers_agree_with_the_shipped_loop() {
    for p in PRIMES {
        let f = Field31::new(p);
        let square = u64::from(p - 1).pow(2);
        let edge_cells = [
            0,
            1,
            u64::from(p - 1),
            u64::from(p),
            square,
            f.bound / 2,
            f.bound - u64::from(p),
            f.bound - 1,
        ];
        let edge_values = [0, 1, p / 2, p - 1];
        let multipliers = [1, (p / 2).max(1), p - 1];
        // One column per (cell, value) pair; column 0 is the pivot's lead and is not touched.
        let mut cells = vec![Cell::default()];
        let (mut columns, mut values) = (Vec::new(), Vec::new());
        for i in 0..edge_cells.len() {
            for &value in &edge_values {
                columns.push(cells.len() as u32);
                values.push(value);
                // Lanes start at four different edge cells.
                cells.push(Cell(std::array::from_fn(|k| {
                    edge_cells[(i + k) % edge_cells.len()]
                })));
            }
        }
        let pivot = SparsePivot31::new(columns, values);
        for lanes in 1u8..16 {
            for &m in &multipliers {
                let negated: [u32; 4] = std::array::from_fn(|k| {
                    if lanes >> k & 1 == 1 {
                        [m, p - m.min(p - 1), 1, p - 1][k].max(1)
                    } else {
                        0
                    }
                });
                let expected = shipped(&cells, &pivot, lanes, negated, &f);
                for kernel in Kernel::all() {
                    let (name, raw) = (kernel.name(), kernel.raw());
                    // The sign form's cells are below 2^63: start it from residues.
                    let mut got: Vec<Cell> = if raw {
                        cells.clone()
                    } else {
                        cells
                            .iter()
                            .map(|c| Cell(c.0.map(|x| x % u64::from(p))))
                            .collect()
                    };
                    kernel.run(&mut got, &pivot, lanes, negated, &f);
                    assert_lanes(name, raw, &got, &expected, p);
                    for k in (0..BAND).filter(|k| lanes >> k & 1 == 0) {
                        if raw {
                            assert_eq!(lane(&got, k), lane(&cells, k), "{name}: lane {k} moved");
                        }
                    }
                }
            }
        }
    }
}

/// One cell takes 10,000 maximal products on every lane from the top of each form's range and
/// stays inside it, exactly.
#[test]
fn test_one_cell_survives_many_maximal_products() {
    for p in PRIMES {
        let f = Field31::new(p);
        let pivot = SparsePivot31::new(vec![1], vec![p - 1]);
        let negated = [p - 1; 4];
        for kernel in Kernel::all() {
            let (name, raw) = (kernel.name(), kernel.raw());
            let top = if raw { f.bound - 1 } else { (1 << 63) - 1 };
            let mut cells = vec![Cell::default(), Cell([top, top - 1, 0, 1])];
            let mut expected: [u128; 4] = cells[1].0.map(u128::from);
            for _ in 0..10_000 {
                kernel.run(&mut cells, &pivot, 0b1111, negated, &f);
                for (e, &got) in expected.iter_mut().zip(&cells[1].0) {
                    *e = (*e + u128::from(p - 1).pow(2)) % u128::from(p);
                    assert_eq!(u128::from(got) % u128::from(p), *e, "{name}, p = {p}");
                    assert!(got <= top, "{name}, p = {p}: a cell left its range");
                }
            }
        }
    }
}

/// Every kernel agrees with the shipped loop after every read of `program`, from loaded rows.
fn replay_agrees(family: &str, program: &Program) {
    let f = Field31::new(program.p);
    let mut rng = StdRng::seed_from_u64(7);
    let start: Vec<Cell> = (0..program.width)
        .map(|_| {
            Cell(std::array::from_fn(|_| {
                u64::from(rng.gen_range(0..program.p))
            }))
        })
        .collect();
    for kernel in Kernel::all() {
        let (name, raw) = (kernel.name(), kernel.raw());
        let mut cells = start.clone();
        let mut rows: [Vec<u64>; 4] = std::array::from_fn(|k| lane(&cells, k));
        for band in &program.bands {
            for read in &band.reads {
                let pivot = &program.pivots[read.pivot as usize];
                for (k, row) in rows.iter_mut().enumerate() {
                    if read.lanes >> k & 1 == 1 {
                        kernels::shipped(row, pivot, read.negated[k], &f);
                    }
                }
                kernel.run(&mut cells, pivot, read.lanes, read.negated, &f);
            }
            assert_lanes(&format!("{family}: {name}"), raw, &cells, &rows, program.p);
        }
    }
}

/// The control's cells are the shipped loop's bit for bit on a generated trace.
#[test]
fn test_the_control_is_the_shipped_loop() {
    let program = Program::synthetic(M31, 600, 40, 80, 6, 30, 3);
    let f = Field31::new(program.p);
    let mut rng = StdRng::seed_from_u64(11);
    let start: Vec<u64> = (0..program.width)
        .map(|_| u64::from(rng.gen_range(0..program.p)))
        .collect();
    let (mut a, mut b) = (start.clone(), start);
    for band in &program.bands {
        for read in &band.reads {
            let pivot = &program.pivots[read.pivot as usize];
            for k in (0..BAND).filter(|k| read.lanes >> k & 1 == 1) {
                kernels::shipped(&mut a, pivot, read.negated[k], &f);
                kernels::control(&mut b, pivot, read.negated[k], &f);
                assert_eq!(a, b);
            }
        }
    }
}

/// Generated traces at BabyBear, KoalaBear, 2^31 - 1 and a small prime replay to the shipped
/// loop's rows through every band kernel.
#[test]
fn test_generated_traces_replay_to_the_shipped_rows() {
    for (seed, p) in [BABY_BEAR, KOALA_BEAR, M31, 65_537].into_iter().enumerate() {
        let program = Program::synthetic(p, 900, 60, 120, 12, 40, seed as u64);
        assert!(program.products_by_lanes.iter().all(|&n| n > 0), "p = {p}");
        replay_agrees("synthetic", &program);
    }
}

/// #1606's four committed traces parse to the counts their capture printed and replay to the
/// shipped loop's rows through every band kernel.
#[test]
fn test_the_committed_traces_parse_and_replay_to_the_shipped_rows() {
    // (bands, pivots, products, cells), from `traces-small/traces.sha256`.
    let counts = [
        (9, 72, 58_578, 20_755),
        (4, 32, 59_286, 10_705),
        (12, 88, 29_520, 14_017),
        (3, 24, 39_244, 6_176),
    ];
    for ((family, bytes), (bands, pivots, products, cells)) in SMALL_TRACES.into_iter().zip(counts)
    {
        let program = Program::from_bytes(bytes, 1607).expect(family);
        assert_eq!(program.p, M31, "{family}");
        assert_eq!(program.bands.len(), bands, "{family}");
        assert_eq!(program.pivots.len(), pivots, "{family}");
        assert_eq!(program.products, products, "{family}");
        assert_eq!(program.width, cells, "{family}");
        assert_eq!(
            program.products_by_lanes.iter().sum::<u64>(),
            products,
            "{family}"
        );
        replay_agrees(family, &program);
    }
}

/// A read draws a multiplier in `[1, p - 1]` for each lane it names and zero for the others,
/// and the same seed draws the same ones.
#[test]
fn test_multipliers_follow_the_lanes() {
    let (_, bytes) = SMALL_TRACES[0];
    let program = Program::from_bytes(bytes, 5).expect("a committed trace");
    let again = Program::from_bytes(bytes, 5).expect("a committed trace");
    for (band, same) in program.bands.iter().zip(&again.bands) {
        assert_eq!(band, same);
        for read in &band.reads {
            assert!(read.lanes >> band.rows == 0);
            for k in 0..BAND {
                let named = read.lanes >> k & 1 == 1;
                assert_eq!(read.negated[k] != 0, named);
                assert!(read.negated[k] < program.p);
            }
        }
    }
}

/// Another magic, a cut file, trailing bytes and a prime past the lane are each refused.
#[test]
fn test_a_malformed_trace_is_refused() {
    let (_, bytes) = SMALL_TRACES[3];
    let mut other = bytes.to_vec();
    other[0] ^= 1;
    assert!(Program::from_bytes(&other, 0).is_err());
    assert!(Program::from_bytes(&bytes[..bytes.len() - 1], 0).is_err());
    let mut longer = bytes.to_vec();
    longer.push(0);
    assert!(Program::from_bytes(&longer, 0).is_err());
    let mut wide = bytes.to_vec();
    wide[8..12].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(Program::from_bytes(&wide, 0).is_err());
}
