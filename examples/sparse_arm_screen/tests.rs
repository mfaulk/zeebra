//! Every variant against the shipped loop: bit for bit where the cell representative is the
//! shipped one, residue for residue where it is not, at the edges of every bound the proofs use.
use super::kernels::{self, Field31, FOLD_MAX, M31};
use super::sample::{self, Sample, Trace};
use rand::{rngs::StdRng, Rng, SeedableRng};
use zeebra::linalg::lane::SparsePivot31;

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

/// The variants whose cells must equal the shipped loop's bit for bit, given `ordinal`.
fn raw_variants(
    cells: &[u64],
    pivot: &SparsePivot31,
    negated: u32,
    ordinal: u32,
    f: &Field31,
) -> Vec<(&'static str, Vec<u64>)> {
    let run = |k: &dyn Fn(&mut [u64])| {
        let mut c = cells.to_vec();
        k(&mut c);
        c
    };
    #[allow(unused_mut)]
    let mut out = vec![
        ("control", run(&|c| kernels::control(c, pivot, negated, f))),
        ("tight", run(&|c| kernels::tight(c, pivot, negated, f))),
        (
            "uncorrected",
            run(&|c| kernels::windowed(c, pivot, negated, ordinal, f)),
        ),
    ];
    #[cfg(target_arch = "x86_64")]
    if let Some(token) = kernels::Avx2::detect() {
        out.push((
            "gather",
            run(&|c| kernels::gather(c, pivot, negated, f, token)),
        ));
    }
    out
}

fn shipped(cells: &[u64], pivot: &SparsePivot31, negated: u32, f: &Field31) -> Vec<u64> {
    let mut c = cells.to_vec();
    kernels::shipped(&mut c, pivot, negated, f);
    c
}

/// The shipped constants, the window and the grobx bound hold at every prime, and the window is
/// exact: one more uncorrected product could reach `bound`.
#[test]
fn test_bounds_hold_at_every_prime() {
    for p in PRIMES {
        let f = Field31::new(p);
        let (square, bound) = (u128::from(p - 1).pow(2), u128::from(f.bound));
        let k = u128::from(f.window);
        assert!(u128::from(p - 1) + k * square < bound, "{p}");
        if f.window < u32::MAX {
            assert!(u128::from(p - 1) + (k + 1) * square >= bound, "{p}");
        }
        if [BABY_BEAR, KOALA_BEAR, M31].contains(&p) {
            assert_eq!(f.window, 3, "{p}");
        }
        assert_eq!(f.p2, i64::from(p) * i64::from(p));
    }
}

/// The fold's two halves at their extremes, its maximum, and the products a row can take.
#[test]
fn test_fold_bounds() {
    let square = u64::from(M31 - 1).pow(2);
    assert_eq!(square, (1 << 62) - (1 << 33) + 4);
    assert_eq!(square >> 31, (1 << 31) - 4);
    assert!(kernels::fold_product(square) <= FOLD_MAX);
    let mut rng = StdRng::seed_from_u64(1);
    for _ in 0..1_000_000 {
        let t = u64::from(rng.gen_range(0..M31)) * u64::from(rng.gen_range(1..M31));
        let folded = kernels::fold_product(t);
        assert!(folded <= FOLD_MAX);
        assert_eq!(folded % u64::from(M31), t % u64::from(M31));
    }
    // A row takes fewer applications than it has columns, below 2^32.
    assert!(kernels::fold_cannot_overflow((1 << 32) - 2));
    assert!(!kernels::fold_cannot_overflow(1 << 33));
}

/// Cells and entries at every edge the bounds name, every variant, every prime.
#[test]
fn test_variants_agree_at_the_edges() {
    for p in PRIMES {
        let f = Field31::new(p);
        let edge_cells: Vec<u64> = [
            0,
            1,
            u64::from(p) - 1,
            u64::from(p),
            u64::from(p - 1).pow(2),
            f.bound / 2,
            f.bound - u64::from(p),
            f.bound - 1,
        ]
        .into_iter()
        .filter(|&c| c < f.bound)
        .collect();
        let edge_values = [0, 1, p / 2, p - 1];
        let negateds = [1, p / 2, p - 1];
        // Every cell edge beside every value edge, in one pivot with a gap in its columns.
        let mut columns = Vec::new();
        let mut values = Vec::new();
        let mut cells = Vec::new();
        for &c in &edge_cells {
            for &v in &edge_values {
                columns.push(cells.len() as u32 + 1);
                values.push(v);
                cells.extend([7 % u64::from(p), c]);
            }
        }
        let pivot = SparsePivot31::new(columns, values);
        for &negated in &negateds {
            if negated == 0 {
                continue;
            }
            let want = shipped(&cells, &pivot, negated, &f);
            assert!(want.iter().all(|&c| c < f.bound));
            for (name, got) in raw_variants(&cells, &pivot, negated, f.window, &f) {
                assert_eq!(got, want, "{name} at {p}, negated {negated}");
            }
            // The residue variants, on cells their invariants admit.
            let grobx_cells: Vec<u64> = cells.iter().map(|&c| c % f.p2 as u64).collect();
            let mut g = grobx_cells.clone();
            kernels::grobx(&mut g, &pivot, negated, &f);
            for (k, (&got, &w)) in g.iter().zip(&want).enumerate() {
                assert!((got as i64) >= 0 && (got as i64) < f.p2);
                assert_eq!(
                    got % u64::from(p),
                    w % u64::from(p),
                    "grobx at {p}, cell {k}"
                );
            }
            if p == M31 {
                let mut folded = cells.clone();
                kernels::fold(&mut folded, &pivot, negated);
                for (&got, &w) in folded.iter().zip(&want) {
                    assert_eq!(got % u64::from(p), w % u64::from(p), "fold");
                }
            }
        }
    }
}

/// The uncorrected window at its edge: a row loaded at `p - 1` takes `window` maximal products
/// uncorrected and equals the shipped loop bit for bit, below `bound`.
#[test]
fn test_window_edge_is_bit_identical() {
    for p in PRIMES {
        let f = Field31::new(p);
        let pivot = SparsePivot31::new(vec![0, 1], vec![p - 1, p - 1]);
        let mut want = vec![u64::from(p) - 1; 2];
        let mut got = want.clone();
        for ordinal in 0..f.window.min(64) {
            kernels::shipped(&mut want, &pivot, p - 1, &f);
            kernels::windowed(&mut got, &pivot, p - 1, ordinal, &f);
            assert_eq!(got, want, "{p} at ordinal {ordinal}");
            assert!(got.iter().all(|&c| c < f.bound));
        }
    }
}

/// One cell takes many maximal products: the raw variants stay equal to the shipped loop at
/// every step, grobx stays in `[0, p^2)` with the same residue, and the fold equals a `u128`
/// reference with no correction at all.
#[test]
fn test_many_maximal_products_on_one_cell() {
    for p in PRIMES {
        let f = Field31::new(p);
        let pivot = SparsePivot31::new(vec![0], vec![p - 1]);
        let mut want = vec![f.bound - 1];
        let mut raw: Vec<Vec<u64>> = vec![want.clone(); 3];
        // bound and p^2 are both multiples of p, so both start at residue -1.
        let mut g = vec![(f.p2 - 1) as u64];
        let mut reference = u128::from(f.bound - 1);
        for _ in 0..10_000 {
            kernels::shipped(&mut want, &pivot, p - 1, &f);
            kernels::control(&mut raw[0], &pivot, p - 1, &f);
            kernels::tight(&mut raw[1], &pivot, p - 1, &f);
            kernels::windowed(&mut raw[2], &pivot, p - 1, u32::MAX, &f);
            kernels::grobx(&mut g, &pivot, p - 1, &f);
            reference += u128::from(p - 1).pow(2);
            for r in &raw {
                assert_eq!(r, &want, "{p}");
            }
            assert!(want[0] < f.bound);
            assert_eq!(
                u128::from(want[0]) % u128::from(p),
                reference % u128::from(p)
            );
            assert!((g[0] as i64) >= 0 && (g[0] as i64) < f.p2);
            assert_eq!(g[0] % u64::from(p), want[0] % u64::from(p));
        }
    }
    let pivot = SparsePivot31::new(vec![0], vec![M31 - 1]);
    let mut cell = vec![u64::from(M31) - 1];
    let mut reference = u128::from(M31 - 1);
    for _ in 0..1_000_000 {
        kernels::fold(&mut cell, &pivot, M31 - 1);
        reference += u128::from(kernels::fold_product(u64::from(M31 - 1).pow(2)));
    }
    assert_eq!(u128::from(cell[0]), reference);
    assert_eq!(
        u128::from(cell[0]) % u128::from(M31),
        (u128::from(M31 - 1) + 1_000_000 * u128::from(M31 - 1).pow(2)) % u128::from(M31)
    );
}

/// Replays `sample` row by row as the engine runs it, each row loaded into cells below `p`, and
/// checks every variant against the shipped loop after every application.
fn replay_agrees(sample: &Sample, rows: usize) {
    let f = Field31::new(sample.p);
    let mut short = sample.clone();
    short.rows.truncate(rows);
    let trace = Trace::new(&short, 7);
    let mut rng = StdRng::seed_from_u64(11);
    let p = u64::from(sample.p);
    let load = |rng: &mut StdRng| -> Vec<u64> {
        (0..trace.width)
            .map(|_| {
                if rng.gen_bool(0.5) {
                    rng.gen_range(0..p)
                } else {
                    0
                }
            })
            .collect()
    };
    let (mut want, mut raw, mut g, mut folded) = (vec![], vec![], vec![], vec![]);
    // The band's four rows, and the shipped loop on each alone with that row's multiplier.
    let (mut band, mut lanes): (Vec<[i64; 4]>, Vec<Vec<u64>>) = (vec![], vec![]);
    for a in &trace.applications {
        if a.row_start {
            want = load(&mut rng);
            raw = vec![want.clone(); 3];
            g = want.clone();
            folded = want.clone();
            lanes = (0..4).map(|_| load(&mut rng)).collect();
            band = (0..trace.width)
                .map(|c| std::array::from_fn(|k| lanes[k][c] as i64))
                .collect();
        }
        let pivot = &trace.pivots[a.pivot as usize];
        kernels::shipped(&mut want, pivot, a.negated, &f);
        kernels::control(&mut raw[0], pivot, a.negated, &f);
        kernels::tight(&mut raw[1], pivot, a.negated, &f);
        kernels::windowed(&mut raw[2], pivot, a.negated, a.ordinal, &f);
        kernels::grobx(&mut g, pivot, a.negated, &f);
        kernels::fold(&mut folded, pivot, a.negated);
        kernels::grobx_band(&mut band, pivot, a.band, &f);
        for (k, lane) in lanes.iter_mut().enumerate() {
            kernels::shipped(lane, pivot, a.band[k], &f);
        }
        for r in &raw {
            assert_eq!(r, &want);
        }
        #[cfg(target_arch = "x86_64")]
        if let Some(token) = kernels::Avx2::detect() {
            // The gather step from the state the shipped loop reached, against its next step.
            let mut v = want.clone();
            kernels::gather(&mut v, pivot, a.negated, &f, token);
            assert_eq!(v, shipped(&want, pivot, a.negated, &f));
        }
        for c in pivot.columns() {
            let c = *c as usize;
            assert!(want[c] < f.bound);
            assert_eq!(g[c] % p, want[c] % p);
            assert!((g[c] as i64) < f.p2);
            if sample.p == M31 {
                assert_eq!(folded[c] % p, want[c] % p);
            }
            for (k, lane) in lanes.iter().enumerate() {
                assert!((0..f.p2).contains(&band[c][k]));
                assert_eq!(band[c][k] as u64 % p, lane[c] % p);
            }
        }
    }
}

#[test]
fn test_variants_agree_on_a_synthetic_sample() {
    for p in [BABY_BEAR, M31] {
        replay_agrees(&sample::synthetic(p, 200, 40, 30, 3), 40);
    }
}

/// The committed samples (`research/1572-sparse-arm-screen/`): they parse, are at 2^31 - 1, and
/// every variant agrees with the shipped loop on their first rows.
#[test]
fn test_variants_agree_on_the_committed_samples() {
    for family in ["eco-13", "katsura-12"] {
        let path = format!(
            "{}/research/1572-sparse-arm-screen/{family}.sample",
            env!("CARGO_MANIFEST_DIR")
        );
        let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
        let sample = Sample::from_bytes(&bytes).expect("a sample");
        assert_eq!(sample.p, M31);
        assert!(sample.products() > 0);
        assert_eq!(sample.to_bytes(), bytes);
        replay_agrees(&sample, 24);
    }
}

#[test]
fn test_sample_round_trips_and_refuses_corruption() {
    let sample = sample::synthetic(M31, 50, 10, 8, 5);
    let bytes = sample.to_bytes();
    assert_eq!(Sample::from_bytes(&bytes), Ok(sample));
    assert!(Sample::from_bytes(&bytes[..bytes.len() - 1]).is_err());
    assert!(Sample::from_bytes(b"ZB1572S0").is_err());
    let mut longer = bytes.clone();
    longer.push(0);
    assert!(Sample::from_bytes(&longer).is_err());
}

/// The capture keeps whole rows in order and its ordinals count every arm's applications.
#[cfg(feature = "research-lane-census")]
#[test]
fn test_capture_is_deterministic() {
    let (a, total) = sample::capture("eco-10", 500, 16, 20_000).expect("a family");
    let (b, _) = sample::capture("eco-10", 500, 16, 20_000).expect("a family");
    assert_eq!(a, b);
    assert!(a.products() > 0 && a.products() < total);
    replay_agrees(&a, 10);
}
