//! F4's setup on a team allocates what outlives it on the calling thread (#2555).
//!
//! A buffer a team member allocates is freed, after the member's thread has exited, into an
//! allocator arena the caller does not allocate from, so the caller cannot reuse it and the
//! process peaks higher by its size. One test in this binary, because the count is process-wide.

use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
};
use zeebra::{
    fields::Zp2147483647,
    grobner::{f4_with_options, F4Options, GradedEngine, ParallelSymbolic},
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

thread_local! {
    /// Set on the thread whose allocations are not counted.
    static CALLER: Cell<bool> = const { Cell::new(false) };
}

/// Bytes requested by every thread but the one marked [`CALLER`].
static OTHER_THREADS: AtomicUsize = AtomicUsize::new(0);

struct CountOtherThreads;

unsafe impl GlobalAlloc for CountOtherThreads {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if !CALLER.try_with(Cell::get).unwrap_or(false) {
            OTHER_THREADS.fetch_add(layout.size(), Relaxed);
        }
        System.alloc(layout)
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        System.dealloc(pointer, layout)
    }
}

#[global_allocator]
static ALLOCATOR: CountOtherThreads = CountOtherThreads;

const VARIABLES: usize = 256;
const GENERATORS: usize = 8;
const TERMS: usize = 2_000;

type Wide = MultivariatePolynomial<VARIABLES, Zp2147483647>;

/// `x_i^3` over 2,000 distinct quadratic monomials: the leads are pairwise coprime, so the run is
/// its setup and an interreduction that changes nothing.
fn generator(i: usize) -> Wide {
    let mut terms = Vec::with_capacity(TERMS + 1);
    let mut lead = [0u32; VARIABLES];
    lead[i] = 3;
    terms.push((Monomial::new(&lead), Zp2147483647::new(3 + i as u64)));
    let mut written = 0;
    'pairs: for a in 0..VARIABLES {
        for b in a + 1..VARIABLES {
            if written == TERMS {
                break 'pairs;
            }
            let mut exponents = [0u32; VARIABLES];
            exponents[a] = 1;
            exponents[(b + 7 * i) % VARIABLES] += 1;
            terms.push((
                Monomial::new(&exponents),
                Zp2147483647::new((1 + written + i) as u64),
            ));
            written += 1;
        }
    }
    Wide::new(&terms)
}

/// Setting a 16 MiB input up on four workers, the three spawned members allocate under a quarter
/// of the input's bytes: their sort scratch, and neither the monic copies nor the sorted terms.
#[test]
fn a_team_setup_leaves_its_copies_to_the_calling_thread() {
    CALLER.set(true);
    let system: Vec<Wide> = (0..GENERATORS).map(generator).collect();
    let input_bytes: usize = system
        .iter()
        .map(|p| p.terms().len() * std::mem::size_of::<Monomial<VARIABLES>>())
        .sum();
    assert!(input_bytes >= 8 << 20, "the input is set up on a team");
    let options = F4Options::default().configured(|o| {
        o.reduction.graded_engine = GradedEngine::Conventional;
        o.parallel.symbolic = ParallelSymbolic::Auto { max_workers: 4 };
    });

    let before = OTHER_THREADS.load(Relaxed);
    let (basis, _) = f4_with_options(&system, MonomialOrder::GradedReverseLexicographic, &options)
        .expect("the run completes");
    let other_threads = OTHER_THREADS.load(Relaxed) - before;

    assert_eq!(basis.len(), GENERATORS);
    assert!(
        other_threads < input_bytes / 4,
        "team members allocated {other_threads} bytes setting up {input_bytes} bytes of input"
    );
}
