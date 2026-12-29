//! TEMPORARY (#2596): which of product_of_factors' allocations straddle a 16 KB page, per n.
use rand::{prelude::StdRng, SeedableRng};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Instant;
use zeebra::{fields::KoalaBear, product_of_factors_unstable, FiniteField};

struct Logging;
static ON: AtomicBool = AtomicBool::new(false);
static COUNT: AtomicUsize = AtomicUsize::new(0);
static LOG: [AtomicUsize; 512] = [const { AtomicUsize::new(0) }; 512];

unsafe impl GlobalAlloc for Logging {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(layout) };
        record(p, layout.size());
        p
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let p = unsafe { System.alloc_zeroed(layout) };
        record(p, layout.size());
        p
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new: usize) -> *mut u8 {
        let p = unsafe { System.realloc(ptr, layout, new) };
        record(p, new);
        p
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

fn record(p: *mut u8, size: usize) {
    if ON.load(Ordering::Relaxed) {
        let i = COUNT.fetch_add(1, Ordering::Relaxed);
        if 2 * i + 1 < LOG.len() {
            LOG[2 * i].store(p as usize, Ordering::Relaxed);
            LOG[2 * i + 1].store(size, Ordering::Relaxed);
        }
    }
}

#[global_allocator]
static GLOBAL: Logging = Logging;

fn main() {
    for n in 40..=48usize {
        let mut rng = StdRng::seed_from_u64(0x1625 ^ 0x0560 ^ n as u64);
        let zeros: Vec<KoalaBear> = (0..n).map(|_| KoalaBear::random(&mut rng)).collect();
        // Warm the allocator into its steady state, then log one call.
        for _ in 0..1000 {
            std::hint::black_box(product_of_factors_unstable(&zeros));
        }
        COUNT.store(0, Ordering::Relaxed);
        ON.store(true, Ordering::Relaxed);
        std::hint::black_box(product_of_factors_unstable(&zeros));
        ON.store(false, Ordering::Relaxed);
        let start = Instant::now();
        for _ in 0..20000 {
            std::hint::black_box(product_of_factors_unstable(&zeros));
        }
        let ns = start.elapsed().as_nanos() as f64 / 20000.0;
        let count = COUNT.load(Ordering::Relaxed).min(LOG.len() / 2);
        let mut straddles = Vec::new();
        for i in 0..count {
            let (p, size) = (
                LOG[2 * i].load(Ordering::Relaxed),
                LOG[2 * i + 1].load(Ordering::Relaxed),
            );
            if size > 0 && p / 16384 != (p + size - 1) / 16384 {
                straddles.push(format!("#{i} {size} B at page offset {}", p % 16384));
            }
        }
        println!("n={n} {ns:.0} ns, {count} allocations, straddling a 16 KB page: {straddles:?}");
        let mut all = String::new();
        for i in 0..count {
            let (p, size) = (
                LOG[2 * i].load(Ordering::Relaxed),
                LOG[2 * i + 1].load(Ordering::Relaxed),
            );
            all.push_str(&format!(" {size}@{:x}", p));
        }
        println!("   {all}");
    }
}
