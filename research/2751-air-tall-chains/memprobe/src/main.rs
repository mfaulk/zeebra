//! #2751 scratch probe: the AIR chain's library call alone, with its physical-footprint peak.
//! `memprobe DIR HEIGHT WORKERS` builds the bound chain with air_chain's own lowering, drops the
//! witness, records the footprint, then runs conventional F4 under the adaptive dispatcher while a
//! thread polls `proc_pid_rusage` every 2 ms. One JSON line.
use std::{env, path::Path, sync::atomic::{AtomicBool, AtomicU64, Ordering}, sync::Arc, time::{Duration, Instant}};
use zeebra::grobner::{f4_reported, F4Options, F4Parallel, GradedEngine, ParallelForward, ParallelSymbolic};
use zeebra::MonomialOrder;

#[path = "<zeebra checkout>/examples/support/air_chain_system.rs"]
mod air_chain_system;
use air_chain_system::{bound_chain, PUBLIC, WIDTH};

fn footprint() -> u64 {
    unsafe {
        let mut info: libc::rusage_info_v2 = std::mem::zeroed();
        let r = libc::proc_pid_rusage(libc::getpid(), libc::RUSAGE_INFO_V2,
            &mut info as *mut _ as *mut libc::rusage_info_t);
        if r == 0 { info.ri_phys_footprint } else { 0 }
    }
}

fn run<const N: usize>(dir: &Path, height: usize, workers: usize) {
    let (system, _witness) = bound_chain::<N>(dir, height);
    let terms: usize = system.iter().map(|p| p.terms().len()).sum();
    let before = footprint();
    let mut options = F4Options::recommended();
    options.reduction.graded_engine = GradedEngine::Adaptive;
    options.parallel = F4Parallel {
        forward: if workers == 1 { ParallelForward::Serial } else { ParallelForward::Auto { max_workers: workers } },
        symbolic: if workers == 1 { ParallelSymbolic::Serial } else { ParallelSymbolic::Auto { max_workers: workers } },
        ..options.parallel
    };
    let peak = Arc::new(AtomicU64::new(before));
    let stop = Arc::new(AtomicBool::new(false));
    let (p2, s2) = (peak.clone(), stop.clone());
    let sampler = std::thread::spawn(move || while !s2.load(Ordering::Relaxed) {
        p2.fetch_max(footprint(), Ordering::Relaxed);
        std::thread::sleep(Duration::from_millis(2));
    });
    let started = Instant::now();
    let (result, statistics) = f4_reported(&system, MonomialOrder::GradedReverseLexicographic, &options);
    let call_ns = started.elapsed().as_nanos();
    stop.store(true, Ordering::Relaxed);
    sampler.join().unwrap();
    let basis = result.map(|b| b.len()).unwrap_or(0);
    println!("{{\"height\":{height},\"workers\":{workers},\"variables\":{N},\"input_terms\":{terms},\"call_ns\":{call_ns},\"footprint_before\":{before},\"footprint_peak\":{},\"basis_elements\":{basis},\"batches\":{},\"total_columns\":{},\"initial_nonzeros\":{},\"pair_candidates\":{},\"max_live_nonzeros\":{},\"route\":\"{}\"}}",
        peak.load(Ordering::Relaxed), statistics.batches, statistics.total_columns,
        statistics.total_initial_nonzeros, statistics.pair_update.candidates, statistics.max_live_nonzeros,
        statistics.graded_route.as_ref().map_or("none".to_string(), |r| format!("{:?}", r.route)));
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let dir = Path::new(&a[1]);
    let w: usize = a[3].parse().unwrap();
    match a[2].as_str() {
        "1" => run::<{ PUBLIC + WIDTH }>(dir, 1, w),
        "2" => run::<{ PUBLIC + 2 * WIDTH }>(dir, 2, w),
        "3" => run::<{ PUBLIC + 3 * WIDTH }>(dir, 3, w),
        "4" => run::<{ PUBLIC + 4 * WIDTH }>(dir, 4, w),
        "5" => run::<{ PUBLIC + 5 * WIDTH }>(dir, 5, w),
        "6" => run::<{ PUBLIC + 6 * WIDTH }>(dir, 6, w),
        "7" => run::<{ PUBLIC + 7 * WIDTH }>(dir, 7, w),
        "8" => run::<{ PUBLIC + 8 * WIDTH }>(dir, 8, w),
        _ => panic!("height 1 to 8"),
    }
}
