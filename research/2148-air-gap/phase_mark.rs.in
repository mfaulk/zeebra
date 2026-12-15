// #2148 scratch instrument: CLOCK_MONOTONIC phase marks, joined to `perf record -k mono` samples.
// Copied into a scratch tree by `mark.py`; never built from the repository.
use std::sync::Mutex;

static LOG: Mutex<Vec<(u64, &'static str)>> = Mutex::new(Vec::new());

pub fn mark(tag: &'static str) {
    let mut ts = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut ts) };
    let ns = ts.tv_sec as u64 * 1_000_000_000 + ts.tv_nsec as u64;
    LOG.lock().unwrap().push((ns, tag));
}

pub fn dump() {
    if let Ok(path) = std::env::var("ZB_PHASE_LOG") {
        use std::io::Write;
        let mut out = std::fs::File::create(path).unwrap();
        for (ns, tag) in LOG.lock().unwrap().iter() {
            writeln!(out, "{ns} {tag}").unwrap();
        }
    }
}
