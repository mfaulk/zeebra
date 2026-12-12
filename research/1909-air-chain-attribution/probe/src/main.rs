//! #1909 scratch probe: grobx's grevlex basis on an msolve-format input, with the switches the
//! driver does not expose. `grobx-probe FILE workers echelon(0|1) signatures(0|1) exact(0|1)`.
//! Prints the report, then one `probe` line with the stats, the call's seconds and the basis size.
use std::{env, fs, num::NonZeroUsize, time::Instant};

#[global_allocator]
static GLOBAL: grobx::Allocator = grobx::Allocator;

fn main() {
    let a: Vec<String> = env::args().collect();
    let text = fs::read_to_string(&a[1]).expect("read input");
    let workers: usize = a[2].parse().unwrap();
    let flag = |i: usize| a[i] == "1";
    let mut params = grobx::Params::new(
        grobx::MonomialOrder::Grevlex,
        grobx::Threads::Count(NonZeroUsize::new(workers).unwrap()),
        0,
    );
    let o = &mut params.options;
    o.report = true;
    o.echelon = flag(3);
    o.signatures = flag(4);
    o.exact_reduction = flag(5);
    let start = Instant::now();
    let r = grobx::groebner(&text, &params);
    let secs = start.elapsed().as_secs_f64();
    match r {
        Ok(out) => {
            if let Some(rep) = &out.report {
                print!("{rep}");
            }
            let elements = out.basis.split(',').filter(|s| !s.trim().is_empty()).count();
            println!(
                "probe echelon={} signatures={} exact={} workers={workers} secs={secs:.4} rounds={} reduced={} zero={} elements={elements}",
                a[3], a[4], a[5], out.stats.rounds, out.stats.reduced, out.stats.zero
            );
        }
        Err(e) => println!("probe error {e}"),
    }
}
