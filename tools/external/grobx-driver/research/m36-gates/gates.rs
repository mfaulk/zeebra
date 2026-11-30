//! #1332 (M36): grobx's random tests closed, the exact control arm for scores Q2 and Q4.
//!
//! Copied into the research workspace's private grobx source by `overlay.py`; never part of the
//! MIT library. One gate closes every random test: the plain run's combinations
//! (`matrix::combines_rows`), the signature run's zero tests (`matrix::tests_rows`), the GF(2)
//! sketches (`matrix::sketches`, `f4::plain_sketches`) and a learn run's tests (`f4::learn_tests`).
//! Every coefficient or sketch word drawn from a `Combine` is counted, so a caller can check that
//! a closed gate drew none.

use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

static RANDOM: AtomicBool = AtomicBool::new(true);
static DRAWS: AtomicU64 = AtomicU64::new(0);
static CALL: Mutex<()> = Mutex::new(());

/// Runs `f` with the random tests open (`random`) or closed, and returns its value and the
/// number of random draws it took. Calls are serialized; the gate reopens when `f` returns or
/// unwinds.
pub fn capture<T>(random: bool, f: impl FnOnce() -> T) -> (T, u64) {
    let _call = CALL
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    struct Reopen;
    impl Drop for Reopen {
        fn drop(&mut self) {
            RANDOM.store(true, Ordering::SeqCst);
        }
    }
    let reopen = Reopen;
    RANDOM.store(random, Ordering::SeqCst);
    DRAWS.store(0, Ordering::SeqCst);
    let value = f();
    let draws = DRAWS.load(Ordering::SeqCst);
    drop(reopen);
    (value, draws)
}

/// Whether the random tests are open.
pub(crate) fn random() -> bool {
    RANDOM.load(Ordering::Relaxed)
}

/// Counts one draw from a `Combine`.
pub(crate) fn drew() {
    DRAWS.fetch_add(1, Ordering::Relaxed);
}

#[cfg(test)]
mod tests {
    use super::*;

    // The gate is scoped: closed inside `capture(false, ..)`, open again after, even on unwind.
    #[test]
    fn the_gate_is_scoped_and_counts_draws() {
        let ((), draws) = capture(false, || {
            assert!(!random());
            drew();
            drew();
        });
        assert_eq!(draws, 2);
        assert!(random());
        let ((), draws) = capture(true, || assert!(random()));
        assert_eq!(draws, 0);
        let _ = std::panic::catch_unwind(|| capture(false, || panic!("stop")));
        assert!(random());
    }
}
