// Timing helpers the measurement examples share (#1300), included with
// `#[path = "support/timing.rs"] mod timing;`. Each example uses only some of them.
#![allow(dead_code)]

use std::time::Duration;

/// `d` in milliseconds.
pub fn millis(d: Duration) -> f64 {
    d.as_secs_f64() * 1e3
}

/// The median: the middle value, or the mean of the two middle values of an even count.
pub fn median(values: impl AsRef<[f64]>) -> f64 {
    let mut sorted = values.as_ref().to_vec();
    sorted.sort_by(|a, b| a.partial_cmp(b).expect("no NaN in a measurement"));
    let n = sorted.len();
    if n % 2 == 1 {
        sorted[n / 2]
    } else {
        (sorted[n / 2 - 1] + sorted[n / 2]) / 2.0
    }
}

/// The upper median: the value at index `len / 2` once sorted, which is the median of an odd
/// count and the larger middle value of an even one.
pub fn upper_median<T: Copy + PartialOrd>(values: impl AsRef<[T]>) -> T {
    let mut sorted = values.as_ref().to_vec();
    sorted.sort_by(|a, b| a.partial_cmp(b).expect("no NaN in a measurement"));
    sorted[sorted.len() / 2]
}
