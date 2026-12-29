//! #2603: a caller's stop, read by the serial elimination kernels between rows.
//!
//! F4 hands its kernels the flag its wall-time watchdog sets (#1867), so a kernel that reads it
//! once a row returns within a row of the wall passing. Without a wall the stop is [`Stop::NEVER`]
//! and a read is a branch on `None`.

use std::sync::atomic::{AtomicBool, Ordering};

/// A flag a kernel reads between rows, and returns [`Halt::Stopped`] once it is set.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Stop<'a>(Option<&'a AtomicBool>);

impl<'a> Stop<'a> {
    /// No stop: what every public entry point passes.
    pub(crate) const NEVER: Self = Self(None);

    /// A stop that `flag` requests.
    pub(crate) fn on(flag: &'a AtomicBool) -> Self {
        Self(Some(flag))
    }

    /// The flag, for a kernel on workers that takes one directly.
    pub(crate) fn flag(self) -> Option<&'a AtomicBool> {
        self.0
    }

    /// Whether the stop has been requested: one relaxed load, or nothing without a flag.
    #[inline(always)]
    pub(crate) fn requested(self) -> bool {
        self.0.is_some_and(|flag| flag.load(Ordering::Relaxed))
    }
}

/// Why a stoppable kernel returned without finishing. The matrix is then partially reduced and
/// must not be read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Halt {
    /// The live entry count that crossed the kernel's budget.
    Entries(usize),
    /// The caller's [`Stop`] was requested.
    Stopped,
}

impl From<usize> for Halt {
    fn from(entries: usize) -> Self {
        Self::Entries(entries)
    }
}

impl Halt {
    /// The entry count of a kernel run under [`Stop::NEVER`], which cannot stop.
    pub(crate) fn entries(self) -> usize {
        match self {
            Self::Entries(entries) => entries,
            Self::Stopped => unreachable!("a kernel stopped under Stop::NEVER"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_never_is_never_requested_and_a_flag_is_read_when_set() {
        assert!(!Stop::NEVER.requested());
        let flag = AtomicBool::new(false);
        let stop = Stop::on(&flag);
        assert!(!stop.requested());
        flag.store(true, Ordering::Relaxed);
        assert!(stop.requested());
        assert_eq!(Halt::from(7), Halt::Entries(7));
        assert_eq!(Halt::Entries(7).entries(), 7);
    }
}
