//! Process-wide heap instrumentation for measurement binaries and isolated integration tests.
#![allow(dead_code)]

use std::{
    alloc::{GlobalAlloc, Layout, System},
    sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed},
};

enum Mode {
    Heap,
    RequestedBytes,
    ArmedCalls,
}

pub struct TrackingAllocator {
    mode: Mode,
    live: AtomicUsize,
    peak: AtomicUsize,
    calls: AtomicUsize,
    requested_bytes: AtomicUsize,
    armed: AtomicBool,
}

impl TrackingAllocator {
    const fn new(mode: Mode) -> Self {
        Self {
            mode,
            live: AtomicUsize::new(0),
            peak: AtomicUsize::new(0),
            calls: AtomicUsize::new(0),
            requested_bytes: AtomicUsize::new(0),
            armed: AtomicBool::new(false),
        }
    }

    pub const fn heap() -> Self {
        Self::new(Mode::Heap)
    }

    pub const fn requested_bytes() -> Self {
        Self::new(Mode::RequestedBytes)
    }

    pub const fn armed_calls() -> Self {
        Self::new(Mode::ArmedCalls)
    }

    /// Begin an exclusive measurement window. Other threads' allocations within it count too.
    pub fn reset_peak(&self) -> usize {
        let baseline = self.live.load(Relaxed);
        self.peak.store(baseline, Relaxed);
        baseline
    }

    pub fn peak_since(&self, baseline: usize) -> usize {
        self.peak.load(Relaxed).saturating_sub(baseline)
    }

    pub fn live(&self) -> usize {
        self.live.load(Relaxed)
    }

    /// The peak since the previous call, restarting the mark at the current live figure.
    pub fn take_peak(&self) -> usize {
        self.peak.swap(self.live.load(Relaxed), Relaxed)
    }

    pub fn allocation_totals(&self) -> (usize, usize) {
        (self.calls.load(Relaxed), self.requested_bytes.load(Relaxed))
    }

    pub fn start_counting(&self) {
        self.calls.store(0, Relaxed);
        self.armed.store(true, Relaxed);
    }

    pub fn stop_counting(&self) -> usize {
        self.armed.store(false, Relaxed);
        self.calls.load(Relaxed)
    }

    fn record_request(&self, bytes: usize) {
        match self.mode {
            Mode::RequestedBytes => {
                self.calls.fetch_add(1, Relaxed);
                self.requested_bytes.fetch_add(bytes, Relaxed);
            }
            Mode::ArmedCalls if self.armed.load(Relaxed) => {
                self.calls.fetch_add(1, Relaxed);
            }
            _ => {}
        }
    }

    fn grow(&self, bytes: usize) {
        let live = self.live.fetch_add(bytes, Relaxed) + bytes;
        self.peak.fetch_max(live, Relaxed);
    }
}

// SAFETY: All allocation operations delegate to System with the original pointer and layout.
// The counters use only atomics and cannot recursively allocate.
unsafe impl GlobalAlloc for TrackingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        self.record_request(layout.size());
        let pointer = unsafe { System.alloc(layout) };
        if matches!(self.mode, Mode::Heap) && !pointer.is_null() {
            self.grow(layout.size());
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        if matches!(self.mode, Mode::Heap) {
            self.live.fetch_sub(layout.size(), Relaxed);
        }
        unsafe { System.dealloc(pointer, layout) };
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        self.record_request(new_size);
        let moved = unsafe { System.realloc(pointer, layout, new_size) };
        if matches!(self.mode, Mode::Heap) && !moved.is_null() {
            if new_size >= layout.size() {
                self.grow(new_size - layout.size());
            } else {
                self.live.fetch_sub(layout.size() - new_size, Relaxed);
            }
        }
        moved
    }
}
