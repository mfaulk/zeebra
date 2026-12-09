//! Process-wide heap instrumentation for measurement binaries and isolated integration tests.
#![allow(dead_code)]

use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
    sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed},
};

enum Mode {
    Heap,
    HeapByThread,
    RequestedBytes,
    ArmedCalls,
}

pub struct TrackingAllocator {
    mode: Mode,
    live: AtomicUsize,
    peak: AtomicUsize,
    others_live: AtomicUsize,
    others_peak: AtomicUsize,
    others_at_peak: AtomicUsize,
    calls: AtomicUsize,
    requested_bytes: AtomicUsize,
    armed: AtomicBool,
}

thread_local! {
    // Const-initialized and without a destructor, so reading it inside the allocator allocates
    // nothing.
    static IS_CALLER: Cell<bool> = const { Cell::new(false) };
}

/// The live byte counts when a call began (`TrackingAllocator::begin_call`).
pub struct CallWindow {
    total: usize,
    others: usize,
}

/// Heap peaks over a call, in bytes above what was live when it began.
pub struct CallPeaks {
    pub total: usize,
    /// The peak of the blocks allocated on threads other than the caller's.
    pub others: usize,
    /// What those blocks held when the total last set its peak. The two counters are read
    /// apart, so under concurrent allocation this is close, not exact.
    pub others_at_total_peak: usize,
}

/// Bytes before each block in `HeapByThread` mode, holding whether the caller allocated it.
fn header(layout: Layout) -> usize {
    layout.align().max(8)
}

impl TrackingAllocator {
    const fn new(mode: Mode) -> Self {
        Self {
            mode,
            live: AtomicUsize::new(0),
            peak: AtomicUsize::new(0),
            others_live: AtomicUsize::new(0),
            others_peak: AtomicUsize::new(0),
            others_at_peak: AtomicUsize::new(0),
            calls: AtomicUsize::new(0),
            requested_bytes: AtomicUsize::new(0),
            armed: AtomicBool::new(false),
        }
    }

    pub const fn heap() -> Self {
        Self::new(Mode::Heap)
    }

    /// The heap count, split by whether the thread that allocated a block is the one that
    /// called `begin_call`. A block keeps its side until it is freed, whichever thread frees or
    /// grows it. Each block carries a header of its alignment (at least 8 bytes), which is not
    /// counted.
    pub const fn heap_by_thread() -> Self {
        Self::new(Mode::HeapByThread)
    }

    /// Mark this thread as the caller and begin a measurement window on both counts.
    pub fn begin_call(&self) -> CallWindow {
        IS_CALLER.with(|c| c.set(true));
        let window = CallWindow {
            total: self.live.load(Relaxed),
            others: self.others_live.load(Relaxed),
        };
        self.peak.store(window.total, Relaxed);
        self.others_peak.store(window.others, Relaxed);
        self.others_at_peak.store(window.others, Relaxed);
        window
    }

    pub fn call_peaks(&self, window: &CallWindow) -> CallPeaks {
        CallPeaks {
            total: self.peak.load(Relaxed).saturating_sub(window.total),
            others: self.others_peak.load(Relaxed).saturating_sub(window.others),
            others_at_total_peak: self
                .others_at_peak
                .load(Relaxed)
                .saturating_sub(window.others),
        }
    }

    pub fn others_live(&self, window: &CallWindow) -> usize {
        self.others_live.load(Relaxed).saturating_sub(window.others)
    }

    fn grow_side(&self, bytes: usize, caller: bool) {
        let others = if caller {
            self.others_live.load(Relaxed)
        } else {
            let others = self.others_live.fetch_add(bytes, Relaxed) + bytes;
            self.others_peak.fetch_max(others, Relaxed);
            others
        };
        let live = self.live.fetch_add(bytes, Relaxed) + bytes;
        if self.peak.fetch_max(live, Relaxed) < live {
            self.others_at_peak.store(others, Relaxed);
        }
    }

    fn shrink_side(&self, bytes: usize, caller: bool) {
        if !caller {
            self.others_live.fetch_sub(bytes, Relaxed);
        }
        self.live.fetch_sub(bytes, Relaxed);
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

impl TrackingAllocator {
    /// The layout `System` sees for a block of `layout` with its header in front.
    fn with_header(layout: Layout, size: usize) -> Option<Layout> {
        Layout::from_size_align(size.checked_add(header(layout))?, layout.align()).ok()
    }

    unsafe fn alloc_tagged(&self, layout: Layout) -> *mut u8 {
        let Some(full) = Self::with_header(layout, layout.size()) else {
            return std::ptr::null_mut();
        };
        let base = unsafe { System.alloc(full) };
        if base.is_null() {
            return base;
        }
        let caller = IS_CALLER.with(Cell::get);
        // SAFETY: `base` starts a block of at least `header(layout)` >= 1 bytes.
        unsafe { base.write(caller as u8) };
        self.grow_side(layout.size(), caller);
        // SAFETY: the block is `header(layout)` bytes longer than the caller's size.
        unsafe { base.add(header(layout)) }
    }

    unsafe fn dealloc_tagged(&self, pointer: *mut u8, layout: Layout) {
        // SAFETY: `pointer` came from `alloc_tagged` or `realloc_tagged` with this alignment,
        // so its header sits `header(layout)` bytes before it and its first byte is the side.
        let base = unsafe { pointer.sub(header(layout)) };
        let caller = unsafe { base.read() } != 0;
        self.shrink_side(layout.size(), caller);
        let full = Self::with_header(layout, layout.size()).expect("the block was allocated");
        unsafe { System.dealloc(base, full) };
    }

    unsafe fn realloc_tagged(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let Some(new_full) = Self::with_header(layout, new_size) else {
            return std::ptr::null_mut();
        };
        // SAFETY: as in `dealloc_tagged`. `System.realloc` keeps the alignment and copies the
        // header with the block's prefix.
        let base = unsafe { pointer.sub(header(layout)) };
        let caller = unsafe { base.read() } != 0;
        let full = Self::with_header(layout, layout.size()).expect("the block was allocated");
        let moved = unsafe { System.realloc(base, full, new_full.size()) };
        if moved.is_null() {
            return moved;
        }
        if new_size >= layout.size() {
            self.grow_side(new_size - layout.size(), caller);
        } else {
            self.shrink_side(layout.size() - new_size, caller);
        }
        unsafe { moved.add(header(layout)) }
    }
}

// SAFETY: All allocation operations delegate to System, with the original pointer and layout or,
// in `HeapByThread` mode, with the block's header in front of both. The counters use only
// atomics and a const thread-local, and cannot recursively allocate.
unsafe impl GlobalAlloc for TrackingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if matches!(self.mode, Mode::HeapByThread) {
            return unsafe { self.alloc_tagged(layout) };
        }
        self.record_request(layout.size());
        let pointer = unsafe { System.alloc(layout) };
        if matches!(self.mode, Mode::Heap) && !pointer.is_null() {
            self.grow(layout.size());
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        if matches!(self.mode, Mode::HeapByThread) {
            return unsafe { self.dealloc_tagged(pointer, layout) };
        }
        if matches!(self.mode, Mode::Heap) {
            self.live.fetch_sub(layout.size(), Relaxed);
        }
        unsafe { System.dealloc(pointer, layout) };
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if matches!(self.mode, Mode::HeapByThread) {
            return unsafe { self.realloc_tagged(pointer, layout, new_size) };
        }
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
