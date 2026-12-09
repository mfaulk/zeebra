//! The tracking allocator's split by allocating thread (#1735), alone in its process because it
//! installs a global allocator.

#[path = "../examples/support/tracking_allocator.rs"]
mod tracking_allocator;

#[global_allocator]
static ALLOCATOR: tracking_allocator::TrackingAllocator =
    tracking_allocator::TrackingAllocator::heap_by_thread();

const MB: usize = 1 << 20;

// A block allocated on another thread counts as that thread's until it is freed, whichever
// thread frees or grows it, and the caller's own blocks never enter the other threads' count.
#[test]
fn a_block_stays_with_the_thread_that_allocated_it() {
    let window = ALLOCATOR.begin_call();
    let mine = vec![1u8; MB];
    let theirs = std::thread::spawn(|| vec![2u8; 2 * MB]).join().unwrap();
    let after_spawn = ALLOCATOR.call_peaks(&window);
    assert!(after_spawn.others >= 2 * MB && after_spawn.others < 3 * MB);
    assert!(after_spawn.total >= 3 * MB);
    assert!(after_spawn.others_at_total_peak >= 2 * MB);

    // Growing it on the caller's thread keeps it in the other threads' count.
    let mut theirs = theirs;
    theirs.resize(4 * MB, 3);
    assert_eq!(theirs[0], 2);
    assert_eq!(theirs[4 * MB - 1], 3);
    let grown = ALLOCATOR.call_peaks(&window);
    assert!(grown.others >= 4 * MB && grown.others < 5 * MB);

    drop(theirs);
    assert!(ALLOCATOR.others_live(&window) < MB / 4);
    drop(mine);
    assert!(ALLOCATOR.call_peaks(&window).total < 8 * MB);
}

// Alignments above the header's size keep their alignment.
#[test]
fn an_over_aligned_block_is_aligned() {
    #[repr(align(64))]
    struct Line([u8; 64]);
    let lines: Vec<Line> = (0..17).map(|i| Line([i as u8; 64])).collect();
    assert_eq!(lines.as_ptr() as usize % 64, 0);
    assert_eq!(lines[16].0[63], 16);
}
