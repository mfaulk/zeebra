use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

// Only count products in the serial sparse step. Dense rows have a different cost.
static PRODUCTS: [AtomicUsize; 3] = [const { AtomicUsize::new(0) }; 3];

fn count_sparse<F>(body: &Body<F>) {
    let (slot, n) = match body {
        Body::ThirtyOne(Pivot::Sparse { columns, .. }) => (0, columns.len()),
        Body::Shared31(row) => match &row.columns {
            SharedLaneColumns::Narrow(c) => (1, c.len() - 1),
            SharedLaneColumns::Wide(c) => (2, c.len() - 1),
        },
        _ => return,
    };
    PRODUCTS[slot].fetch_add(n, Relaxed);
}

pub fn counts() -> [usize; 3] {
    std::array::from_fn(|i| PRODUCTS[i].load(Relaxed))
}

pub fn replay(pivots: &[SparsePivot31], applications: &[(u32, u32)], width: usize) {
    // Raw residues as stored. The synthetic lead is skipped by Shared31::for_each.
    let lane = Lane::<u32>::new_31(2147483647, |x| *x, |x| x, |x| *x).unwrap();
    let bound = lane.cell_bound();
    let mut reference = vec![0; width];
    let mut narrow = reference.clone();
    let mut wide = reference.clone();
    let mut products = 0;
    for &(id, multiplier) in applications {
        let pivot = &pivots[id as usize];
        let values: std::sync::Arc<[u32]> = std::iter::once(1)
            .chain(pivot.values().iter().copied())
            .collect();
        let columns = std::iter::once(0).chain(pivot.columns().iter().copied());
        let reducer = Shared31 {
            columns: SharedLaneColumns::Wide(columns.clone().collect()),
            coefficients: values.clone(),
        };
        let compact = Shared31 {
            columns: SharedLaneColumns::Narrow(
                columns.map(|c| u16::try_from(c).unwrap()).collect(),
            ),
            coefficients: values,
        };
        pivot.apply(&mut reference, multiplier, bound);
        apply_shared::<Wide, _, true>(&lane, &mut wide, &reducer, multiplier, bound);
        apply_shared::<Wide, _, true>(&lane, &mut narrow, &compact, multiplier, bound);
        for &c in pivot.columns() {
            let i = c as usize;
            assert_eq!(reference[i], wide[i]);
            assert_eq!(reference[i], narrow[i]);
        }
        products += pivot.columns().len();
    }
    assert_eq!(reference, wide);
    assert_eq!(reference, narrow);
    println!(
        "{} {} {} {}",
        pivots.len(),
        applications.len(),
        width,
        products
    );
}
