//! Stream the columns of a GF(31) matrix in descending module order.
//! Print the column indices that raise rank (leading terms of the row space).
use std::io::{self, Read};

fn main() {
    let n: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    assert!((1..=10000).contains(&n));
    let mut rank = 0;
    // Only normalized residues (0..=30) are retained. Accumulate in u32.
    let mut basis = vec![Vec::<u8>::new(); n];
    let mut bytes = vec![0u8; n];
    let mut column = vec![0u32; n];
    let mut input = io::stdin().lock();
    for id in 0usize.. {
        if input.read(&mut bytes[..1]).unwrap() == 0 {
            break;
        }
        input.read_exact(&mut bytes[1..]).unwrap();
        for (x, &b) in column.iter_mut().zip(&bytes) {
            *x = b.into();
        }
        for (i, row) in basis.iter_mut().enumerate() {
            let c = column[i] % 31;
            if c == 0 {
                continue;
            }
            if row.is_empty() {
                let inv = (1..31).find(|v| v * c % 31 == 1).unwrap();
                *row = column[i..]
                    .iter()
                    .map(|x| (x % 31 * inv % 31) as u8)
                    .collect();
                println!("{id}");
                rank += 1;
                if rank == n {
                    return;
                }
                break;
            }
            // At most n additions of 30*30 before reduction.
            for (x, y) in column[i..].iter_mut().zip(row) {
                *x += (31 - c) * u32::from(*y);
            }
        }
    }
}
