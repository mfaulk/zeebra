//! Stream the columns of a GF(31) matrix in descending module order.
//! Print the column indices that raise rank (leading terms of the row space).
use std::io::{self, BufWriter, Read, Write};

fn main() {
    let n: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    assert!((1..=32000).contains(&n));
    // Optional second output: coordinates in the normalized column basis,
    // in discovery order. Each column needs just the entries discovered so far.
    let mut output = std::env::args()
        .nth(2)
        .map(|path| BufWriter::new(std::fs::File::create(path).unwrap()));
    let mut indices = vec![0; n];
    let mut coords = vec![0u8; n];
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
        if output.is_some() {
            coords[..rank].fill(0);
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
                indices[i] = rank;
                coords[rank] = c as u8;
                rank += 1;
                if rank == n && output.is_none() {
                    return;
                }
                break;
            }
            if output.is_some() {
                coords[indices[i]] = c as u8;
            }
            // At most n additions of 30*30 before reduction.
            for (x, y) in column[i..].iter_mut().zip(row) {
                *x += (31 - c) * u32::from(*y);
            }
        }
        if let Some(out) = &mut output {
            out.write_all(&coords[..rank]).unwrap();
        }
    }
    if let Some(out) = &mut output {
        out.flush().unwrap();
    }
}
