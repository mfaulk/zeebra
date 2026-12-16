//! Stream the columns of a GF(31), GF(16) or GF(256) matrix in descending module order.
//! Print the column indices that raise rank (leading terms of the row space).
use std::io::{self, BufWriter, Read, Write};

fn main() {
    let mut args = std::env::args().skip(1);
    let n: usize = args.next().unwrap().parse().unwrap();
    let mut input = io::stdin().lock();
    // Binary extensions supply their byte multiplication table before the columns.
    let mut table = Vec::new();
    let mut path = args.next();
    if path.as_deref() == Some("--binary") {
        let q: usize = args.next().unwrap().parse().unwrap();
        assert!(matches!(q, 16 | 256));
        table = vec![[0u8; 256]; q];
        for row in &mut table {
            input.read_exact(&mut row[..q]).unwrap();
        }
        path = args.next();
    }
    // The affine kernel check uses 40,054 rows including point evaluation.
    // Even 41,000 updates of at most 30 * 30 fit in a u32 accumulator.
    assert!((1..=41_000).contains(&n));
    // Optional second output: coordinates in the normalized column basis,
    // in discovery order. Each column needs just the entries discovered so far.
    let mut output = path.map(|path| BufWriter::new(std::fs::File::create(path).unwrap()));
    let mut indices = vec![0; n];
    let mut coords = vec![0u8; n];
    let mut rank = 0;
    // Store one byte per field element. Accumulate GF(31) sums in u32.
    let mut basis = vec![Vec::<u8>::new(); n];
    let mut bytes = vec![0u8; n];
    let mut column = vec![0u32; n];
    for id in 0usize.. {
        if input.read(&mut bytes[..1]).unwrap() == 0 {
            break;
        }
        input.read_exact(&mut bytes[1..]).unwrap();
        if table.is_empty() {
            for (x, &b) in column.iter_mut().zip(&bytes) {
                *x = b.into();
            }
        } else if table.len() == 16 {
            assert!(bytes.iter().all(|&b| b < 16));
        }
        if output.is_some() {
            coords[..rank].fill(0);
        }
        for (i, row) in basis.iter_mut().enumerate() {
            let c = if table.is_empty() {
                column[i] % 31
            } else {
                u32::from(bytes[i])
            };
            if c == 0 {
                continue;
            }
            if row.is_empty() {
                if table.is_empty() {
                    let inv = (1..31).find(|v| v * c % 31 == 1).unwrap();
                    *row = column[i..]
                        .iter()
                        .map(|x| (x % 31 * inv % 31) as u8)
                        .collect();
                } else {
                    let inv = table[c as usize].iter().position(|&x| x == 1).unwrap();
                    *row = bytes[i..].iter().map(|&x| table[inv][x as usize]).collect();
                }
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
            if table.is_empty() {
                // At most n additions of 30*30 before reduction.
                for (x, y) in column[i..].iter_mut().zip(row) {
                    *x += (31 - c) * u32::from(*y);
                }
            } else {
                let multiples = &table[c as usize];
                for (x, &y) in bytes[i..].iter_mut().zip(row.iter()) {
                    *x ^= multiples[y as usize];
                }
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
