//! #1606's band traces, read without the census feature, and made ready to replay.
//!
//! The format is `BandTrace::to_bytes` (written by `sigf4::band_census`, retired in #1303), little-endian:
//!
//! ```text
//! "ZB1606B1" p:u32  pivots:u32  { lead:u32  n:u32  n x varint column gap  n x u32 value }
//!                   bands:u32   { rows:u8   n:u32  n x (varint pivot, u8 lanes) }
//! ```
//!
//! A trace stores no multiplier, so a replay draws them: uniform in `[1, p - 1]` from a fixed
//! seed, one per lane a read names and zero for a lane it does not.
use rand::{rngs::StdRng, Rng, SeedableRng};
use zeebra::linalg::lane::SparsePivot31;

const MAGIC: &[u8; 8] = b"ZB1606B1";

/// Rows a band holds at most.
pub const BAND: usize = 4;

/// One reducer read of a band: a pivot, the lanes that apply it, and each lane's negated
/// multiplier, zero where the lane does not apply it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Read {
    pub pivot: u32,
    pub lanes: u8,
    pub negated: [u32; BAND],
}

/// A band's rows and its reads, in the order one sweep over its columns makes them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Band {
    pub rows: u8,
    pub reads: Vec<Read>,
}

/// A trace ready to replay.
#[derive(Clone, Debug)]
pub struct Program {
    pub p: u32,
    /// Cells a replay needs: one more than the largest column a pivot reaches.
    pub width: usize,
    pub pivots: Vec<SparsePivot31>,
    pub bands: Vec<Band>,
    /// Each read's length once per lane.
    pub products: u64,
    /// Each read's length once.
    pub read_entries: u64,
    /// Products by the lanes of their read: index `k` holds reads of `k + 1` lanes.
    pub products_by_lanes: [u64; BAND],
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self.at.checked_add(n).filter(|&e| e <= self.bytes.len());
        let end = end.ok_or("a short trace")?;
        let out = &self.bytes[self.at..end];
        self.at = end;
        Ok(out)
    }

    fn u32(&mut self) -> Result<u32, String> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn varint(&mut self) -> Result<u32, String> {
        let (mut value, mut shift) = (0u32, 0u32);
        loop {
            let byte = self.take(1)?[0];
            if shift >= 32 || (shift == 28 && byte & 0x70 != 0) {
                return Err("a varint past u32".into());
            }
            value |= u32::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                return Ok(value);
            }
            shift += 7;
        }
    }
}

impl Program {
    /// The trace in `bytes`, its multipliers drawn from `seed`.
    ///
    /// # Errors
    /// On another magic, a short file, a prime outside the 31-bit lane, a pivot whose columns do
    /// not ascend from its lead or whose value is not below the prime, or a read that names no
    /// pivot, no lane, or a lane past its band's rows.
    pub fn from_bytes(bytes: &[u8], seed: u64) -> Result<Self, String> {
        let mut r = Reader { bytes, at: 0 };
        if r.take(8)? != MAGIC {
            return Err("not a #1606 band trace".into());
        }
        let p = r.u32()?;
        if !(2..=(1u32 << 31) - 1).contains(&p) {
            return Err(format!("{p} is no 31-bit lane prime"));
        }
        let mut rng = StdRng::seed_from_u64(seed);
        let (mut pivots, mut width) = (Vec::new(), 0usize);
        for _ in 0..r.u32()? {
            let lead = r.u32()?;
            let n = r.u32()? as usize;
            let mut columns = Vec::with_capacity(n.min(1 << 20));
            let mut last = lead;
            for _ in 0..n {
                let gap = r.varint()?;
                if gap == 0 {
                    return Err("a pivot's columns must ascend from its lead".into());
                }
                last = last.checked_add(gap).ok_or("a column past u32")?;
                columns.push(last);
            }
            let values: Vec<u32> = (0..n).map(|_| r.u32()).collect::<Result<_, _>>()?;
            if values.iter().any(|&v| v >= p) {
                return Err("a pivot value at or above the prime".into());
            }
            width = width.max(last as usize + 1);
            pivots.push(SparsePivot31::new(columns, values));
        }
        let mut bands = Vec::new();
        let (mut products, mut read_entries, mut by_lanes) = (0u64, 0u64, [0u64; BAND]);
        for _ in 0..r.u32()? {
            let rows = r.take(1)?[0];
            if rows == 0 || usize::from(rows) > BAND {
                return Err(format!("a band of {rows} rows"));
            }
            let n = r.u32()? as usize;
            let mut reads = Vec::with_capacity(n.min(1 << 20));
            for _ in 0..n {
                let pivot = r.varint()?;
                let lanes = r.take(1)?[0] & 0xf;
                if pivot as usize >= pivots.len() {
                    return Err("a read names no pivot".into());
                }
                if lanes == 0 || lanes >> rows != 0 {
                    return Err("a read's lanes are not rows of its band".into());
                }
                let mut negated = [0u32; BAND];
                for (k, n) in negated.iter_mut().enumerate() {
                    if lanes >> k & 1 == 1 {
                        *n = if p == 2 { 1 } else { rng.gen_range(1..p) };
                    }
                }
                let length = pivots[pivot as usize].columns().len() as u64;
                let count = u64::from(lanes.count_ones());
                products += length * count;
                read_entries += length;
                by_lanes[count as usize - 1] += length * count;
                reads.push(Read {
                    pivot,
                    lanes,
                    negated,
                });
            }
            bands.push(Band { rows, reads });
        }
        if r.at != bytes.len() {
            return Err("bytes after the trace".into());
        }
        Ok(Self {
            p,
            width,
            pivots,
            bands,
            products,
            read_entries,
            products_by_lanes: by_lanes,
        })
    }

    /// A generated trace at `p`: `pivots` pivots of about `length` entries over `width` columns
    /// and `bands` bands of `reads` reads each, with every lane count from one to four.
    pub fn synthetic(
        p: u32,
        width: u32,
        pivots: usize,
        length: usize,
        bands: usize,
        reads: usize,
        seed: u64,
    ) -> Self {
        let mut rng = StdRng::seed_from_u64(seed);
        let mut bytes = MAGIC.to_vec();
        let put = |out: &mut Vec<u8>, v: u32| out.extend_from_slice(&v.to_le_bytes());
        put(&mut bytes, p);
        put(&mut bytes, pivots as u32);
        for _ in 0..pivots {
            let lead = rng.gen_range(0..width / 2);
            let mut columns: Vec<u32> = (0..length)
                .map(|_| rng.gen_range(lead + 1..width))
                .collect();
            columns.sort_unstable();
            columns.dedup();
            put(&mut bytes, lead);
            put(&mut bytes, columns.len() as u32);
            let mut last = lead;
            for &c in &columns {
                put_varint(&mut bytes, c - last);
                last = c;
            }
            for _ in &columns {
                put(&mut bytes, rng.gen_range(0..p));
            }
        }
        put(&mut bytes, bands as u32);
        for b in 0..bands {
            let rows = if b % 5 == 4 { 1 + (b % 3) as u8 } else { 4 };
            bytes.push(rows);
            put(&mut bytes, reads as u32);
            for _ in 0..reads {
                put_varint(&mut bytes, rng.gen_range(0..pivots as u32));
                bytes.push(rng.gen_range(1..1u8 << rows));
            }
        }
        Self::from_bytes(&bytes, seed).expect("a generated trace parses")
    }
}

fn put_varint(out: &mut Vec<u8>, mut v: u32) {
    while v >= 0x80 {
        out.push(v as u8 | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}
