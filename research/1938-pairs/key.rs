/// Only the first six nonzero positions. Refuse anything outside the study.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Compact {
    pub degree: u64,
    pub key: [u32; 6],
    pub left: usize,
    pub right: usize,
}

impl Compact {
    pub fn new(degree: u64, e: &[u32], left: usize, right: usize) -> Self {
        let mut key = [0; 6];
        let mut slot = key.iter_mut();
        for (i, &x) in e.iter().enumerate() {
            if x != 0 {
                let index = u16::try_from(i).expect("index outside study");
                let exponent = u16::try_from(x).expect("exponent outside study");
                *slot.next().expect("support outside study") =
                    (u32::from(!index) << 16) | u32::from(exponent);
            }
        }
        Self {
            degree,
            key,
            left,
            right,
        }
    }

    pub fn expand<const N: usize>(&self) -> [u32; N] {
        let mut e = [0; N];
        for &slot in &self.key {
            if slot == 0 {
                break;
            }
            e[(!(slot >> 16) as u16) as usize] = slot & 65535;
        }
        e
    }
}

#[cfg(test)]
mod compact_tests {
    use super::*;
    #[test]
    fn order_is_degree_then_dense_lex_then_indices() {
        let mut rows = Vec::new();
        for mut n in 0..4usize.pow(6) {
            let e: [u32; 6] = std::array::from_fn(|_| {
                let x = n % 4;
                n /= 4;
                x as u32
            });
            let d = e.iter().copied().map(u64::from).sum::<u64>();
            for (l, r) in [(0, 1), (0, 2), (1, 2)] {
                let c = Compact::new(d, &e, l, r);
                assert_eq!(c.expand::<6>(), e);
                rows.push(((d, e, l, r), c));
            }
        }
        rows.sort_unstable_by_key(|x| x.0);
        assert!(rows.windows(2).all(|w| w[0].1 < w[1].1));
    }
    #[test]
    fn boundary_and_refusals() {
        let mut e = [0; 65536];
        e[65535] = 65535;
        assert_eq!(Compact::new(65535, &e, 0, 1).expand::<65536>(), e);
        for row in [vec![1; 7], vec![65536], {
            let mut v = vec![0; 65537];
            v[65536] = 1;
            v
        }] {
            assert!(std::panic::catch_unwind(|| Compact::new(0, &row, 0, 1)).is_err());
        }
    }
}
