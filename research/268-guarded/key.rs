// One high guard bit per lane. No degree or variable index in the key.
pub fn pack(e: &[u32], width: usize) -> Option<u64> {
    if !(2..=33).contains(&width) || e.len() > 64 / width {
        return None;
    }
    let limit = 1u64 << (width - 1);
    let mut key = 0;
    for (i, &v) in e.iter().enumerate() {
        if u64::from(v) >= limit {
            return None;
        }
        key |= u64::from(v) << (i * width);
    }
    Some(key)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn guards_and_width() {
        for n in 1..=32 {
            let width = (64 / n).min(33);
            let max = ((1u64 << (width - 1)) - 1) as u32;
            let mut e = vec![max; n];
            let key = pack(&e, width).unwrap();
            for i in 0..n {
                assert_eq!((key >> (width * i)) & ((1u64 << width) - 1), u64::from(max));
                if max < u32::MAX {
                    e[i] += 1;
                    assert_eq!(pack(&e, width), None);
                    e[i] -= 1;
                }
            }
        }
        assert_eq!(pack(&[0; 33], 2), None);
        assert_eq!(pack(&[0; 314], 0), None);
    }

    #[test]
    fn disjoint_even_at_guard_boundary() {
        let mut seen = std::collections::HashSet::new();
        for a in 0..16 {
            for b in 0..16 {
                for c in 0..16 {
                    assert!(seen.insert(pack(&[a, b, c], 5).unwrap()));
                }
            }
        }
        assert_eq!(pack(&[16, 0, 0], 5), None);
        assert_eq!(pack(&[32, 0, 0], 5), None);
    }
}
