//! Shared lookup for the hashed indexes in F4 symbolic interning and sigf4.

/// Finds a matching id or returns the first vacant slot. The caller chooses the home slot
/// and the hash bits to use as the tag. Slots store `tag << 32 | (id + 1)`, with zero
/// reserved for vacancy. The array has power-of-two length and at least one vacant slot.
#[inline]
pub(super) fn probe(
    slots: &[u64],
    mut slot: usize,
    tag: u32,
    matches: impl Fn(u32) -> bool,
) -> Result<u32, usize> {
    let mask = slots.len() - 1;
    loop {
        let entry = slots[slot];
        if entry == 0 {
            return Err(slot);
        }
        if (entry >> 32) as u32 == tag {
            let id = (entry as u32) - 1;
            if matches(id) {
                return Ok(id);
            }
        }
        slot = (slot + 1) & mask;
    }
}
