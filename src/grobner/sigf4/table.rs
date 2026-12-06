//! The run-wide monomial table for symbolic preprocessing (#971, M33 candidate G2-1).
//!
//! One id per monomial for the whole run, in place of a fresh map per batch. The hash is additive
//! under multiplication, `h(a·b) = h(a) + h(b)` (Monagan & Pearce 2015 §2.1), so a product's hash
//! is two words added and its exponent vector is never rehashed. Each entry carries the batch it
//! was last seen in and its first-occurrence id there, so a batch's columns cost one probe per
//! term. Lookups compare the full exponent vector on a hash match, so the table is exact.
//!
//! #1569's packed keys ([`MonomialTable::new`]) key each monomial by its exponents packed into a
//! `u128`, one field a variable with a spare top bit. The packing is exact, so a slot holding the
//! key needs no exponent compare, and it is additive while no field carries: a product's key is
//! two keys added, and the spare bits say when a field would carry. Ids, first-occurrence ids and
//! every batch are those of the hashed table. The first monomial that does not pack turns the
//! table into the hashed one for the rest of the run.

use crate::Monomial;

#[cfg(feature = "research-sigf4-replay")]
use crate::poly::MonomialMap;

use super::engine::NONE;
#[cfg(feature = "research-table-trace")]
use super::table_trace::Recorder;
use super::TablePrefetch;

/// `splitmix64`'s output sequence from a fixed seed: one odd weight per variable.
const fn weights<const N: usize>() -> [u64; N] {
    let mut out = [0u64; N];
    let mut state: u64 = 0x2545_f491_4f6c_dd1d;
    let mut i = 0;
    while i < N {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        out[i] = (z ^ (z >> 31)) | 1;
        i += 1;
    }
    out
}

/// The additive hash: the exponent vector dotted with fixed weights, modulo 2⁶⁴.
pub(super) fn hash<const N: usize>(m: &Monomial<N>) -> u64 {
    let w = const { &weights::<N>() };
    m.exponents.iter().zip(w).fold(0u64, |h, (&e, &w)| {
        h.wrapping_add(u64::from(e).wrapping_mul(w))
    })
}

/// A read hint for the cache line holding `p` (#1410). It never faults and changes no state.
#[inline(always)]
fn prefetch<T>(p: &T) {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: a prefetch is a hint; it reads no memory and faults on no address.
    #[allow(unused_unsafe)]
    unsafe {
        use core::arch::x86_64::{_mm_prefetch, _MM_HINT_T0};
        _mm_prefetch::<_MM_HINT_T0>((p as *const T).cast());
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: `prfm` is a hint; it reads no memory and faults on no address.
    unsafe {
        core::arch::asm!(
            "prfm pldl1keep, [{0}]",
            in(reg) p as *const T,
            options(nostack, preserves_flags, readonly)
        );
    }
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    let _ = p;
}

struct Entry<const N: usize> {
    mono: Monomial<N>,
    hash: u64,
    /// The batch this monomial was last interned in, and its first-occurrence id there.
    stamp: u32,
    local: u32,
}

pub(super) struct MonomialTable<const N: usize> {
    entries: Vec<Entry<N>>,
    /// Per id, the engine's cached reducer search `(best, scanned)`; `(NONE, 0)` until searched.
    reducers: Vec<(u32, u32)>,
    /// Open addressing, linear probing: `0` empty, else the hash's low half over `id + 1`.
    /// Unused while the keys are packed.
    slots: Vec<u64>,
    shift: u32,
    stamp: u32,
    /// #1569: the packed index, while every monomial interned so far packs.
    packed: Option<Packed>,
    /// #1410: the symbolic stage's prefetch, while the table is hashed.
    prefetch: TablePrefetch,
    #[cfg(test)]
    prefetches: u64,
    /// #1653: the lookup stream, while one is being recorded.
    #[cfg(feature = "research-table-trace")]
    trace: Option<std::sync::Mutex<Recorder<N>>>,
}

/// The packed index: a key per id, open addressing over the keys, and each id's batch stamp and
/// first-occurrence id, which the hashed table keeps in [`Entry`].
struct Packed {
    /// Bits a variable; its top bit is the spare one.
    bits: u32,
    /// The spare bits.
    spare: u128,
    keys: Vec<u128>,
    /// Linear probing over `fold(key)`: `id + 1` at a key's slot, `0` empty.
    slots: Vec<Slot>,
    shift: u32,
    /// `stamp << 32 | local` per id.
    marks: Vec<u64>,
}

#[derive(Clone, Copy, Default)]
struct Slot {
    lo: u64,
    hi: u64,
    id: u32,
}

#[cfg(test)]
thread_local! {
    /// Bits a variable for the tables a test builds, in place of `128 / N`.
    pub(super) static PACKED_BITS: std::cell::Cell<Option<u32>> = const { std::cell::Cell::new(None) };
}

impl Packed {
    const SLOTS: usize = 1 << 10;

    /// `None` where a variable would get fewer than four bits.
    fn new<const N: usize>() -> Option<Self> {
        let bits = (128 / N.max(1)).min(32) as u32;
        if bits < 4 || N == 0 {
            return None;
        }
        #[cfg(test)]
        let bits = PACKED_BITS.with(|b| b.get()).unwrap_or(bits).min(bits);
        let spare = (0..N).fold(0u128, |s, i| s | 1u128 << (i as u32 * bits + bits - 1));
        Some(Self {
            bits,
            spare,
            keys: Vec::new(),
            slots: vec![Slot::default(); Self::SLOTS],
            shift: 64 - Self::SLOTS.trailing_zeros(),
            marks: Vec::new(),
        })
    }

    /// `m`'s key, or `None` if an exponent reaches its field's spare bit.
    #[inline]
    fn pack<const N: usize>(&self, m: &Monomial<N>) -> Option<u128> {
        let mut key = 0u128;
        for (i, &e) in m.exponents.iter().enumerate() {
            key |= u128::from(e) << (i as u32 * self.bits);
            if e >> (self.bits - 1) != 0 {
                return None;
            }
        }
        Some(key)
    }

    #[inline]
    fn home(&self, key: u128) -> usize {
        // Each half by its own odd multiplier before the two meet: a plain XOR of the halves
        // overlays one variable's field on another's, and Noon's symmetric monomials then collide
        // on whole keys.
        let lo = (key as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let hi = ((key >> 64) as u64).wrapping_mul(0xc2b2_ae3d_27d4_eb4f);
        ((lo ^ hi) >> self.shift) as usize
    }

    /// The id at `key`'s slot, or the empty slot where it would go.
    #[inline]
    fn find(&self, key: u128) -> Result<u32, usize> {
        let mask = self.slots.len() - 1;
        let (lo, hi) = (key as u64, (key >> 64) as u64);
        let mut slot = self.home(key);
        loop {
            let s = self.slots[slot];
            if s.id == 0 {
                return Err(slot);
            }
            if s.lo == lo && s.hi == hi {
                return Ok(s.id - 1);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn place(&mut self, slot: usize, key: u128, id: u32) {
        self.slots[slot] = Slot {
            lo: key as u64,
            hi: (key >> 64) as u64,
            id: id + 1,
        };
        self.keys.push(key);
        self.marks.push(0);
        if 2 * self.keys.len() > self.slots.len() {
            let size = self.slots.len() * 2;
            self.slots = vec![Slot::default(); size];
            self.shift -= 1;
            let mask = size - 1;
            for (id, &key) in self.keys.iter().enumerate() {
                let mut slot = self.home(key);
                while self.slots[slot].id != 0 {
                    slot = (slot + 1) & mask;
                }
                self.slots[slot] = Slot {
                    lo: key as u64,
                    hi: (key >> 64) as u64,
                    id: id as u32 + 1,
                };
            }
        }
    }
}

impl<const N: usize> Default for MonomialTable<N> {
    fn default() -> Self {
        const SLOTS: usize = 1 << 10;
        Self {
            entries: Vec::new(),
            reducers: Vec::new(),
            slots: vec![0; SLOTS],
            shift: 64 - SLOTS.trailing_zeros(),
            stamp: 0,
            packed: None,
            prefetch: TablePrefetch::Off,
            #[cfg(test)]
            prefetches: 0,
            #[cfg(feature = "research-table-trace")]
            trace: Recorder::attach(),
        }
    }
}

impl<const N: usize> MonomialTable<N> {
    /// The hashed table, or with `packed_keys` the packed one (#1569) where `N` leaves a variable
    /// at least four bits.
    pub(super) fn new(packed_keys: bool) -> Self {
        #[allow(unused_mut)]
        let mut table = Self {
            packed: packed_keys.then(Packed::new::<N>).flatten(),
            ..Self::default()
        };
        // The recorder's hooks are in the hashed lookups only.
        #[cfg(feature = "research-table-trace")]
        if table.packed.is_some() {
            Recorder::discard(table.trace.take());
        }
        table
    }

    /// The table with the symbolic stage's prefetch set to `prefetch` (#1410).
    pub(super) fn with_prefetch(self, prefetch: TablePrefetch) -> Self {
        Self { prefetch, ..self }
    }

    /// The prefetch [`super::engine`]'s symbolic loop is to issue: none while the keys are
    /// packed, whose lookups read no hashed slot.
    #[inline]
    pub(super) fn prefetch_mode(&self) -> TablePrefetch {
        if self.packed.is_some() {
            TablePrefetch::Off
        } else {
            self.prefetch
        }
    }

    /// Hints the home slot of hash `h` into cache (#1410).
    #[inline]
    pub(super) fn prefetch_home(&mut self, h: u64) {
        #[cfg(test)]
        {
            self.prefetches += 1;
        }
        prefetch(&self.slots[self.home(h)]);
    }

    /// Hints id `id`'s entry into cache: its hash and the start of its monomial (#1410).
    #[inline]
    pub(super) fn prefetch_entry(&mut self, id: u32) {
        #[cfg(test)]
        {
            self.prefetches += 1;
        }
        let entry = &self.entries[id as usize];
        prefetch(&entry.hash);
        prefetch(&entry.mono);
    }

    #[cfg(test)]
    pub(super) fn prefetches(&self) -> u64 {
        self.prefetches
    }

    #[cfg(any(test, feature = "research-symbolic-census"))]
    pub(super) fn len(&self) -> usize {
        self.entries.len()
    }

    #[cfg(test)]
    pub(super) fn is_packed(&self) -> bool {
        self.packed.is_some()
    }

    /// Heap bytes held: entries, reducer cache and slots.
    pub(super) fn bytes(&self) -> usize {
        self.entries.capacity() * size_of::<Entry<N>>()
            + self.reducers.capacity() * size_of::<(u32, u32)>()
            + self.slots.len() * size_of::<u64>()
            + self.packed.as_ref().map_or(0, |p| {
                p.keys.capacity() * size_of::<u128>()
                    + p.slots.len() * size_of::<Slot>()
                    + p.marks.capacity() * size_of::<u64>()
            })
    }

    /// `mult`'s key, while the table is packed; `None` otherwise. A `mult` that does not pack
    /// turns the table into the hashed one first.
    #[inline]
    pub(super) fn pack(&mut self, mult: &Monomial<N>) -> Option<u128> {
        let key = self.packed.as_ref()?.pack(mult);
        if key.is_none() {
            self.unpack();
        }
        key
    }

    /// [`Self::intern_times`] on packed keys: `key` must be [`Self::pack`]`(mult)`. A product
    /// whose key would carry turns the table into the hashed one and takes the hashed path.
    #[inline]
    pub(super) fn intern_times_packed(
        &mut self,
        id: u32,
        mult: &Monomial<N>,
        key: u128,
        hm: u64,
        work: &mut Vec<u32>,
    ) -> u32 {
        let Some(packed) = self.packed.as_mut() else {
            return self.intern_times(id, mult, hm, work);
        };
        let product = packed.keys[id as usize] + key;
        if product & packed.spare != 0 {
            self.unpack();
            return self.intern_times(id, mult, hm, work);
        }
        let found = match packed.find(product) {
            Ok(found) => found,
            Err(slot) => {
                let entry = &self.entries[id as usize];
                let (m, h) = (entry.mono * *mult, entry.hash.wrapping_add(hm));
                self.insert(m, h);
                let found = self.entries.len() as u32 - 1;
                self.packed
                    .as_mut()
                    .expect("still packed")
                    .place(slot, product, found);
                found
            }
        };
        debug_assert_eq!(
            self.entries[found as usize].mono,
            self.entries[id as usize].mono * *mult,
            "a packed key names its product"
        );
        let packed = self.packed.as_mut().expect("still packed");
        let stamp = self.stamp;
        let mark = &mut packed.marks[found as usize];
        if (*mark >> 32) as u32 != stamp {
            *mark = u64::from(stamp) << 32 | work.len() as u64;
            work.push(found);
        }
        *mark as u32
    }

    /// [`Self::intern_times`] for #1075's buffer, which keeps the product's run-wide id beside its
    /// batch-local one: `(run-wide, local)`, by the same lookup.
    #[cfg(feature = "research-adjacent")]
    #[inline]
    pub(super) fn intern_times_id(
        &mut self,
        id: u32,
        mult: &Monomial<N>,
        hm: u64,
        work: &mut Vec<u32>,
    ) -> (u32, u32) {
        debug_assert!(self.packed.is_none(), "intern_times_id on a packed table");
        let entry = &self.entries[id as usize];
        let (m, h) = (entry.mono * *mult, entry.hash.wrapping_add(hm));
        let id = self.find_or_insert_hashed(m, h);
        (id, self.local_hashed(id, work))
    }

    /// [`Self::intern_times_packed`] as `(run-wide, local)`, for #1075's buffer.
    #[cfg(feature = "research-adjacent")]
    #[inline]
    pub(super) fn intern_times_packed_id(
        &mut self,
        id: u32,
        mult: &Monomial<N>,
        key: u128,
        hm: u64,
        work: &mut Vec<u32>,
    ) -> (u32, u32) {
        let Some(packed) = self.packed.as_mut() else {
            return self.intern_times_id(id, mult, hm, work);
        };
        let product = packed.keys[id as usize] + key;
        if product & packed.spare != 0 {
            self.unpack();
            return self.intern_times_id(id, mult, hm, work);
        }
        let found = match packed.find(product) {
            Ok(found) => found,
            Err(slot) => {
                let entry = &self.entries[id as usize];
                let (m, h) = (entry.mono * *mult, entry.hash.wrapping_add(hm));
                self.insert(m, h);
                let found = self.entries.len() as u32 - 1;
                self.packed
                    .as_mut()
                    .expect("still packed")
                    .place(slot, product, found);
                found
            }
        };
        let packed = self.packed.as_mut().expect("still packed");
        let stamp = self.stamp;
        let mark = &mut packed.marks[found as usize];
        if (*mark >> 32) as u32 != stamp {
            *mark = u64::from(stamp) << 32 | work.len() as u64;
            work.push(found);
        }
        (found, *mark as u32)
    }

    /// Rebuilds the hashed index from the entries and drops the packed one, for the rest of the
    /// run.
    fn unpack(&mut self) {
        let Some(packed) = self.packed.take() else {
            return;
        };
        for (entry, &mark) in self.entries.iter_mut().zip(&packed.marks) {
            entry.stamp = (mark >> 32) as u32;
            entry.local = mark as u32;
        }
        let mut size = self.slots.len();
        while 2 * self.entries.len() > size {
            size *= 2;
        }
        self.slots = vec![0; size];
        self.shift = 64 - size.trailing_zeros();
        let mask = size - 1;
        for (id, entry) in self.entries.iter().enumerate() {
            let mut slot = self.home(entry.hash);
            while self.slots[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            self.slots[slot] = (entry.hash << 32) | (id as u64 + 1);
        }
    }

    /// Appends a new id's entry and reducer cache, not its index slot.
    fn insert(&mut self, m: Monomial<N>, h: u64) {
        assert!(
            (self.entries.len() as u32) < NONE - 1,
            "a run interns fewer than 2³² − 2 monomials"
        );
        self.entries.push(Entry {
            mono: m,
            hash: h,
            stamp: 0,
            local: 0,
        });
        self.reducers.push((NONE, 0));
    }

    pub(super) fn mono(&self, id: u32) -> &Monomial<N> {
        &self.entries[id as usize].mono
    }

    pub(super) fn hash_of(&self, id: u32) -> u64 {
        self.entries[id as usize].hash
    }

    pub(super) fn reducer(&self, id: u32) -> (u32, u32) {
        #[cfg(feature = "research-table-trace")]
        self.traced(|r| r.search(id));
        self.reducers[id as usize]
    }

    pub(super) fn set_reducer(&mut self, id: u32, cached: (u32, u32)) {
        self.reducers[id as usize] = cached;
    }

    /// Starts a batch: every monomial is new to it until interned.
    pub(super) fn begin_batch(&mut self) {
        #[cfg(feature = "research-table-trace")]
        self.traced(Recorder::begin);
        self.stamp += 1;
    }

    /// `m`'s first-occurrence id in this batch, appending its table id to `work` on first sight.
    /// `h` must be `hash(&m)`.
    #[inline]
    pub(super) fn intern(&mut self, m: Monomial<N>, h: u64, work: &mut Vec<u32>) -> u32 {
        let id = self.find_or_insert(m, h);
        self.local(id, work)
    }

    /// [`Self::intern`] of `mult` times run-wide id `id`'s monomial (#1240). `hm` must be
    /// `hash(mult)`. The table must be hashed, which a `None` from [`Self::pack`] establishes:
    /// this is the default route's lookup, and it tests for no packed index (#1602).
    // `inline(always)` since the product is `#[inline]` (#1630): with the product's body in it this
    // was left out of line, a call a term of every matrix row, 1.5% more instructions on dense MQ-11.
    #[inline(always)]
    pub(super) fn intern_times(
        &mut self,
        id: u32,
        mult: &Monomial<N>,
        hm: u64,
        work: &mut Vec<u32>,
    ) -> u32 {
        debug_assert!(self.packed.is_none(), "intern_times on a packed table");
        #[cfg(feature = "research-table-trace")]
        self.traced(|r| r.times(id, mult));
        let entry = &self.entries[id as usize];
        let (m, h) = (entry.mono * *mult, entry.hash.wrapping_add(hm));
        let id = self.find_or_insert_hashed(m, h);
        self.local_hashed(id, work)
    }

    /// Run-wide id `id`'s first-occurrence id in this batch, appending it to `work` on first
    /// sight: [`Self::intern`] without the product's probe.
    #[inline]
    pub(super) fn local(&mut self, id: u32, work: &mut Vec<u32>) -> u32 {
        #[cfg(feature = "research-table-trace")]
        self.traced(|r| r.local(id));
        let stamp = self.stamp;
        if let Some(packed) = self.packed.as_mut() {
            let mark = &mut packed.marks[id as usize];
            if (*mark >> 32) as u32 != stamp {
                *mark = u64::from(stamp) << 32 | work.len() as u64;
                work.push(id);
            }
            return *mark as u32;
        }
        self.local_hashed(id, work)
    }

    #[inline]
    fn local_hashed(&mut self, id: u32, work: &mut Vec<u32>) -> u32 {
        let stamp = self.stamp;
        let entry = &mut self.entries[id as usize];
        if entry.stamp != stamp {
            entry.stamp = stamp;
            entry.local = work.len() as u32;
            work.push(id);
        }
        entry.local
    }

    /// `m`'s run-wide id, inserting it if new. `h` must be `hash(&m)`.
    pub(super) fn find_or_insert(&mut self, m: Monomial<N>, h: u64) -> u32 {
        if self.packed.is_some() {
            return self.find_or_insert_packed(m, h);
        }
        let id = self.find_or_insert_hashed(m, h);
        #[cfg(feature = "research-table-trace")]
        self.traced(|r| r.find(&m, id));
        id
    }

    /// Out of line so the hashed lookup's code is what it was before the packed index (#1602).
    #[inline(never)]
    fn find_or_insert_packed(&mut self, m: Monomial<N>, h: u64) -> u32 {
        if let Some(packed) = self.packed.as_ref() {
            if let Some(key) = packed.pack(&m) {
                return match packed.find(key) {
                    Ok(id) => id,
                    Err(slot) => {
                        self.insert(m, h);
                        let id = self.entries.len() as u32 - 1;
                        let packed = self.packed.as_mut().expect("still packed");
                        packed.place(slot, key, id);
                        id
                    }
                };
            }
            self.unpack();
        }
        self.find_or_insert_hashed(m, h)
    }

    fn find_or_insert_hashed(&mut self, m: Monomial<N>, h: u64) -> u32 {
        debug_assert_eq!(h, hash(&m), "an additive hash must match its monomial");
        let tag = h << 32;
        let mask = self.slots.len() - 1;
        let mut slot = self.home(h);
        loop {
            let s = self.slots[slot];
            if s == 0 {
                break;
            }
            if s & !0xffff_ffff == tag {
                let id = (s as u32) - 1;
                if self.entries[id as usize].mono == m {
                    return id;
                }
            }
            slot = (slot + 1) & mask;
        }
        let id = self.entries.len() as u32;
        assert!(id < NONE - 1, "a run interns fewer than 2³² − 2 monomials");
        self.entries.push(Entry {
            mono: m,
            hash: h,
            stamp: 0,
            local: 0,
        });
        self.reducers.push((NONE, 0));
        self.slots[slot] = tag | u64::from(id + 1);
        if 2 * self.entries.len() > self.slots.len() {
            self.grow();
        }
        id
    }

    /// Fibonacci hashing: the top bits of an odd multiple, which depend on every bit of `h`.
    #[inline]
    fn home(&self, h: u64) -> usize {
        (h.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> self.shift) as usize
    }

    fn grow(&mut self) {
        let size = self.slots.len() * 2;
        self.slots = vec![0; size];
        self.shift -= 1;
        let mask = size - 1;
        for (id, entry) in self.entries.iter().enumerate() {
            let mut slot = self.home(entry.hash);
            while self.slots[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            self.slots[slot] = (entry.hash << 32) | (id as u64 + 1);
        }
    }

    #[cfg(feature = "research-table-trace")]
    #[inline]
    fn traced(&self, f: impl FnOnce(&mut Recorder<N>)) {
        if let Some(trace) = &self.trace {
            f(&mut trace.lock().expect("the recorder's lock"));
        }
    }

    /// The reducer cache as the replay harness keys it: searched monomials only.
    #[cfg(feature = "research-sigf4-replay")]
    pub(super) fn reducer_map(&self) -> MonomialMap<N, (u32, u32)> {
        self.entries
            .iter()
            .zip(&self.reducers)
            .filter(|(_, r)| r.1 > 0)
            .map(|(e, r)| (e.mono, *r))
            .collect()
    }
}

/// What a reader that may not write learns of a monomial (#1653).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Read {
    /// A column of this batch, with its first-occurrence id.
    Held(u32),
    /// In the table under this run-wide id, and not yet a column of this batch.
    Carried(u32),
    Absent,
}

/// #1653: the lookups of a round's workers. They take `&self` and write nothing, so any number of
/// threads share the table while no insert is in flight. The inserts and first sightings a round
/// finds are made after it, on one thread, by the shipped lookups (`symbolic_team`, and the
/// replay in `table_rounds`). Hashed tables only.
impl<const N: usize> MonomialTable<N> {
    /// `mult` times run-wide id `id`'s monomial, and its hash. `hm` must be `hash(mult)`.
    #[inline]
    pub(super) fn times(&self, id: u32, mult: &Monomial<N>, hm: u64) -> (Monomial<N>, u64) {
        let entry = &self.entries[id as usize];
        (entry.mono * *mult, entry.hash.wrapping_add(hm))
    }

    /// [`Self::intern`]'s lookup without its writes. `h` must be `hash(m)`.
    #[inline]
    pub(super) fn read(&self, m: &Monomial<N>, h: u64) -> Read {
        debug_assert!(self.packed.is_none(), "read on a packed table");
        let tag = h << 32;
        let mask = self.slots.len() - 1;
        let mut slot = self.home(h);
        loop {
            let s = self.slots[slot];
            if s == 0 {
                return Read::Absent;
            }
            if s & !0xffff_ffff == tag {
                let id = (s as u32) - 1;
                let entry = &self.entries[id as usize];
                if entry.mono == *m {
                    return if entry.stamp == self.stamp {
                        Read::Held(entry.local)
                    } else {
                        Read::Carried(id)
                    };
                }
            }
            slot = (slot + 1) & mask;
        }
    }

    /// Whether the readers can serve this table: hashed, and not recording its lookups.
    pub(super) fn readable(&self) -> bool {
        #[cfg(feature = "research-table-trace")]
        if self.trace.is_some() {
            return false;
        }
        self.packed.is_none()
    }

    /// A table holding nothing and allocating nothing, left in the engine while the real one is
    /// lent to the symbolic team. No lookup may be made on it.
    pub(super) fn vacant() -> Self {
        Self {
            entries: Vec::new(),
            reducers: Vec::new(),
            slots: Vec::new(),
            shift: 0,
            stamp: 0,
            packed: None,
            prefetch: TablePrefetch::Off,
            #[cfg(test)]
            prefetches: 0,
            #[cfg(feature = "research-table-trace")]
            trace: None,
        }
    }
}

#[cfg(feature = "research-table-rounds")]
impl<const N: usize> MonomialTable<N> {

    /// Slots a lookup of `m` reads, the one that ends it included.
    pub(super) fn probes(&self, m: &Monomial<N>, h: u64) -> u64 {
        let tag = h << 32;
        let mask = self.slots.len() - 1;
        let mut slot = self.home(h);
        let mut read = 1;
        loop {
            let s = self.slots[slot];
            if s == 0
                || (s & !0xffff_ffff == tag && self.entries[(s as u32 - 1) as usize].mono == *m)
            {
                return read;
            }
            read += 1;
            slot = (slot + 1) & mask;
        }
    }

    /// Run-wide id `id`'s first-occurrence id in this batch, if the batch holds it.
    pub(super) fn held(&self, id: u32) -> Option<u32> {
        let entry = &self.entries[id as usize];
        (entry.stamp == self.stamp).then_some(entry.local)
    }

    pub(super) fn count(&self) -> usize {
        self.entries.len()
    }

    /// `seed` folded with everything a lookup can read: each id's monomial, hash and batch mark,
    /// the slots and the batch stamp. Two tables that fold alike answer every later lookup alike.
    pub(super) fn fold(&self, seed: u64) -> u64 {
        let step = |h: u64, x: u64| (h ^ x).wrapping_mul(0x0000_0100_0000_01b3);
        let mut h = step(seed, u64::from(self.stamp));
        for entry in &self.entries {
            h = entry
                .mono
                .exponents
                .iter()
                .fold(h, |h, &e| step(h, u64::from(e)));
            h = step(h, entry.hash);
            h = step(h, u64::from(entry.stamp) << 32 | u64::from(entry.local));
        }
        self.slots.iter().fold(h, |h, &s| step(h, s))
    }
}

#[cfg(test)]
mod tests {
    use super::{hash, MonomialTable, PACKED_BITS};
    use crate::Monomial;
    use rand::{rngs::StdRng, Rng, SeedableRng};

    fn m(e: [u32; 4]) -> Monomial<4> {
        Monomial::new(&e)
    }

    /// #1569: a packed table answers a random sequence of interning, products and batch-local
    /// lookups with the hashed table's ids, batch-local ids and columns, whether it stays packed
    /// (`bits` of `None`: 32 a variable) or falls back part way (`Some(3)`: exponents up to 3).
    #[test]
    fn test_packed_keys_answer_as_the_hashed_table() {
        for (bits, seed, stays_packed) in [(None, 1569, true), (Some(3), 1570, false)] {
            PACKED_BITS.with(|b| b.set(bits));
            let mut packed = MonomialTable::<4>::new(true);
            PACKED_BITS.with(|b| b.set(None));
            assert!(packed.is_packed());
            let mut hashed = MonomialTable::<4>::default();
            let mut rng = StdRng::seed_from_u64(seed);
            let monomial = |rng: &mut StdRng, top: u32| {
                Monomial::<4>::new(&[0; 4].map(|_: u32| rng.gen_range(0..top)))
            };
            for batch in 0..12 {
                packed.begin_batch();
                hashed.begin_batch();
                let (mut pw, mut hw) = (Vec::new(), Vec::new());
                // Exponents grow with the batch, as a run's degrees do.
                let top = 2 + batch / 3;
                for _ in 0..300 {
                    let (a, b) = match rng.gen_range(0..3) {
                        0 => {
                            let x = monomial(&mut rng, top);
                            (
                                packed.intern(x, hash(&x), &mut pw),
                                hashed.intern(x, hash(&x), &mut hw),
                            )
                        }
                        1 if hashed.len() > 0 => {
                            let id = rng.gen_range(0..hashed.len() as u32);
                            (packed.local(id, &mut pw), hashed.local(id, &mut hw))
                        }
                        _ if hashed.len() > 0 => {
                            let id = rng.gen_range(0..hashed.len() as u32);
                            let mult = monomial(&mut rng, 2);
                            let hm = hash(&mult);
                            let a = match packed.pack(&mult) {
                                Some(key) => {
                                    packed.intern_times_packed(id, &mult, key, hm, &mut pw)
                                }
                                None => packed.intern_times(id, &mult, hm, &mut pw),
                            };
                            (a, hashed.intern_times(id, &mult, hm, &mut hw))
                        }
                        _ => continue,
                    };
                    assert_eq!(a, b, "batch {batch}");
                }
                assert_eq!(pw, hw, "batch {batch}'s columns");
            }
            assert_eq!(packed.len(), hashed.len());
            for id in 0..hashed.len() as u32 {
                assert_eq!(packed.mono(id), hashed.mono(id));
                assert_eq!(packed.hash_of(id), hashed.hash_of(id));
            }
            assert_eq!(packed.is_packed(), stays_packed);
        }
    }

    /// #1608: the buffer's lookups return the shipping lookups' batch-local ids and columns, with
    /// each product's run-wide id, on a hashed table, a packed one and one that falls back.
    #[cfg(feature = "research-adjacent")]
    #[test]
    fn test_buffer_lookups_answer_as_the_shipping_lookups() {
        for (packed_keys, bits, seed) in [
            (false, None, 1608),
            (true, None, 1609),
            (true, Some(3), 1610),
        ] {
            let table = || {
                PACKED_BITS.with(|b| b.set(bits));
                let table = MonomialTable::<4>::new(packed_keys);
                PACKED_BITS.with(|b| b.set(None));
                table
            };
            let (mut buffer, mut shipping) = (table(), table());
            let mut rng = StdRng::seed_from_u64(seed);
            for batch in 0..12 {
                buffer.begin_batch();
                shipping.begin_batch();
                let (mut bw, mut sw) = (Vec::new(), Vec::new());
                let top = 2 + batch / 3;
                for _ in 0..300 {
                    let x = Monomial::<4>::new(&[0; 4].map(|_: u32| rng.gen_range(0..top)));
                    let seeded = buffer.intern(x, hash(&x), &mut bw);
                    assert_eq!(seeded, shipping.intern(x, hash(&x), &mut sw));
                    let id = rng.gen_range(0..shipping.len() as u32);
                    let mult = Monomial::<4>::new(&[0; 4].map(|_: u32| rng.gen_range(0..2)));
                    let hm = hash(&mult);
                    let (run_wide, local) = match buffer.pack(&mult) {
                        Some(key) => buffer.intern_times_packed_id(id, &mult, key, hm, &mut bw),
                        None => buffer.intern_times_id(id, &mult, hm, &mut bw),
                    };
                    let expected = match shipping.pack(&mult) {
                        Some(key) => shipping.intern_times_packed(id, &mult, key, hm, &mut sw),
                        None => shipping.intern_times(id, &mult, hm, &mut sw),
                    };
                    assert_eq!(local, expected, "batch {batch}");
                    assert_eq!(bw[local as usize], run_wide, "batch {batch}");
                    assert_eq!(*buffer.mono(run_wide), *shipping.mono(id) * mult);
                }
                assert_eq!(bw, sw, "batch {batch}'s columns");
            }
            assert_eq!(buffer.is_packed(), shipping.is_packed());
            assert_eq!(buffer.is_packed(), packed_keys && bits.is_none());
        }
    }

    /// #1569: a variable gets `128 / N` bits, at most 32, and the table is hashed where that is
    /// fewer than four.
    #[test]
    fn test_packed_keys_need_four_bits_a_variable() {
        assert!(MonomialTable::<13>::new(true).is_packed());
        assert!(MonomialTable::<32>::new(true).is_packed());
        assert!(!MonomialTable::<33>::new(true).is_packed());
        assert!(!MonomialTable::<13>::new(false).is_packed());
        let mut table = MonomialTable::<13>::new(true);
        let mut big = [0u32; 13];
        big[12] = (1 << 8) - 1;
        assert!(
            table.pack(&Monomial::new(&big)).is_some(),
            "9 bits, one spare"
        );
        big[12] = 1 << 8;
        assert!(table.pack(&Monomial::new(&big)).is_none());
        assert!(
            !table.is_packed(),
            "a mult that does not pack unpacks the table"
        );
    }

    /// The hash of a product is the wrapping sum of its factors' hashes.
    #[test]
    fn test_hash_is_additive_under_multiplication() {
        let (a, b) = (m([3, 0, 7, 1]), m([0, 5, 2, 9]));
        assert_eq!(hash(&(a * b)), hash(&a).wrapping_add(hash(&b)));
        assert_eq!(hash(&Monomial::<4>::one()), 0);
        assert_ne!(hash(&m([1, 0, 0, 0])), hash(&m([0, 1, 0, 0])));
    }

    /// A monomial keeps one id for the run, across batches and table growth.
    #[test]
    fn test_ids_are_stable_across_batches_and_growth() {
        let mut table = MonomialTable::<4>::default();
        let mut ids = Vec::new();
        for i in 0..5_000u32 {
            let x = m([i % 17, i / 17 % 13, i / 221, 1]);
            ids.push((x, table.find_or_insert(x, hash(&x))));
        }
        assert_eq!(table.len(), 5_000);
        for (x, id) in ids {
            assert_eq!(table.find_or_insert(x, hash(&x)), id);
            assert_eq!(*table.mono(id), x);
            assert_eq!(table.hash_of(id), hash(&x));
        }
    }

    /// Batch-local ids are first-occurrence order within a batch and restart in the next.
    #[test]
    fn test_batch_local_ids_restart_per_batch() {
        let mut table = MonomialTable::<4>::default();
        let (a, b, c) = (m([1, 0, 0, 0]), m([0, 1, 0, 0]), m([0, 0, 1, 0]));
        table.begin_batch();
        let mut work = Vec::new();
        let first: Vec<u32> = [a, b, a, c, b]
            .iter()
            .map(|x| table.intern(*x, hash(x), &mut work))
            .collect();
        assert_eq!(first, [0, 1, 0, 2, 1]);
        assert_eq!(work.len(), 3);
        table.begin_batch();
        let mut work = Vec::new();
        let second: Vec<u32> = [c, a]
            .iter()
            .map(|x| table.intern(*x, hash(x), &mut work))
            .collect();
        assert_eq!(second, [0, 1]);
        assert_eq!(work, [table.find_or_insert(c, hash(&c)), 0]);
    }

    /// Distinct monomials get distinct ids, and each id's reducer cache starts unsearched.
    #[test]
    fn test_distinct_monomials_get_distinct_ids_and_empty_caches() {
        let mut table = MonomialTable::<4>::default();
        let (a, b) = (m([2, 0, 0, 0]), m([0, 0, 0, 3]));
        let (ia, ib) = (
            table.find_or_insert(a, hash(&a)),
            table.find_or_insert(b, hash(&b)),
        );
        assert_ne!(ia, ib);
        assert_eq!(table.reducer(ia), (super::NONE, 0));
        table.set_reducer(ib, (4, 9));
        assert_eq!(table.reducer(ib), (4, 9));
    }
}
