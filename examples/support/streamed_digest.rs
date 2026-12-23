// A sorted-element digest, `SHA-256(head ‖ e_0 , e_1 , … ‖ trailer)` with the element texts in
// byte order, computed without holding every text at once (#2152). The order comes from windows of
// each text: elements whose windows tie are ordered by their next window, recursively, so the
// scratch is the keys of one level plus two batches of whole texts, never the document. A tied
// group's window is the first level's key bytes shared among its members (#2266): every `render`
// pays an element's whole setup, so a few elements agreeing for tens of kilobytes must not be
// walked one fixed window at a time.
// `render` must be deterministic, and a text cut at a limit must be a prefix of the whole text.

use std::sync::atomic::{AtomicUsize, Ordering};
use zeebra::util::Sha256;

/// The texts of a set of elements, by index.
pub trait ElementText: Sync {
    fn count(&self) -> usize;
    /// Appends element `i`'s text to `out`; may stop once `out` holds more than `limit` bytes.
    fn render(&self, i: usize, out: &mut Vec<u8>, limit: usize);
}

/// How the streamed digest spends threads and memory.
#[derive(Clone, Copy, Debug)]
pub struct Streaming {
    pub threads: usize,
    /// Bytes of each text the first ordering level compares. A tied group of `n` among `count`
    /// elements compares `window * count / n`, so no level's keys outgrow the first's.
    pub window: usize,
    /// Elements rendered whole at a time; two batches are live while one is hashed.
    pub batch: usize,
}

impl Streaming {
    pub fn with_threads(threads: usize) -> Self {
        let threads = threads.max(1);
        Self {
            threads,
            window: 256,
            batch: 4 * threads,
        }
    }
}

/// What a streamed digest held and did.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StreamStats {
    /// The most key and text bytes live at once: the scratch the digest adds to the basis.
    pub peak_scratch_bytes: usize,
    /// The bytes of element text hashed, separators excluded.
    pub text_bytes: usize,
    /// The deepest window offset a tie needed.
    pub tie_depth: usize,
    /// The `render` calls the ordering made; each one costs a whole element's setup.
    pub order_renders: usize,
}

pub fn streamed_digest(
    elements: &impl ElementText,
    head: &[u8],
    trailer: &[u8],
    plan: Streaming,
) -> (String, StreamStats) {
    let mut stats = StreamStats::default();
    let mut order: Vec<usize> = (0..elements.count()).collect();
    sort_from(elements, &mut order, 0, plan, &mut stats);
    let index_bytes = order.len() * std::mem::size_of::<usize>();
    let mut hash = Sha256::new();
    hash.update(head);
    let mut first = true;
    let mut pending: Option<Vec<Vec<u8>>> = None;
    for chunk in order.chunks(plan.batch.max(1)).map(Some).chain([None]) {
        let held = pending.as_ref().map_or(0, |t| t.iter().map(Vec::len).sum());
        let (rendered, returned) = std::thread::scope(|s| {
            let hasher = pending.take().map(|texts| {
                let mut h = std::mem::take(&mut hash);
                let mut first = first;
                s.spawn(move || {
                    for text in &texts {
                        if !first {
                            h.update(b",");
                        }
                        first = false;
                        h.update(text);
                    }
                    (h, first)
                })
            });
            let rendered = chunk.map(|chunk| {
                par_map(chunk.len(), plan.threads, |k| {
                    let mut out = Vec::new();
                    elements.render(chunk[k], &mut out, usize::MAX);
                    out
                })
            });
            (
                rendered,
                hasher.map(|h| h.join().expect("the hashing thread")),
            )
        });
        if let Some((h, f)) = returned {
            hash = h;
            first = f;
        }
        if let Some(texts) = rendered {
            let bytes: usize = texts.iter().map(Vec::len).sum();
            stats.text_bytes += bytes;
            stats.peak_scratch_bytes = stats.peak_scratch_bytes.max(index_bytes + held + bytes);
            pending = Some(texts);
        }
    }
    hash.update(trailer);
    (hash.hex(), stats)
}

/// Orders `indices`, whose texts agree on their first `depth` bytes and all run past them, by
/// their text from `depth` on.
fn sort_from(
    elements: &impl ElementText,
    indices: &mut [usize],
    depth: usize,
    plan: Streaming,
    stats: &mut StreamStats,
) {
    if indices.len() < 2 {
        return;
    }
    stats.tie_depth = stats.tie_depth.max(depth);
    let window = (plan.window.saturating_mul(elements.count()) / indices.len()).max(1);
    let limit = depth.saturating_add(window);
    // (window bytes, text runs past the window, index): a text that ends inside the window sorts
    // before an equal window that continues, as a proper prefix sorts first.
    let mut keyed: Vec<(Vec<u8>, bool, usize)> = par_map(indices.len(), plan.threads, |k| {
        let mut out = Vec::new();
        elements.render(indices[k], &mut out, limit);
        let continues = out.len() > limit;
        out.truncate(limit);
        out.drain(..depth.min(out.len()));
        out.shrink_to_fit();
        (out, continues, indices[k])
    });
    stats.order_renders += keyed.len();
    let key_bytes: usize = keyed.iter().map(|k| k.0.len()).sum::<usize>()
        + keyed.len() * std::mem::size_of::<(Vec<u8>, bool, usize)>();
    let index_bytes = elements.count() * std::mem::size_of::<usize>();
    stats.peak_scratch_bytes = stats.peak_scratch_bytes.max(key_bytes + index_bytes);
    keyed.sort_unstable_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));
    let mut ties = Vec::new();
    let mut start = 0;
    for end in 1..=keyed.len() {
        if end == keyed.len() || (&keyed[end].0, keyed[end].1) != (&keyed[start].0, keyed[start].1)
        {
            if end - start > 1 && keyed[start].1 {
                ties.push(start..end);
            }
            start = end;
        }
    }
    for (slot, key) in indices.iter_mut().zip(&keyed) {
        *slot = key.2;
    }
    drop(keyed);
    for run in ties {
        sort_from(elements, &mut indices[run], limit, plan, stats);
    }
}

/// `f` over `0..n` on up to `threads` threads, in index order.
fn par_map<T: Send>(n: usize, threads: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let threads = threads.min(n);
    if threads <= 1 {
        return (0..n).map(f).collect();
    }
    let next = AtomicUsize::new(0);
    let step = (n / (8 * threads)).clamp(1, 64);
    let parts: Vec<Vec<(usize, T)>> = std::thread::scope(|s| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                s.spawn(|| {
                    let mut part = Vec::new();
                    loop {
                        let begin = next.fetch_add(step, Ordering::Relaxed);
                        if begin >= n {
                            return part;
                        }
                        part.extend((begin..(begin + step).min(n)).map(|i| (i, f(i))));
                    }
                })
            })
            .collect();
        workers
            .into_iter()
            .map(|w| w.join().expect("a rendering thread"))
            .collect()
    });
    let mut slots: Vec<Option<T>> = (0..n).map(|_| None).collect();
    for (i, value) in parts.into_iter().flatten() {
        slots[i] = Some(value);
    }
    slots.into_iter().map(|v| v.expect("every index")).collect()
}

#[cfg(test)]
mod streamed_digest_tests {
    use super::{streamed_digest, ElementText, Streaming};
    use zeebra::util::Sha256;

    struct Texts(Vec<Vec<u8>>);

    impl ElementText for Texts {
        fn count(&self) -> usize {
            self.0.len()
        }
        fn render(&self, i: usize, out: &mut Vec<u8>, limit: usize) {
            // One byte at a time, so a limit cuts as close as a real renderer's terms allow.
            for &b in &self.0[i] {
                out.push(b);
                if out.len() > limit {
                    return;
                }
            }
        }
    }

    fn resident(texts: &[Vec<u8>], head: &[u8], trailer: &[u8]) -> String {
        let mut sorted = texts.to_vec();
        sorted.sort_unstable();
        let mut hash = Sha256::new();
        hash.update(head);
        hash.update(&sorted.join(&b","[..]));
        hash.update(trailer);
        hash.hex()
    }

    fn plan(threads: usize, window: usize, batch: usize) -> Streaming {
        Streaming {
            threads,
            window,
            batch,
        }
    }

    /// A deterministic pseudo-random text set, `n` texts of up to `len` bytes over a two-letter
    /// alphabet, so that long shared prefixes, duplicates and proper prefixes all occur.
    fn texts(n: usize, len: usize, seed: u64) -> Vec<Vec<u8>> {
        let mut state = seed | 1;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        (0..n)
            .map(|_| {
                let l = (next() as usize) % (len + 1);
                (0..l).map(|_| b'a' + (next() % 2) as u8).collect()
            })
            .collect()
    }

    /// The streamed digest equals the sort-then-join digest over windows, batches and thread
    /// counts, on texts with ties, duplicates and proper prefixes.
    #[test]
    fn matches_the_resident_digest() {
        for seed in 1..20 {
            let set = texts(200, 40, seed);
            let want = resident(&set, b"{", b"}");
            for (threads, window, batch) in [(1, 1, 1), (3, 2, 5), (4, 7, 64), (8, 256, 3)] {
                let (got, _) = streamed_digest(
                    &Texts(set.clone()),
                    b"{",
                    b"}",
                    plan(threads, window, batch),
                );
                assert_eq!(got, want, "seed {seed}, {threads}/{window}/{batch}");
            }
        }
    }

    /// An empty set hashes the head and trailer alone, as the resident digest does.
    #[test]
    fn an_empty_set_is_head_and_trailer() {
        let (got, stats) = streamed_digest(&Texts(vec![]), b"{\"basis\":[", b"]}", plan(4, 8, 4));
        assert_eq!(got, resident(&[], b"{\"basis\":[", b"]}"));
        assert_eq!(stats.text_bytes, 0);
    }

    /// Texts identical for their first 3000 bytes are ordered by the bytes after, through
    /// repeated windows.
    #[test]
    fn deep_ties_resolve_by_later_windows() {
        let shared = vec![b'x'; 3000];
        let set: Vec<Vec<u8>> = (0..50u8)
            .rev()
            .map(|k| [shared.clone(), vec![b'a' + k % 26, k]].concat())
            .collect();
        let (got, stats) = streamed_digest(&Texts(set.clone()), b"", b"", plan(4, 64, 8));
        assert_eq!(got, resident(&set, b"", b""));
        assert!(stats.tie_depth >= 2944, "{stats:?}");
    }

    /// On a large synthetic output the scratch stays a small fraction of the text hashed.
    #[test]
    fn scratch_is_bounded_by_keys_and_two_batches() {
        let set: Vec<Vec<u8>> = (0..2000u32)
            .map(|k| {
                let mut text = format!("[{:08}]", (k * 7919) % 2000).into_bytes();
                text.resize(20_000, b'0' + (k % 10) as u8);
                text
            })
            .collect();
        let (got, stats) = streamed_digest(&Texts(set.clone()), b"[", b"]", plan(4, 256, 16));
        assert_eq!(got, resident(&set, b"[", b"]"));
        assert_eq!(stats.text_bytes, 2000 * 20_000);
        // Two 16-text batches are 640 kB, the keys about 0.6 MB; the document is 40 MB.
        assert!(stats.peak_scratch_bytes < 2_000_000, "{stats:?}");
    }

    /// #2266: pairs that agree for 30 kB are ordered in a few renders per element, not one per
    /// 256-byte window, inside the first level's key budget.
    #[test]
    fn deep_pair_ties_cost_a_bounded_number_of_renders() {
        let set: Vec<Vec<u8>> = (0..1000u32)
            .map(|k| {
                let mut text = format!("[{:08}]", (k / 2 * 7919) % 500).into_bytes();
                text.resize(30_000, b'0' + (k / 2 % 10) as u8);
                text.push(b'a' + (k % 2) as u8);
                text
            })
            .collect();
        let (got, stats) = streamed_digest(&Texts(set.clone()), b"[", b"]", plan(1, 256, 4));
        assert_eq!(got, resident(&set, b"[", b"]"));
        assert!(stats.tie_depth >= 256, "{stats:?}");
        assert!(stats.order_renders <= 3 * set.len(), "{stats:?}");
        // The first level's budget: 1000 keys of 256 bytes and their headers, plus the index.
        assert!(
            stats.peak_scratch_bytes <= 1000 * (256 + 40 + 8),
            "{stats:?}"
        );
    }
}
