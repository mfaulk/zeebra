"""#1569, profile only: mark the symbolic stage, the reducer search, and the column sort and remap
out of line so `sample` attributes them. Not committed to the engine.

    python3 profile-patch.py src/grobner/sigf4/engine.rs
"""
import sys
p = sys.argv[1]
s = open(p).read()
s = s.replace("    fn symbolic(\n", "    #[inline(never)]\n    fn symbolic(\n", 1)
s = s.replace("    fn reducer(&mut self, id: u32) -> u32 {", "    #[inline(never)]\n    fn reducer(&mut self, id: u32) -> u32 {", 1)
old = """        let by_position = crate::sorting::positions_descending(&work, order);
        let mut position = vec![0u32; work.len()];
        for (k, &id) in by_position.iter().enumerate() {
            position[id as usize] = k as u32;
        }
        for row in &mut handles {
            for h in row.iter_mut() {
                *h = position[*h as usize];
            }
        }
"""
new = """        let by_position = prof_sort(&work, order);
        prof_remap(&by_position, work.len(), &mut handles);
"""
assert old in s
s = s.replace(old, new, 1)
s += """
#[inline(never)]
fn prof_sort<const N: usize>(work: &[Monomial<N>], order: MonomialOrder) -> Vec<u32> {
    crate::sorting::positions_descending(work, order)
}

#[inline(never)]
fn prof_remap(by_position: &[u32], n: usize, handles: &mut [Vec<u32>]) {
    let mut position = vec![0u32; n];
    for (k, &id) in by_position.iter().enumerate() {
        position[id as usize] = k as u32;
    }
    for row in handles.iter_mut() {
        for h in row.iter_mut() {
            *h = position[*h as usize];
        }
    }
}
"""
open(p, 'w').write(s)
