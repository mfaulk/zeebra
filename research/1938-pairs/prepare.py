"""Install the #1938 release-only probe in #1939's private control."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
work = Path(sys.argv[1]).resolve()
subprocess.run([sys.executable, here.parent / "1939-width/prepare.py", work, "--control"], check=True)


def patch(old, new, n=1):
    global s
    if s.count(old) != n:
        raise ValueError(old)
    s = s.replace(old, new)


p = work / 'src/grobner/pairs.rs'
s = p.read_text()
patch('pending: BinaryHeap<Reverse<ScheduledPair<N>>>', 'pending: Heap<N>')
patch('pending: BinaryHeap::new()', 'pending: Heap::new()')
patch('queue.term_counts.extend_from_slice(term_counts);',
      'queue.pending.remember(leads, leads.len()); queue.term_counts.extend_from_slice(term_counts);')
patch('self.update_counts.updates += 1;', 'self.pending.remember(leads,added+1); self.update_counts.updates += 1;')
patch('.map(|Reverse(entry)| (entry.pair.left, entry.pair.right))','.map(|p| (p.left,p.right))')
patch('.map(|Reverse(entry)| &entry.pair)', '', 2)
patch('let condition = |pair: &CriticalPair<N>| {', 'let condition = |pair: &View<N>| {')
patch('''            divides(&lead_h, &pair.lcm)
                && lcms[pair.left] != pair.lcm
                && lcms[pair.right] != pair.lcm''','''            let expanded;
            let lcm=match pair.full {
                Some(m)=>m,
                None=>{
                    expanded=Monomial::new(&pair.small.unwrap().expand::<N>());
                    &expanded
                }
            };
            divides(&lead_h, lcm) && lcms[pair.left] != *lcm && lcms[pair.right] != *lcm''')
patch('self.deferred.retain(|pair| !condition(pair));','''self.deferred.retain(|p| !condition(&View{
            degree:p.degree,left:p.left,right:p.right,full:Some(&p.lcm),small:None}));''')
patch('let Some(Reverse(top)) = self.pending.peek()', 'let Some((_, left,right)) = self.pending.top()')
patch('let key = (top.pair.left, top.pair.right);','let key = (left,right);')
patch('self.pending.pop();','self.pending.remove_stale();')
patch('let Reverse(ScheduledPair { pair, .. }) = self.pending.pop()?;', 'let pair = self.pending.take()?;')
patch('self.pending.peek().map(|Reverse(entry)| entry.pair.degree)', 'self.pending.top().map(|p|p.0)')
patch('self.pending.peek() {\n                Some(Reverse(next)) if next.pair.degree == degree',
      'self.pending.top() {\n                Some((d,_,_)) if d == degree', 3)
p.write_text(s + '\n' + (here/'key.rs').read_text() + (here/'heap.rs.in').read_text())

p = work / 'src/grobner/f4/mod.rs'
s = p.read_text()
patch('let selected = pending.select_batch(cap);',
      'let selected = pending.select_batch(cap); pending.record_selection(&selected);')
p.write_text(s)

p = work / 'examples/m34_matrix.rs'
s = p.read_text()
patch('[7, 11, 12, 16]', '[7, 11, 16]')
patch('[314, 612, 910, 1208]', '[314, 612]')
i = s.index('    let scan = |polys:')
j = s.index('\n}', i)
s = s[:i] + """
    let opts=options(args);
    let clock=Instant::now();
    let (basis,_)=zeebra::grobner::f4_with_options(&system,ORDER,&opts).unwrap();
    let elapsed=clock.elapsed();
    #[cfg(target_os="macos")]
    let peak=darwin_peak().unwrap();
    #[cfg(not(target_os="macos"))]
    let peak=peak_resident_bytes().unwrap();
    vec![
        ("n",Json::size(N)),("peak",Json::int(peak)),("ns",Json::nanos(elapsed)),
        ("history",zeebra::grobner::pairs::history()),
        ("basis_sha256",Json::string(reduced_basis_digest(&basis,record,"grevlex"))),
    ]
""" + s[j:]
i = s.index('#[cfg(target_os = "macos")]\nfn process_cpu()')
j = s.index('    let time = |t: Timeval|',i)
peak = s[i:j].replace('process_cpu() -> Option<Duration>', 'darwin_peak() -> Option<u64>')
p.write_text(s+'\n'+peak+'    u64::try_from(usage.counts[0]).ok()\n}\n')
