"""Write a throwaway cargo project wrapping the grobx driver's `basis_digests` (#1476).
Usage: mk_digest_tool.py <driver main.rs> <out dir>"""
import os
import sys
src, out = sys.argv[1:]
s = open(src).read()
body = s[s.index('fn basis_digests('):s.index('fn solve(')]
os.makedirs(out + '/src', exist_ok=True)
open(out + '/src/main.rs', 'w').write('''use sha2::{Digest, Sha256};
use std::io::Read;
// Throwaway: the grobx driver's `basis_digests` (#1476) over a basis text on stdin.
// Usage: digest-tool <modulus> <order> <var>... ; prints the reduced-basis-v1 digest.
''' + body + '''fn main() {
    let args: Vec<String> = std::env::args().collect();
    let modulus: u64 = args[1].parse().unwrap();
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let (_, reduced) = basis_digests(&text, modulus, &args[3..], &args[2]).unwrap();
    println!("{reduced}");
}
''')
open(out + '/Cargo.toml', 'w').write(
    '[package]\nname = "digest-tool"\nversion = "0.0.0"\nedition = "2024"\n[dependencies]\nsha2 = "0.10"\n')
