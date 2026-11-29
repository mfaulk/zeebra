import json, copy, hashlib
SHA = hashlib.sha256(open('/buildcache/cargo-target/zeebra-1163/pub-sig/release/examples/m34_matrix', 'rb').read()).hexdigest()
r3 = json.load(open('/buildcache/bench-jobs/8135d3795914/manifest.json'))
r9 = json.load(open('/buildcache/bench-jobs/13fe7c9420ef/manifest.json'))
m = copy.deepcopy(r3)
key = lambda i: i['name'] if isinstance(i, dict) else i
inst = {key(i): i for i in r3['instances'] + r9['instances']}
ch13 = 'wide64/gen-chandrasekhar-h-13'
m['instances'] = [inst['p64/gen-chandrasekhar-h-14'], inst['w59/eco-14'], inst[ch13]]
zf1 = next(a for a in r3['arms'] if a['name'] == 'zf1')
arms = []
for name, w, rows in (('zf1-env', 1, ['p64/gen-chandrasekhar-h-14', 'w59/eco-14']), ('zf16-env', 16, [ch13])):
    a = copy.deepcopy(zf1)
    a['name'] = name
    a['argv'] = ['--catalog', '{inputs[record]}', '--id', '{id}', '--engine', 'sig', '--research-envelope',
                 '--workers', str(w), '--wall-s', '300']
    a['workers'] = [w]
    a['binary'] = '/buildcache/cargo-target/zeebra-1163/pub-sig/release/examples/m34_matrix'
    a['sha256'] = SHA
    a['build'] = dict(profile='release',
                      flags='--features research-sigf4; fat LTO, codegen-units 1 (Cargo.toml); '
                            '-C target-cpu=x86-64-v3 (.cargo/config.toml); RUSTC_WRAPPER="" CARGO_INCREMENTAL=0',
                      recipe='git archive 3ac06442b8c5689a73a91082506445ec8e7a51b4 | tar -x; '
                             'cargo build --release --features research-sigf4 --example m34_matrix')
    a['instances'] = rows
    arms.append(a)
m['arms'] = arms
m['context']['job'] = 'env'
json.dump(m, open('/buildcache/cargo-target/zeebra-1163/manifest-env.json', 'w'), indent=1)
print([key(i) for i in m['instances']])
