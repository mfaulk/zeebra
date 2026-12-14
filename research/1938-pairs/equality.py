"""Force both heaps through the quick equality corpus in a separate private tree."""
import json
import os
from pathlib import Path
import subprocess
import sys

work = Path(sys.argv[1]).resolve()
subprocess.run([sys.executable, Path(__file__).with_name('prepare.py'), work], check=True)
p = work / 'src/grobner/pairs.rs'
s = p.read_text()
assert s.count('arm == "slim" && N >= 300') == 1
p.write_text(s.replace('arm == "slim" && N >= 300', 'arm == "slim"'))
p = work / 'src/grobner/sigf4/tests/equality_corpus.rs'
s = p.read_text()
marker = 'fn test_adaptive_equals_conventional_on_the_quick_corpus() {\n    let rows = sweep(Quick, None, Arm::Default);'
assert s.count(marker) == 1
p.write_text(s.replace(marker, marker + """
    std::fs::write(std::env::var("RESULT").unwrap(),
        crate::grobner::pairs::history().to_json()).unwrap();"""))
trajectories = []
for arm in ('stock', 'slim'):
    path = work / (arm + '.json')
    env = dict(os.environ, ZEEBRA_EQUALITY_JOBS='1', TRACE='1', ARM=arm, RESULT=str(path), CARGO_PROFILE_TEST_DEBUG='0',
               CARGO_PROFILE_TEST_DEBUG_ASSERTIONS='false', CARGO_INCREMENTAL='0',
               CARGO_TARGET_DIR=str(work.parent / 'quick-target'), RUSTC_WRAPPER='')
    subprocess.run(['cargo', 'test', '--locked', '--lib',
                    'grobner::sigf4::equality_corpus::test_adaptive_equals_conventional_on_the_quick_corpus',
                    '--', '--exact'], cwd=work, env=env, check=True)
    trace = json.loads(path.read_text())
    if not trace or any((b['size'] == 48) != (arm == 'slim') for b in trace):
        raise ValueError('unexpected heap entry size')
    trajectories.append([b['selected'] for b in trace])
    print(arm, len(trace), sum(len(b['selected']) for b in trace), sorted({b['size'] for b in trace}))
if not trajectories[0] or trajectories[0] != trajectories[1]:
    raise ValueError('quick corpus selection mismatch')
