#!/usr/bin/env bash
# From the repository root, pass m33_qualify, a gamba checkout and a new output directory.
set -euo pipefail
qualify=${1:?provide m33_qualify built with research-sigf4}
gamba=${2:?provide the gamba checkout}
output=${3:?provide a new output directory}
revision=f18c2db3a288f20f63f752b44e0171cf1cb86163
mkdir "$output"

for n in 6 7 8 9; do
    for field in gf32003 m31; do
        "$qualify" --input-only --field "$field" --name "reimer-$n"
    done
done | python3 tools/campaign_record.py --tool m33_qualify > "$output/generated.json"

fixtures=()
for n in 6 7 8 9; do
    for bits in 15 31; do
        fixture="$output/reimer$n-$bits.txt"
        git -C "$gamba" show "$revision:examples/reimer$n-$bits.txt" > "$fixture"
        fixtures+=("$fixture")
    done
done
python3 tools/campaign_record.py --gamba "${fixtures[@]}" --revision "$revision" \
    --same-as "$output/generated.json" > "$output/imported.json"

for n in 7 8; do
    cap=40320
    [[ $n == 7 ]] || cap=362880
    for engine in f4 sig entry; do
        "$qualify" --field gf32003 --name "reimer-$n" --engine "$engine" \
            --workers 8 --wall-s 90 --quotient-cap "$cap" > "$output/reimer-$n-$engine.json"
    done
done

python3 - "$output" "$qualify" <<'PYTHON'
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path("tools/external")))
from basis_digest import basis_digest

output = Path(sys.argv[1])
generated = json.loads((output / 'generated.json').read_text())
manifest = json.loads(Path('research/1442-campaign/manifest.json').read_text())['rows']
for frozen in (row for row in manifest if row['issue'] == 1448):
    match = next((row for row in generated if row['id'] == frozen['id']), None)
    if match and match['normalized_input_digest'] != frozen['identity']['normalized_input_digest']:
        raise SystemExit(f"Manifest identity disagrees for {frozen['id']}")

for rung, dimension in [(7, 2880), (8, 14400)]:
    rows = [json.loads((output / f'reimer-{rung}-{engine}.json').read_text())
            for engine in ('f4', 'sig', 'entry')]
    completed = [row for row in rows if row['status'] == 'complete']
    if not completed:
        raise SystemExit(f'Reimer-{rung} did not complete on any arm')
    if (any(row.get('quotient_dimension') != dimension or not row['basis_m33']
            for row in completed)
            or len({row['basis_m33'] for row in completed}) > 1):
        raise SystemExit(f'Reimer-{rung} basis or quotient invariant disagrees')
    source = json.loads(subprocess.check_output([
        sys.argv[2], '--input-only', '--field', 'gf32003', '--name', f'reimer-{rung}',
    ]))
    msolve_input = output / f'msolve-{rung}.in'
    msolve_output = output / f'msolve-{rung}.out'
    msolve_input.write_text(','.join(source['variables']) + '\n32003\n'
                            + ',\n'.join(source['generators']) + '\n')
    subprocess.run(['msolve', '-g', '2', '-l', '2', '-t', '8',
                    '-f', str(msolve_input), '-o', str(msolve_output)],
                   check=True, timeout=120)
    polynomials = [line.strip().removeprefix('[').removesuffix(']:').removesuffix(',')
                   for line in msolve_output.read_text().splitlines()
                   if line.strip() and not line.startswith('#')]
    digest = basis_digest(polynomials, 32003, source['variables'])
    (output / f'msolve-{rung}.digest').write_text(digest + '\n')
    if digest != completed[0]['basis_m33']:
        raise SystemExit(f'Reimer-{rung} disagrees with exact msolve')
    for row in rows:
        print(rung, row['engine'], row['status'], row['basis_m33'], row['error'])
PYTHON
