#!/usr/bin/env bash
# From the repo root: laptop.sh SIG_F4_STUDY GAMBACHECKOUT NEW_SCRATCH_DIR
set -euo pipefail
study=${1:?provide the sig_f4_study executable}
gamba=${2:?provide a gamba checkout}
scratch=${3:?provide a new scratch directory}
revision=f18c2db3a288f20f63f752b44e0171cf1cb86163
mkdir "$scratch"
python3 tools/campaign_manifest.py catalog --bin "$(dirname "$study")" \
  --row cyclic-8@gf32003 --row cyclic-9@gf32003 --row cyclic-10@gf32003 > "$scratch/catalog.json"
for n in 8 9 10; do
  "$study" --generate --field m31 --name "cyclic-$n" --engine f4 --input-only
done | python3 tools/campaign_record.py --tool sig_f4_study > "$scratch/m31.json"
python3 - "$scratch" <<'PY'
import json
from pathlib import Path
import sys
scratch = Path(sys.argv[1])
records = json.loads((scratch / 'catalog.json').read_text())
records.extend(json.loads((scratch / 'm31.json').read_text()))
(scratch / 'both-fields.json').write_text(json.dumps(records))
PY
fixtures=()
for n in 8 9 10; do
  for bits in 15 31; do
    file="cyclic$n-$bits.txt"
    git -C "$gamba" show "$revision:examples/$file" > "$scratch/$file"
    fixtures+=("$scratch/$file")
  done
done
python3 tools/campaign_record.py --gamba "${fixtures[@]}" --revision "$revision" \
  --same-as "$scratch/both-fields.json" > "$scratch/imported.json"

for workers in 1 16; do
  for arm in f4 sigf4; do
    "$study" --field gf32003 --name cyclic-8@gf32003 --catalog "$scratch/catalog.json" \
      --engine "$arm" --workers "$workers" --wall-s 120 --digest-only > "$scratch/$arm-$workers.json"
  done
done
python3 - "$scratch" <<'PY'
import json
from pathlib import Path
import sys
scratch = Path(sys.argv[1])
rows = [json.loads((scratch / f'{arm}-{workers}.json').read_text())
        for workers in (1, 16) for arm in ('f4', 'sigf4')]
control = json.loads((scratch / 'catalog.json').read_text())[0]
if (any(row['status'] != 'complete' or row['digest'] != control['normalized_input_digest']
        or not row['basis_m33'] for row in rows)
        or len({(row['basis_m33'], row['basis_elements']) for row in rows}) != 1):
    raise SystemExit('Cyclic-8 control did not reproduce the same basis')
print(f"Cyclic-8 control: {rows[0]['basis_elements']} elements, {rows[0]['basis_m33']}")
PY
