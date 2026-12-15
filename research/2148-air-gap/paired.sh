#!/usr/bin/env bash
# paired.sh M34_MATRIX GROBX_PROBE KEPT_DIR MSOLVE_DIR OUT REPS: Zeebra's unstaged call, grobx plain
# F4 and grobx default, interleaved within each repetition, at 1 and 8 workers on both chain rows.
# One JSON line per attempt to OUT. CPUS (default 56-63) is the taskset mask.
set -euo pipefail
m34=$1 probe=$2 kept=$3 ms=$4 out=$5 reps=$6
cpus=${CPUS:-56-63}
for rep in $(seq 1 "$reps"); do
  for row in 1 2; do
    for w in 1 8; do
      id="poseidon2-air-chain-$row@babybear"
      z=$(taskset -c "$cpus" "$m34" --catalog "$kept/$id.json" --id "$id" --workers "$w" --task gb \
          --engine adaptive --wall-s 300 --live-budget-mb 68720 --matrix-side 100000000 \
          --conversion-mb 68720 --conversion-dimension 40000 | tail -1)
      python3 -c 'import json,sys; d=json.loads(sys.argv[1]); print(json.dumps(dict(arm="zeebra", row=int(sys.argv[2]), workers=int(sys.argv[3]), rep=int(sys.argv[4]), secs=d["call_ns"]/1e9, basis=d["basis_sha256"], route=d["route"])))' "$z" "$row" "$w" "$rep" >> "$out"
      for arm in plain default; do
        flag=0; [ "$arm" = default ] && flag=1
        line=$(taskset -c "$cpus" "$probe" "$ms/chain$row.ms" "$w" "$flag" "$flag" 1 | grep '^probe')
        python3 -c 'import json,re,sys; l=sys.argv[1]; print(json.dumps(dict(arm=sys.argv[2], row=int(sys.argv[3]), workers=int(sys.argv[4]), rep=int(sys.argv[5]), secs=float(re.search(r"secs=([0-9.]+)", l).group(1)), probe=l)))' "$line" "$arm" "$row" "$w" "$rep" >> "$out"
      done
    done
  done
done
