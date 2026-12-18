#!/usr/bin/env bash
# Summarise one profile-deg10.sh output directory into a small text file kept with the records:
# symbol shares of user cycles, per-thread shares, and the annotated hot loop of apply_band.
#   profile-summary.sh OUT_DIR > profile-deg10.txt
set -euo pipefail
d="${1:?usage: profile-summary.sh OUT_DIR}"
export DEBUGINFOD_URLS=''
echo "# Degree-10 profile of bilinear-9x9-s1@babybear, ranked cascade on, 32 workers (perf cycles:u)"
echo "# source: $d"
cat "$d/driver.log"
echo
echo "## perf report --sort symbol: share of user cycles, samples, period (top 12 by period)"
perf report -i "$d/perf.data" --no-children --sort symbol --stdio -F overhead,sample,period,sym 2>/dev/null \
  | grep '%' | sort -k3,3nr | head -12 | sed 's/  */ /g' | cut -c1-200
echo
echo "## perf report --sort pid: per-thread share of user cycles"
perf report -i "$d/perf.data" --no-children --sort pid --stdio 2>/dev/null | grep '%' | sed 's/  */ /g'
echo
echo "## perf annotate apply_band: the hot loop (sparse_avx2, inlined), percent of the symbol's samples"
perf annotate -i "$d/perf.data" --stdio -s zeebra::linalg::lane::band::apply_band 2>/dev/null \
  | grep -E '^ +[0-9.]+ : +[0-9a-f]+:' | sort -t: -k2,2 | awk '$1 >= 0.5' | sed 's/  */ /g'
