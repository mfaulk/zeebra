#!/bin/bash
# profile.sh LABEL BIN [args...]: sample the process for 20 s from its fifth second.
here=$(cd "$(dirname "$0")" && pwd)
label=$1 bin=$2
shift 2
"$bin" --catalog "$here/rows/bilinear-4x12-s1@babybear.json" --id bilinear-4x12-s1@babybear \
    --workers 8 --task gb --stages --engine sig "$@" > "$here/profile-$label.json" 2>/dev/null &
pid=$!
sleep 5
sample "$pid" 20 -file "$here/profile-$label.txt" > /dev/null 2>&1
wait "$pid"
