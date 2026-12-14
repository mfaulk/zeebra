#!/bin/bash
# waitq.sh OUTPUT N: wait until the queue's output holds N lines or says it ended; print it and the running job.
out="$1"; n="$2"
until [ "$(wc -l < "$out")" -ge "$n" ] || grep -q '^queue' "$out"; do sleep 10; done
cut -c1-170 "$out" | tail -3
