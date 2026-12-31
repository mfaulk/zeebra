#!/usr/bin/env bash
#
# Adds 8 GiB of swap behind zswap to a GitHub-hosted runner, for the jobs whose rustc passes its
# 16 GB (#2167). zswap compresses swapped pages in memory, 2 GiB into 0.6, so little reaches the
# runner's one disk; a build that pages against that disk can lose the runner (#2526).
set -euo pipefail

if [[ "${GITHUB_ACTIONS:-}" != true ]]; then
    echo "$0: changes the machine's swap; runs on a GitHub-hosted runner only" >&2
    exit 2
fi

sudo fallocate -l 8G /mnt/ci-swap
sudo chmod 600 /mnt/ci-swap
sudo mkswap /mnt/ci-swap
sudo swapon /mnt/ci-swap
echo zstd | sudo tee /sys/module/zswap/parameters/compressor
echo 25 | sudo tee /sys/module/zswap/parameters/max_pool_percent
echo 1 | sudo tee /sys/module/zswap/parameters/enabled
free -g
