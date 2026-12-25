. /buildcache/cargo-target/zeebra-2280/k-ae220/choice.env
export MIN_COLUMNS=50000 SWEEPS=0 PERF=env
NAME=x-8x8-shipped bash /buildcache/cargo-target/zeebra-2280/k-ae220/run-8x8.sh
ZEEBRA_BAND_BLOCK=$BLOCK NAME=x-8x8-blocked bash /buildcache/cargo-target/zeebra-2280/k-ae220/run-8x8.sh
