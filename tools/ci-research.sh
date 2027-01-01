#!/usr/bin/env bash
# One CI research set per invocation. Each feature set recompiles the whole crate, so CI runs every
# set on its own runner (#922); tools/test/ci-research-test.sh holds a set to its own feature.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

SETS=(default delayed-reduction comparand-replay research-work research-team-idle research-blocked research-sigf4 research-adjacent
    research-run-test research-cell-depth research-promotion-reach research-symbolic-rounds research-zdd
    research-fused-band seed-agreement)

usage() {
    printf 'usage: %s --sets | <set>\nsets: %s\n' "$0" "${SETS[*]}" >&2
    exit 2
}

[[ $# -eq 1 ]] || usage
if [[ "$1" == --sets ]]; then
    printf '%s\n' "${SETS[@]}"
    exit 0
fi

set -x
case "$1" in
    default)
        cargo test --example mq10_profile
        cargo test --example batch_order_study
        cargo test --example wide_corpus
        cargo test --example public_corpus
        cargo test --example elimination_kernel_study
        cargo test --example row_merge_study
        cargo test --example cold_warm_batch
        cargo test --test stage_refinements
        # The artifact checks below replay committed records and build nothing.
        python3 tools/test/wide-corpus-test.py
        python3 tools/test/comparand-scaling-test.py
        python3 tools/test/elimination-kernel-study-test.py
        python3 research/elimination-kernels/summarize.py
        git diff --exit-code -- research/elimination-kernels/summary.json research/elimination-kernels/curves.csv
        python3 tools/test/row-merge-study-test.py
        python3 tools/test/batch-splitting-study-test.py
        python3 tools/test/mq10-profile-test.py
        python3 tools/test/whole-route-study-test.py
        python3 tools/test/whole-route-summary-test.py
        python3 research/m28-current-baseline/summarize.py --check
        python3 tools/test/symbolic-live-study-test.py
        python3 tools/external/symbolic-live-study.py --replay research/symbolic-live
        python3 tools/test/msolve-count-test.py
        python3 research/1352-small-prime-work/test_counts.py
        python3 research/1352-small-prime-work/counts.py table | diff - research/1352-small-prime-work/tables.md
        python3 research/2257-msolve-012-work/test_counts.py
        python3 research/2257-msolve-012-work/counts.py table | diff - research/2257-msolve-012-work/tables.md
        python3 research/2458-msolve-f4-products/counts.py table | diff - research/2458-msolve-f4-products/tables.md
        python3 research/1558-complete-forward/test_forward.py
        python3 research/1558-complete-forward/forward.py table | diff - research/1558-complete-forward/tables.md
        python3 research/1970-31bit-reattribution/manifest.py --self-test
        python3 research/1970-31bit-reattribution/run.py --self-test
        python3 research/1970-31bit-reattribution/tables.py --self-test
        python3 research/1970-31bit-reattribution/tables.py tables research/1970-31bit-reattribution/records.jsonl.gz | diff - research/1970-31bit-reattribution/tables.md
        python3 research/1970-product-attribution/tables.py tables research/1970-product-attribution/records.jsonl.gz | diff - research/1970-product-attribution/tables.md
        python3 research/1973-elimination-scaling/scaling.py --self-test
        python3 research/1973-elimination-scaling/scaling.py tables research/1973-elimination-scaling/records.jsonl.gz | diff - research/1973-elimination-scaling/tables.md
        python3 research/1934-wide-panel/panel.py --self-test
        python3 research/1934-wide-panel/run.py --self-test
        python3 research/1934-wide-panel/tables.py --self-test
        python3 research/1934-wide-panel/tables.py tables research/1934-wide-panel/records.jsonl.gz | diff - research/1934-wide-panel/tables.md
        python3 research/1964-block-wiedemann/count.py --self-test
        python3 research/1964-block-wiedemann/run.py --self-test
        python3 research/1964-block-wiedemann/count.py tables research/1964-block-wiedemann/records.jsonl.gz | diff - research/1964-block-wiedemann/tables.md
        python3 research/2003-linbox-block-krylov/run.py --self-test
        python3 research/2003-linbox-block-krylov/tables.py --self-test
        python3 research/2003-linbox-block-krylov/tables.py tables research/2003-linbox-block-krylov/records.jsonl.gz | diff - research/2003-linbox-block-krylov/tables.md
        python3 research/1946-bounded-race/race_test.py
        python3 research/1946-bounded-race/tables.py --self-test
        python3 research/1946-bounded-race/tables.py tables research/1946-bounded-race/records.jsonl.gz | diff - research/1946-bounded-race/tables.md
        python3 research/1963-conversion-ladder/manifest.py --self-test
        python3 research/1963-conversion-ladder/run.py --self-test
        python3 research/1963-conversion-ladder/tables.py --self-test
        python3 research/1963-conversion-ladder/tables.py tables research/1963-conversion-ladder/records.jsonl.gz | diff - research/1963-conversion-ladder/tables.md
        python3 research/1963-conversion-ladder/tables.py tables research/1963-conversion-ladder/records-comparand-frozen.jsonl.gz | diff - research/1963-conversion-ladder/tables-comparand-frozen.md
        python3 research/1991-cold-warm/run.py --self-test
        python3 research/1991-cold-warm/tables.py --self-test
        python3 research/1991-cold-warm/tables.py tables research/1991-cold-warm/records.jsonl.gz | diff - research/1991-cold-warm/tables.md
        python3 research/2259-binary-fields/run.py --self-test
        python3 research/2259-binary-fields/tables.py --self-test
        python3 research/2259-binary-fields/tables.py tables research/2259-binary-fields/records.jsonl.gz | diff - research/2259-binary-fields/tables.md
        python3 tools/test/grobx-trajectory-test.py
        python3 tools/test/grobx-work-study-test.py
        python3 tools/test/pivot-discovery-study-test.py
        python3 research/concurrent-pivots/summarize.py
        python3 -m unittest discover -s research/waiting-row -p 'test_*.py'
        python3 research/m36-scoreboard/test_scoreboard.py
        python3 research/1333-m36-panel/test_catalog.py
        python3 research/1334-seed-agreement/test_agreement.py
        python3 research/1333-m36-panel/catalog.py rows
        python3 research/1424-m37-panel/test_panel.py
        python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel rows
        python3 research/m37-scoreboard/test_m37_scoreboard.py
        python3 research/1333-m36-panel/catalog.py table research/1333-m36-panel/records/*.jsonl.gz | diff - research/1333-m36-panel/tables.md
        evidence="$(mktemp)"
        python3 research/waiting-row/evidence.py > "$evidence"
        diff -u research/waiting-row/evidence.json "$evidence"
        git diff --exit-code -- research/concurrent-pivots/summary.json research/concurrent-pivots/matrix-census.csv research/concurrent-pivots/parallel.csv research/concurrent-pivots/matrix-scaling.csv research/concurrent-pivots/dispatch.csv research/concurrent-pivots/controls.csv
        python3 tools/test/grobx-randomization-test.py
        python3 tools/external/grobx-driver/research/randomization/test_policy.py
        python3 tools/external/grobx-driver/research/signature/test_overlay.py
        python3 tools/external/grobx-driver/research/m36-gates/test_overlay.py
        python3 tools/external/grobx-driver/research/m36-gates/test_observe.py
        python3 tools/test/grobx-signature-study-test.py
        python3 tools/test/proof-artifacts-test.py
        python3 tools/test/attempt-journal-test.py
        python3 research/grobx-randomization/summarize.py
        git diff --exit-code -- research/grobx-randomization/summary.json research/grobx-randomization/summary.csv
        python3 research/grobx-trajectory/summarize.py
        git diff --exit-code -- research/grobx-trajectory/summary.json research/grobx-trajectory/summary.csv research/grobx-trajectory/summary-rounds.csv
        python3 research/symbolic-attribution/summarize.py | diff - research/symbolic-attribution/totals.tsv
        python3 tools/test/worker-pool-study-test.py
        python3 research/worker-pool/summarize.py
        git diff --exit-code -- research/worker-pool/summary.json research/worker-pool/summary.csv
        python3 tools/test/gcd-size-study-test.py
        python3 research/gcd-size/summarize.py
        git diff --exit-code -- research/gcd-size/summary.json research/gcd-size/summary.csv research/gcd-size/table.md
        python3 tools/test/selective-backward-study-test.py
        python3 tools/test/candidate-adoption-summary-test.py
        python3 tools/test/residual-backward-model-test.py
        python3 research/residual-backward/model.py --check
        python3 research/candidate-adoption/summary.py --check
        python3 tools/test/selective-backward-summary-test.py
        python3 tools/test/selective-backward-cross-test.py
        python3 tools/test/selective-backward-combined-summary-test.py
        python3 research/selective-backward/combined_summary.py
        git diff --exit-code -- research/selective-backward/combined-summary.json
        python3 research/selective-backward/summarize.py
        git diff --exit-code -- research/selective-backward/summary.json research/selective-backward/native.csv research/selective-backward/inventory.json
        python3 research/m30-sigf4/test_run.py
        python3 research/m30-sigf4/summarize.py research/m30-sigf4/{gate,controls,gate2,controls2}.jsonl.gz | diff - research/m30-sigf4/tables.md
        python3 research/m30-final/test_campaign.py
        python3 research/m31-baseline/test_campaign.py
        python3 research/m31-baseline/summarize.py research/m31-baseline/walls.jsonl.gz research/m31-baseline/split.jsonl.gz | diff - research/m31-baseline/tables.md
        python3 research/m30-final/summarize.py research/m30-final | diff - research/m30-final/tables.md
        python3 research/m31-final/test_campaign.py
        python3 research/m31-final/summarize.py research/m31-final | diff - research/m31-final/tables.md
        python3 research/m32-baseline/test_pins.py
        python3 research/m32-baseline/summarize.py research/m32-baseline | diff - research/m32-baseline/tables.md
        # Record tables whose instruments were retired (#1303): the committed records still render.
        python3 research/1639-dense-mq-band/census.py table research/1639-dense-mq-band/records.jsonl.gz | diff - research/1639-dense-mq-band/tables.md
        python3 research/1031-reuse-census/summarize.py research/1031-reuse-census/runs.jsonl.gz | diff - research/1031-reuse-census/tables.md
        python3 research/1198-irreducible-tail-store/summarize.py | diff - research/1198-irreducible-tail-store/tables.md
        python3 research/1414-lane-conversion-count/table.py research/1414-lane-conversion-count/records.jsonl.gz | diff - research/1414-lane-conversion-count/tables.md
        python3 research/1438-sparse-arm-runs/table.py research/1438-sparse-arm-runs/records.jsonl.gz research/1414-lane-conversion-count/records.jsonl.gz | diff - research/1438-sparse-arm-runs/tables.md
        python3 research/1438-sparse-arm-runs/table_z0.py research/1438-sparse-arm-runs/records-z0.jsonl.gz research/1424-m37-z0/r-5.jsonl.gz | diff - research/1438-sparse-arm-runs/tables-z0.md
        python3 research/1606-band-census/census.py table research/1606-band-census/records.jsonl.gz | diff - research/1606-band-census/tables.md
        python3 research/1636-symbolic-census/census.py table research/1636-symbolic-census/records.jsonl.gz | diff - research/1636-symbolic-census/tables.md
        python3 research/1637-eco-abandoned/census.py table research/1637-eco-abandoned/records.jsonl.gz | diff - research/1637-eco-abandoned/tables.md
        python3 research/1638-serial-stage-census/census.py table research/1638-serial-stage-census/records.jsonl.gz | diff - research/1638-serial-stage-census/tables.md
        python3 research/1654-cascade-band-census/census.py table research/1654-cascade-band-census/records.jsonl.gz | diff - research/1654-cascade-band-census/tables.md
        python3 research/1817-signature-cell-depth/table.py research/1817-signature-cell-depth/records.jsonl.gz | diff - research/1817-signature-cell-depth/tables.md
        python3 research/1918-promotion-reach/table.py research/1918-promotion-reach/records.jsonl.gz | diff - research/1918-promotion-reach/tables.md
        python3 tools/test/public-corpus-test.py
        ;;
    delayed-reduction)
        git apply research/elimination-kernels/delayed.patch
        trap 'git apply -R research/elimination-kernels/delayed.patch' EXIT
        cargo test --example elimination_kernel_study
        cargo test --lib h13_pilot_selection_is_explicit
        ;;
    comparand-replay)
        # About 12 minutes; it reads only its own records and tools/external/ (tools/ci-scope.sh).
        python3 tools/external/comparand-scaling.py --replay research/comparand-scaling
        ;;
    research-team-idle)
        cargo test --features research-team-idle,m34-narrow-shapes --lib team_idle
        cargo test --features research-team-idle,m34-narrow-shapes --example m34_matrix team_idle
        ;;
    research-work)
        cargo test --features research-work --test symbolic_live
        cargo test --features research-work --example symbolic_attribution
        cargo test --features research-work --example worker_pool_study
        cargo test --features research-work --example parallel_forward_study
        cargo test --features research-work --example small_prime_work
        cargo test --features research-work --lib dispatch_tests
        cargo test --features research-work --lib -- linalg::work grobner::tests::core::work
        cargo test --features research-work --test gcd_profile
        cargo test --features research-work --lib gcd_profile
        cargo test --features research-work --lib -- linalg::concurrent \
            grobner::tests::core::matrices::captured_corpus_row_space
        cargo test --features research-work --lib linalg::selective
        cargo test --features research-work --example mq10_profile
        cargo test --features research-work --example resultant_recost
        python3 research/2480-resultant-recost/tables.py --self-test
        python3 research/2480-resultant-recost/tables.py research/2480-resultant-recost/records.jsonl | diff - research/2480-resultant-recost/tables.md
        ;;
    research-blocked)
        cargo test --features research-blocked --lib linalg::blocked
        cargo test --features research-blocked --example blocked_dense_study --example linalg_comparands
        ;;
    research-sigf4)
        cargo test --features research-sigf4 --lib -- grobner::sigf4 \
            grobner::external::coprime_tests grobner::external::corpus_contracts::test_mq10_crosses
        cargo test --features research-sigf4 --example sig_f4_study
        cargo test --features research-sigf4 --example solving_degree_bounds
        cargo test --features research-sigf4 --example homogeneous_mq_counts
        python3 research/2425-f4-matrix-growth/bounds.py check
        python3 research/2425-f4-matrix-growth/tables.py --self-test
        python3 research/2425-f4-matrix-growth/tables.py research/2425-f4-matrix-growth/counts.jsonl.gz | diff - research/2425-f4-matrix-growth/tables.md
        ;;
    research-adjacent)
        cargo test --features research-adjacent --lib grobner::sigf4::adjacent
        cargo test --features research-adjacent --example reuse_census
        python3 research/1075-adjacent-reuse/summarize.py research/1075-adjacent-reuse/runs.jsonl.gz | diff - research/1075-adjacent-reuse/tables.md
        ;;
    research-run-test)
        cargo test --features research-run-test --lib grobner::sigf4::run_test
        cargo test --features research-run-test --lib grobner::sigf4::row_sketch
        cargo test --features research-run-test --example sig_f4_study
        python3 research/1296-run-test-census/summarize.py | diff - research/1296-run-test-census/tables.md
        python3 research/1184-row-zero-test/summarize.py | diff - research/1184-row-zero-test/tables.md
        python3 research/1496-lane-sketch/summarize.py | diff - research/1496-lane-sketch/tables.md
        ;;
    research-cell-depth)
        cargo test --features research-cell-depth --lib grobner::sigf4::cell_depth
        cargo test --features research-cell-depth --example signature_cell_depth
        ;;
    research-promotion-reach)
        cargo test --features research-promotion-reach --lib grobner::sigf4::promotion_reach
        cargo test --features research-promotion-reach --example signature_promotion_reach
        ;;
    research-symbolic-rounds)
        cargo test --features research-symbolic-rounds --lib grobner::sigf4::round_clock
        cargo test --features research-symbolic-rounds --lib grobner::sigf4::symbolic_team
        cargo test --features research-symbolic-rounds --example signature_symbolic_rounds
        ;;
    research-zdd)
        cargo test --features research-zdd --lib boolean
        cargo test --features research-zdd --example zdd_normal_forms
        ;;
    research-fused-band)
        cargo test --features research-fused-band --lib linalg::lane::fused
        cargo build --features research-fused-band --example fused_band_screen
        ;;
    seed-agreement)
        # #1334: every probabilistic route at three seeds, digest-equal to the exact basis.
        # It compares digests and times nothing, so it needs neither the `--release` profile nor the
        # 195 shapes no row here has; a build with both took over two hours (#2386).
        cargo build --profile ci-release --features m34-narrow-shapes --example m34_matrix
        python3 research/1334-seed-agreement/agreement.py run --binary "${CARGO_TARGET_DIR:-target}/ci-release/examples/m34_matrix"
        ;;
    *)
        set +x
        usage
        ;;
esac
