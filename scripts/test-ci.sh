#!/usr/bin/env bash
set -euo pipefail

# The hosted runner lacks the memory and systemd scopes for the full proof suite.
test_with_skips() {
    local -a suite=(cargo test --locked) skips=()
    local tests filter
    while [[ $1 != -- ]]; do
        suite+=("$1")
        shift
    done
    shift
    tests=$("${suite[@]}" -- --list | sed -n 's/: test$//p')
    for filter in "$@"; do
        if ! grep -Fq -- "$filter" <<< "$tests"; then
            echo "No test matches --skip $filter in ${suite[*]}" >&2
            exit 1
        fi
        skips+=(--skip "$filter")
    done
    "${suite[@]}" -- "${skips[@]}"
}

cargo test --workspace --exclude vlean-link --locked --no-run
test_with_skips --workspace --exclude vlean-link --exclude vlean-plan -- \
    verify_and_resume_phase_a \
    schedules_prove_the_same_statement \
    streamed_cut_proves_a_rearrange \
    a_full_scope_kernel_retry_does_not_block_the_batch_stream \
    phase_a_claims comparator_challenge planning:: closed_init_tree tests::proving:: \
    link_pin_must_match_the_kernel_recorded_at_key_generation
VLEAN_GPU_PREFETCH=1 test_with_skips -p vlean-gpu-plan --test stream -- \
    prefetch_preserves_the_sealed_plan
test_with_skips -p vlean-plan --lib -- \
    check_piece_prefixes_and_prunes_among_neighbouring_batches \
    mixed_admissions_verify_with_the_production_kernel
